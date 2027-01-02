import { spawnSync } from "node:child_process";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { checkMachine, invariant, proveEquivalent, proveMachine, selfTerm, specifyMachine, transition } from "../src/verification.js";

const lean = process.env.CHISEL_LEAN ?? "lean";
const withLean = spawnSync(lean, ["--version"]).status === 0 ? it : it.skip;
const nowhere = { lean: "/nonexistent/lean" };

// A reading room: books are taken out by an id that is any text, in any number, and brought back one entry at a time.
const Loan = c.object({ book: c.string(), copies: c.int().min(1) });
const Entry = c.object({ kind: c.enum(["taken", "returned"]), loan: Loan });
const Room = c.object({ open: c.boolean(), loans: c.array(Loan), log: c.array(Entry) });
const Visit = c.variants("op", { take: c.object({ loan: Loan }), bring: c.object({ loan: Loan }), close: c.object({}), reopen: c.object({}) });
type Room = c.Infer<typeof Room>;
type Visit = c.Infer<typeof Visit>;
type LoanTerm = c.TermOf<c.Infer<typeof Loan>>;
type Loans = c.TermOf<Room>["loans"];

const Left = c.object({ found: c.boolean(), left: c.array(Loan) });
// The list without the first entry equal to `loan`.
const without = (loans: Loans, loan: LoanTerm) => c.fold(Loan, Left, loans, { found: false, left: [] }, (walk, x) =>
  c.choose(c.and(c.not(walk.found), x.$eq(loan)), { found: true, left: walk.left }, { found: walk.found, left: c.append(walk.left, x) }));

const room = (change: { readonly held?: boolean; readonly drop?: boolean } = {}) => c.machine("reading room", {
  state: Room, command: Visit, initial: [{ open: true, loans: [], log: [] }],
  update: (room, visit): c.WrittenUpdate<Room, Visit> => c.matchValue(Visit, visit, {
    take: ({ loan }): c.WrittenUpdate<Room, Visit> => c.choose(change.held === false ? c.or(room.open, c.not(room.open)) : room.open, { state: { ...room, loans: c.append(room.loans, loan), log: c.append(room.log, { kind: "taken", loan }) } }, { refused: "closed" }),
    bring: ({ loan }): c.WrittenUpdate<Room, Visit> => c.choose(room.loans.$any(x => x.$eq(loan)), c.bind(Left, without(room.loans, loan), (walked): c.WrittenUpdate<Room, Visit> =>
      ({ state: { ...room, loans: walked.left, log: change.drop ? room.log : c.append(room.log, { kind: "returned", loan }) } })), { refused: "not taken out" }),
    close: (): c.WrittenUpdate<Room, Visit> => c.choose(room.loans.$length().$eq(0), { state: { ...room, open: false } }, { refused: "books are out" }),
    reopen: (): c.WrittenUpdate<Room, Visit> => ({ state: { ...room, open: true } }),
  }),
});
const outOnlyWhileOpen = invariant<Room>("out only while open", room => c.or(room.open, room.loans.$length().$eq(0)));
// The log read from its start gives the loans there are: a law worked out by a walk, with another walk in each of its steps.
const logged = invariant<Room>("the log tells the loans", room => c.bind(c.array(Loan), c.fold(Entry, c.array(Loan), room.log, [], (loans, entry) =>
  c.choose(entry.kind.$eq("taken"), c.append(loans, entry.loan), c.bind(Left, without(loans, entry.loan), walked => walked.left))), told =>
  c.choose(told.$eq(room.loans), true, false)));
const statuses = (proof: Awaited<ReturnType<typeof proveMachine>>) => Object.fromEntries((proof as { obligations: readonly { name: string; status: string }[] }).obligations.map(item => [item.name, item.status]));

describe("a list of records with text, in Lean", () => {
  withLean("proves a machine that appends to a list and takes one entry out of it", async () => {
    const closed = transition<Room>("a closed room lends nothing", (before, after) => c.or(before.open, after.loans.$length().$eq(0)));
    const proof = await proveMachine(specifyMachine(room(), { invariants: [outOnlyWhileOpen], transitions: [closed] }), { backend: "lean", lean, search: false });
    expect(proof).toMatchObject({ status: "proved" });
    expect(proof.obligations.every(item => item.axioms!.every(axiom => ["propext", "Classical.choice", "Quot.sound"].includes(axiom)))).toBe(true);
  }, 120_000);

  withLean("proves a law worked out by a fold over the history", async () => {
    expect(statuses(await proveMachine(specifyMachine(room(), { invariants: [logged] }), { backend: "lean", lean, search: false })))
      .toStrictEqual({ initial: "proved", "state contract": "proved", "emitted commands": "proved", "the log tells the loans": "proved" });
  }, 120_000);

  withLean.each([
    ["a guard left out", { held: false }, outOnlyWhileOpen],
    ["an entry not logged", { drop: true }, logged],
  ] as const)("does not prove a machine with %s", async (_name, change, law) => {
    const proof = await proveMachine(specifyMachine(room(change), { invariants: [law] }), { backend: "lean", lean, search: false, timeoutMs: 20_000 });
    expect(proof.status).toBe("undetermined");
    expect(statuses(proof)).toMatchObject({ initial: "proved", [law.name]: "undetermined" });
  }, 120_000);

  withLean("proves two walks that answer records with text alike", async () => {
    const schema = c.object({ loans: c.array(Loan), loan: Loan });
    const input = selfTerm<c.Infer<typeof schema>>();
    const first = without(input.loans, input.loan);
    const second = c.fold(Loan, Left, input.loans, { found: false, left: [] }, (walk, x) =>
      c.choose(c.or(walk.found, x.$ne(input.loan)), { found: walk.found, left: c.append(walk.left, x) }, { found: true, left: walk.left }));
    expect(await proveEquivalent(first, second, schema, { lean })).toMatchObject({ status: "proved" });
  }, 120_000);
});

describe("a law worked out by an expression", () => {
  const State = c.object({ n: c.int().min(0).max(9), xs: c.array(c.int().min(0).max(9)).max(3), raw: c.rawString(), note: c.variants("is", { none: c.object({}), some: c.object({ flag: c.boolean() }) }) });
  type State = c.Infer<typeof State>;
  const machine = c.machine("still", { state: State, command: c.enum(["go"]), initial: [{ n: 0, xs: [], raw: "", note: { is: "some", flag: true } }], update: state => ({ state }) });
  const reasonOf = async (law: (state: c.TermOf<State>) => unknown) => {
    const proof = await proveMachine(specifyMachine(machine, { invariants: [invariant<State>("law", law as never), invariant<State>("other", state => state.n.$gte(0))] }), { backend: "lean", search: false, ...nowhere });
    return proof.obligations.find(item => item.name === "law")!.reason;
  };

  // Lean's functions throw nothing, so a law that throws in chisel, which breaks it, would be read as one that answers.
  it.each<[string, (state: any) => unknown, string]>([
    ["a sum that may pass the whole numbers chisel keeps", state => c.bind(c.int(), c.arithmetic("add", state.n, 1), sum => c.choose(sum.$gt(0), true, false)), "it works out add"],
    ["a value a schema with an invariant may refuse", state => c.bind(c.int().max(5), state.n, n => c.choose(n.$gte(0), true, false)), "it binds a value whose schema is wider than the one it is bound under"],
    ["a list bound under a narrower length", state => c.bind(c.array(c.int()).max(1), c.append(state.xs, 1), xs => c.choose(xs.$length().$gt(0), true, false)), "it binds a value under a schema with an invariant of its own"],
    ["text as written bound as normalised text", state => c.bind(c.string(), state.raw, text => c.choose(text.$eq(""), true, false)), "it binds a value whose schema is wider than the one it is bound under"],
    ["a value an enum does not have", state => c.bind(c.enum(["a"]), c.choose(state.n.$eq(0), "a", "b" as never), kind => c.choose(kind.$eq("a"), true, false)), "it writes a value the schema refuses"],
    ["a field only some cases have", state => c.bind(c.boolean(), state.note.flag, flag => c.choose(flag.$eq(true), true, false)), "it binds a field that only some cases of a sum have"],
  ])("is not read where it may throw: %s", async (_name, law, why) => {
    expect(await reasonOf(law)).toBe(`Lean has no translation of a law that may throw: ${why}`);
  });

  it("is read where a choice settles the case that has the field", async () => {
    const law = (state: c.TermOf<State>) => c.matchValue(State.shape.note, state.note, { none: () => true, some: ({ flag }) => c.bind(c.boolean(), flag, held => c.choose(held, true, c.choose(held, false, true))) });
    expect(await reasonOf(law)).toBe("no lean executable was found (set options.lean or CHISEL_LEAN)");
  });

  withLean("leaves only its own obligation open where it is not read", async () => {
    const proof = await proveMachine(specifyMachine(machine, { invariants: [
      invariant<State>("unread", state => c.bind(c.int(), c.arithmetic("add", state.n, 1), sum => c.choose(sum.$gt(0), true, false))),
      invariant<State>("read", state => state.n.$lte(9))] }), { backend: "lean", lean, search: false });
    expect(proof.status).toBe("undetermined");
    expect(statuses(proof)).toMatchObject({ initial: "undetermined", "state contract": "proved", unread: "undetermined", read: "proved" });
  }, 120_000);

  it("is a whole comparison only of two values of one shape", async () => {
    const Two = c.object({ a: c.object({ x: c.int() }), b: c.object({ y: c.int() }) });
    const two = c.machine("two", { state: Two, command: c.enum(["go"]), initial: [{ a: { x: 0 }, b: { y: 0 } }], update: state => ({ state }) });
    const specification = specifyMachine(two, { invariants: [invariant<c.Infer<typeof Two>>("alike", ((state: c.TermOf<c.Infer<typeof Two>>) => c.not((state.a as never as { $eq(other: unknown): c.Rule }).$eq(state.b))) as never)] });
    expect(checkMachine(specification, { maxDepth: 1 } as never).status).not.toBe("broken");
    const proof = await proveMachine(specification, { backend: "lean", search: false, ...nowhere });
    expect(proof.obligations.find(item => item.name === "alike")!.reason).toBe("Lean has no translation of a comparison of two values whose schema shapes differ");
  });
});
