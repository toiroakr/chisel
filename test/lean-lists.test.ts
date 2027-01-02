import { spawnSync } from "node:child_process";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { terms } from "../src/lift.js";
import { machine as plainMachine, same, specify } from "../src/plain.js";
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

describe("a field that may be left out, in Lean", () => {
  const Ticket = c.object({ holder: c.string(), left: c.int().min(0).max(3), marks: c.array(c.object({ at: c.string() })) });
  const Desk = c.object({ ticket: Ticket.optional(), log: c.array(c.string()) });
  const Ask = c.variants("op", { issue: c.object({ holder: c.string() }), use: c.object({ at: c.string() }), end: c.object({}) });
  type Desk = c.Infer<typeof Desk>;
  type Ask = c.Infer<typeof Ask>;
  // The type of an object's term has no $hasKey, which `terms` writes for a field that may be left out.
  const held = (desk: c.TermOf<Desk>): c.Rule => (desk as never as { $hasKey(key: string): c.Rule }).$hasKey("ticket");
  const desk = (asks = true) => c.machine("desk", {
    state: Desk, command: Ask, initial: [{ log: [] }],
    update: (desk, ask): c.WrittenUpdate<Desk, Ask> => c.matchValue(Ask, ask, {
      issue: ({ holder }): c.WrittenUpdate<Desk, Ask> => c.choose(held(desk), { refused: "issued" }, { state: { ticket: { holder, left: 3, marks: [] }, log: desk.log } }),
      use: ({ at }): c.WrittenUpdate<Desk, Ask> => c.choose(c.and(asks ? held(desk) : c.not(desk.log.$length().$lt(0)), desk.ticket.left.$gt(0)),
        { state: { ticket: { holder: desk.ticket.holder, left: 0, marks: c.append(desk.ticket.marks, { at }) }, log: c.append(desk.log, at) } } as never, { refused: "no ticket" }),
      end: (): c.WrittenUpdate<Desk, Ask> => c.choose(held(desk), { state: desk }, { state: { log: [] } }),
    }),
  });
  const logged = invariant<Desk>("only a ticket is logged", desk => c.or(held(desk), desk.log.$length().$eq(0)));
  const marked = invariant<Desk>("a mark uses the ticket up", desk => c.or(c.not(held(desk)), c.or(desk.ticket.marks.$length().$eq(0), desk.ticket.left.$eq(0))));
  const wrong = invariant<Desk>("nothing is marked", desk => c.or(c.not(held(desk)), desk.ticket.marks.$length().$eq(0)));

  withLean("is read where a choice found it there, and the proof takes both", async () => {
    const proof = await proveMachine(specifyMachine(desk(), { invariants: [logged, marked, wrong] }), { backend: "lean", lean, search: false, timeoutMs: 20_000 });
    expect(statuses(proof)).toStrictEqual({ initial: "proved", "state contract": "proved", "emitted commands": "proved", [logged.name]: "proved", [marked.name]: "proved", [wrong.name]: "undetermined" });
  }, 120_000);

  it("is refused where nothing asked whether it is there", async () => {
    const proof = await proveMachine(specifyMachine(desk(false), { invariants: [logged] }), { backend: "lean", search: false, ...nowhere });
    expect(proof.obligations.find(item => item.name === logged.name)!.reason).toContain("Lean has no translation of");
  });
});

describe("the cases choices leave a sum, in Lean", () => {
  const Form = c.variants("is", { open: c.object({ note: c.string() }), sent: c.object({ note: c.string(), to: c.string() }) });
  const State = c.object({ form: Form, notes: c.array(c.string()) });
  type State = c.Infer<typeof State>;
  type Command = "go";
  const machine = (to: (form: any, or: (value: unknown) => unknown) => unknown) => c.machine("form", {
    state: State, command: c.enum(["go"]), initial: [{ form: { is: "open", note: "" }, notes: [] }],
    update: (state): c.WrittenUpdate<State, Command> => to(state.form, note => ({ state: { form: state.form, notes: c.append(state.notes, note as never) } })) as never,
  });
  const kept = invariant<State>("no note before one is sent", state => c.or(state.form.is.$eq("sent"), state.notes.$length().$eq(0)));
  const refused = (to: Parameters<typeof machine>[0]) => proveMachine(specifyMachine(machine(to), { invariants: [kept] }), { backend: "lean", search: false, ...nowhere })
    .then(proof => proof.obligations.find(item => item.name === kept.name)!.reason);

  withLean("leave out a side that no case comes to", async () => {
    // Past both cases nothing is left, and `to`, which no case has there, is not read.
    const proof = await proveMachine(specifyMachine(machine((form, add) => c.choose(form.is.$eq("open"), { refused: "open" }, c.choose(form.is.$eq("sent"), add(form.to) as never, add(form.to) as never))), { invariants: [kept] }), { backend: "lean", lean, search: false });
    expect(proof).toMatchObject({ status: "proved" });
  }, 120_000);

  it("are needed to take a field only some of them have", async () => {
    expect(await refused((_form, add) => add(_form.to))).toBe("Lean has no translation of the field to, which only some cases of a sum have, taken where a value is required");
    // What the other side of a comparison says is not known of a case that is still open.
    expect(await refused((form, add) => c.choose(form.is.$eq("sent"), { refused: "sent" }, add(form.to) as never))).toContain("only some cases of a sum have");
  });
});

// How `terms` writes `list.filter((_, i) => i !== list.findIndex(...))`: one walk counts to the element, another keeps every other place.
describe("a walk that counts, in Lean", () => {
  const Found = c.object({ index: c.int(), held: c.int() });
  const Kept = c.object({ index: c.int(), held: c.array(Loan) });
  const past = (loans: Loans, loan: LoanTerm, by = 1) => c.bind(Found, c.fold(Loan, Found, loans, { index: 0, held: -1 }, (walk, x) => c.choose(walk.held.$gte(0),
    { index: c.arithmetic("add", walk.index, by), held: walk.held }, c.choose(x.$eq(loan), { index: c.arithmetic("add", walk.index, by), held: walk.index }, { index: c.arithmetic("add", walk.index, by), held: walk.held }))),
  found => c.bind(Kept, c.fold(Loan, Kept, loans, { index: 0, held: [] }, (walk, x) => c.choose(walk.index.$ne(found.held),
    { index: c.arithmetic("add", walk.index, by), held: c.append(walk.held, x) }, { index: c.arithmetic("add", walk.index, by), held: walk.held })), kept => kept.held));
  const counted = (by: number) => c.machine("counted room", {
    state: Room, command: Visit, initial: [{ open: true, loans: [], log: [] }],
    update: (room, visit): c.WrittenUpdate<Room, Visit> => c.matchValue(Visit, visit, {
      take: ({ loan }): c.WrittenUpdate<Room, Visit> => c.choose(room.open, { state: { ...room, loans: c.append(room.loans, loan), log: c.append(room.log, { kind: "taken", loan }) } }, { refused: "closed" }),
      bring: ({ loan }): c.WrittenUpdate<Room, Visit> => c.choose(room.loans.$any(x => x.$eq(loan)), { state: { ...room, loans: past(room.loans, loan, by), log: c.append(room.log, { kind: "returned", loan }) } }, { refused: "not taken out" }),
      close: (): c.WrittenUpdate<Room, Visit> => c.choose(room.loans.$length().$eq(0), { state: { ...room, open: false } }, { refused: "books are out" }),
      reopen: (): c.WrittenUpdate<Room, Visit> => ({ state: { ...room, open: true } }),
    }),
  });
  const told = invariant<Room>("the log tells the loans", room => c.bind(c.array(Loan), c.fold(Entry, c.array(Loan), room.log, [], (loans, entry) =>
    c.choose(entry.kind.$eq("taken"), c.append(loans, entry.loan), past(loans, entry.loan))), told => c.choose(told.$eq(room.loans), true, false)));

  withLean("is read as the list without that element, in an update and in a law", async () => {
    expect(statuses(await proveMachine(specifyMachine(counted(1), { invariants: [told] }), { backend: "lean", lean, search: false })))
      .toStrictEqual({ initial: "proved", "state contract": "proved", "emitted commands": "proved", [told.name]: "proved" });
  }, 120_000);

  withLean("is not proved where the places do not line up", async () => {
    // The update counts by nought, so the walk that leaves an element out never passes the place it looks for.
    const proof = await proveMachine(specifyMachine(counted(0), { invariants: [told] }), { backend: "lean", lean, search: false, timeoutMs: 20_000 });
    expect(statuses(proof)).toMatchObject({ initial: "proved", [told.name]: "undetermined" });
  }, 120_000);

  // A list holds fewer than 2^32 elements, so a whole number that grows by a constant a step stays one chisel keeps; any other sum may not.
  const Sums = c.object({ n: c.int(), m: c.int() });
  const Numbers = c.object({ xs: c.array(c.int().min(0).max(1)).max(2) });
  const numbers = c.machine("numbers", { state: Numbers, command: c.enum(["go"]), initial: [{ xs: [] }], update: state => ({ state }) });
  const reasonOf = async (step: (walk: any, x: any) => unknown, start: unknown = { n: 0, m: 0 }) => {
    const law = invariant<c.Infer<typeof Numbers>>("law", state => c.bind(Sums, c.fold(c.int(), Sums, state.xs, start as never, step as never), sums => c.choose(sums.n.$gte(0), true, false)));
    return (await proveMachine(specifyMachine(numbers, { invariants: [law] }), { backend: "lean", search: false, ...nowhere })).obligations.find(item => item.name === "law")!.reason;
  };
  const refusedSum = "Lean has no translation of a law that may throw: it works out add";
  const plus = (a: unknown, b: unknown) => c.arithmetic("add", a as never, b as never);
  it.each<[string, (walk: any, x: any) => unknown, unknown, boolean]>([
    ["by a constant", walk => ({ n: plus(walk.n, 1), m: walk.n }), undefined, true],
    ["by a constant written first, with the two fields crossed", walk => ({ n: plus(2, walk.m), m: plus(walk.n, 3) }), undefined, true],
    ["by itself", walk => ({ n: plus(walk.n, walk.n), m: 0 }), undefined, false],
    ["by a number of the element", (walk, x) => ({ n: plus(walk.n, x), m: 0 }), undefined, false],
    ["from a field that is written a number of the element", (walk, x) => ({ n: plus(walk.m, 1), m: x }), undefined, false],
    ["by a constant a long list takes past the numbers chisel keeps", walk => ({ n: plus(walk.n, 2 ** 21), m: 0 }), undefined, false],
    ["from a start at the end of them", walk => ({ n: plus(walk.n, 1), m: 0 }), { n: Number.MAX_SAFE_INTEGER, m: 0 }, false],
  ])("is no sum that may throw only where it grows %s", async (_name, step, start, read) => {
    expect(await reasonOf(step, start)).toBe(read ? "no lean executable was found (set options.lean or CHISEL_LEAN)" : refusedSum);
  });
});

describe("a list written as another kind of list, in Lean", () => {
  const Plain = c.object({ kind: c.literal("taken"), loan: Loan });
  const Wide = c.object({ kind: c.enum(["taken", "returned"]), loan: Loan.optional(), note: c.string().optional() });
  const Held = c.object({ loans: c.array(Loan) });
  type Held = c.Infer<typeof Held>;
  const held = c.machine("held", { state: Held, command: c.variants("op", { take: c.object({ loan: Loan }) }), initial: [{ loans: [] }], update: (held, { loan }) => ({ state: { loans: c.append(held.loans, loan) } }) });
  const empty = (same: boolean) => invariant<Held>("law", held => c.bind(c.array(c.literal("never")), [], none => c.choose(same ? (held.loans as any).$eq(none) : c.or((held.loans as any).$ne(none), held.loans.$length().$eq(0)), true, false)));
  const written = invariant<Held>("as many", held => c.bind(c.array(Plain), c.map(Loan, Plain, held.loans, loan => ({ kind: "taken" as const, loan })), plain =>
    c.bind(c.array(Wide), c.fold(Plain, c.array(Wide), plain, [], (all, x) => c.append(all, x as never)), wide => c.choose(wide.$length().$eq(held.loans.$length()), true, false))));

  withLean("gives each field that may be left out, and is never one of another kind of element unless both are empty", async () => {
    const statusOf = async (law: typeof written) => statuses(await proveMachine(specifyMachine(held, { invariants: [law] }), { backend: "lean", lean, search: false, timeoutMs: 20_000 }))[law.name];
    expect(await statusOf(written)).toBe("proved");
    expect(await statusOf(empty(false))).toBe("proved");
    expect(await statusOf(empty(true))).toBe("undetermined");
  }, 120_000);
});

describe("a law that is a fold over the state, in Lean", () => {
  const State = c.object({ xs: c.array(c.int()).max(2) });
  type State = c.Infer<typeof State>;
  const flat = c.machine("flat", { state: State, command: c.variants("op", { clear: c.object({}) }), initial: [{ xs: [] }], update: () => ({ state: { xs: [] } }) });
  const law = (output: unknown, seed: boolean) => invariant<State>("law", state => c.fold(c.int(), output as ReturnType<typeof c.boolean>, state.xs, seed, kept => kept as never));
  const statusOf = async (output: unknown, seed: boolean) => statuses(await proveMachine(specifyMachine(flat, { invariants: [law(output, seed)] }), { backend: "lean", lean, search: false, timeoutMs: 20_000 })).law;

  withLean("is read where it answers a boolean, or a literal that is one", async () => {
    expect(await statusOf(c.boolean(), true)).toBe("proved");
    expect(await statusOf(c.literal(true), true)).toBe("proved");
    expect(await statusOf(c.literal(false), false)).not.toBe("proved");
  }, 120_000);
});

// The folds `terms` writes are matched by their text, so this holds the two together.
describe("a machine written with functions of values, in Lean", () => {
  const Book = c.object({ name: c.enum(["a", "b"]) });
  const Note = c.object({ kind: c.enum(["taken", "returned"]), book: Book.optional() });
  const Shelf = c.object({ out: c.array(Book), log: c.array(Note).max(3) });
  const erase = <T>(list: readonly T[], x: T) => { const at = list.findIndex(y => same(x, y)); return list.filter((_, i) => i !== at); };
  const shelf = () => specify(plainMachine("shelf", {
    state: Shelf, command: c.variants("op", { take: c.object({ book: Book }), bring: c.object({ book: Book }) }), initial: [{ out: [], log: [] }],
    update: (state, { op, book }) => state.log.length >= 3 ? { state }
      : op === "take" ? { state: { out: [...state.out, book], log: [...state.log, { kind: "taken", book }] } }
      : state.out.some(x => same(x, book)) ? { state: { out: erase(state.out, book), log: [...state.log, { kind: "returned", book }] } } : { state },
  }), {
    invariants: {
      "the log tells what is out": ({ out, log }) => same(
        log.reduce<readonly c.Infer<typeof Note>[]>((open, e) => {
          if (e.kind === "taken") return [...open, e];
          const undone = { ...e, kind: "taken" as const };
          return open.some(x => same(x, undone)) ? erase(open, undone) : [...open, e];
        }, []),
        out.map(book => ({ kind: "taken" as const, book }))),
    },
  });

  withLean("proves a law that takes elements out with findIndex and filter", async () => {
    const proof = await proveMachine(terms(shelf()).specification, { backend: "lean", lean, search: false });
    expect(statuses(proof)).toStrictEqual({ initial: "proved", "state contract": "proved", "emitted commands": "proved", "the log tells what is out": "proved" });
  }, 120_000);
});
