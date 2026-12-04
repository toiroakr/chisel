import { spawnSync } from "node:child_process";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const lean = process.env.CHISEL_LEAN ?? "lean";
const hasLean = spawnSync(lean, ["--version"]).status === 0;
const withLean = (name: string, body: () => Promise<void>) => (hasLean ? it : it.skip)(name, body, 180_000);
const nowhere = { lean: "/nonexistent/lean" };

const Line = c.object({ id: c.int().min(1).max(99), qty: c.int().min(0).max(9) });
const Cart = c.object({ open: c.boolean(), lines: c.array(Line).max(3) });
type Carted = c.Infer<typeof Cart>;
type Lined = c.Infer<typeof Line>;
const Command = c.enum(["bump", "close"] as const);

const cart = (bump: (lines: c.TermOf<readonly Lined[]>) => unknown) => c.machine("cart", {
  state: Cart, command: Command, initial: [{ open: true, lines: [{ id: 1, qty: 1 }, { id: 2, qty: 2 }] }],
  update: (state: c.TermOf<Carted>, command: c.TermOf<string>) => c.choose(command.$eq("bump"), { state: { open: state.open, lines: bump(state.lines) } }, { state: { open: false as const, lines: state.lines } }) as never,
} as never);
const grows = c.transition<Lined>("a line never loses quantity", { each: "lines", by: "id" }, (before, after) => after.qty.$gte(before.qty));

const names = (proof: { readonly obligations: readonly { readonly name: string; readonly status: string }[] }) => proof.obligations.map(item => `${item.name}: ${item.status}`);
const bumped = cart(lines => c.choose(lines.$all(line => line.qty.$lt(9)), c.map(Line, Line, lines as never, line => c.construct(Line, { id: line.id, qty: line.qty.$plus(1) } as never) as never), lines));

describe("the Lean backend reads a transition over the records of a field", () => {
  withLean("proves it over every list, as three obligations", async () => {
    const proof = await v.proveMachine(v.specifyMachine(bumped, { invariants: [], transitions: [grows] }), { backend: "lean", lean });
    expect(names(proof)).toStrictEqual([
      "initial: proved", "state contract: proved", "emitted commands: proved",
      "a line never loses quantity: keys at lines distinct initially: proved",
      "a line never loses quantity: keys at lines stay distinct: proved",
      "a line never loses quantity: proved",
    ]);
    expect(proof.status).toBe("proved");
    const source = proof.obligations.at(-1)!.source!;
    expect(source).toContain("(∀ ra");
    expect(source).toContain("List.Nodup (List.map (fun r => (r).1)");
    expect(source).not.toContain("sorry");
  });

  it("is broken, with the trace of checkMachine, where a pair of records breaks the condition", async () => {
    const shrinking = cart(lines => c.map(Line, Line, lines as never, line => c.construct(Line, { id: line.id, qty: c.arithmetic("subtract", line.qty, 1) } as never) as never));
    const proof = await v.proveMachine(v.specifyMachine(shrinking, { invariants: [], transitions: [grows] }), { backend: "lean", ...nowhere });
    expect(proof.status).toBe("broken");
    if (proof.status === "broken") expect(proof.reason).toContain("a line never loses quantity");
  });

  it("stays undetermined, naming the obligation, where an update can give two records one key", async () => {
    const Pick = c.object({ n: c.int().min(1).max(3) });
    const clash = c.machine("clash", {
      state: c.object({ lines: c.array(Line).max(3) }), command: Pick, initial: [{ lines: [{ id: 1, qty: 0 }] }],
      update: (_state: never, command: c.TermOf<c.Infer<typeof Pick>>) => ({ state: { lines: [{ id: command.n, qty: 0 }, { id: 1, qty: 0 }] } }),
    } as never);
    const specification = v.specifyMachine(clash, { invariants: [], transitions: [grows] });
    expect((await v.proveMachine(specification, { backend: "lean", ...nowhere })).status).toBe("broken");
    const proof = await v.proveMachine(specification, { backend: "lean", ...nowhere, search: false });
    expect(proof.status).toBe("undetermined");
    expect(proof.obligations.find(item => item.name === "a line never loses quantity: keys at lines distinct initially")).toMatchObject({ status: "undetermined" });
  });

  withLean("pairs the entries of a record by their keys", async () => {
    const Stock = c.object({ stock: c.record(c.int().min(0).max(9)) });
    type Stocked = c.Infer<typeof Stock>;
    const filled = c.machine("stock", {
      state: Stock, command: c.enum(["fill", "clear"] as const), initial: [{ stock: { a: 1 } }],
      update: (state: c.TermOf<Stocked>, command: c.TermOf<string>) => c.choose(command.$eq("fill"), { state: { stock: { a: 1, b: 1 } } }, { state }),
    } as never);
    const setsOne = c.transition<number>("an entry only changes to one", { each: "stock" }, (_before, after) => after.$eq(1));
    const proof = await v.proveMachine(v.specifyMachine(filled, { invariants: [], transitions: [setsOne] }), { backend: "lean", lean });
    expect(names(proof).slice(-3)).toStrictEqual([
      "an entry only changes to one: keys at stock distinct initially: proved", "an entry only changes to one: keys at stock stay distinct: proved", "an entry only changes to one: proved",
    ]);
    expect(proof.status).toBe("proved");
  });

  withLean("pairs the records of every state a command with effects can end in", async () => {
    const writes = c.machine("cart", {
      state: Cart, command: Command, initial: [{ open: true, lines: [{ id: 1, qty: 1 }] }],
      update: (state: c.TermOf<Carted>, command: c.TermOf<string>) => c.choose(command.$eq("bump"),
        { effects: [
          c.effect<Carted>("close", { open: false as const, lines: state.lines }),
          c.effect<Carted>("bump", { open: false as const, lines: c.choose(state.lines.$all(line => line.qty.$lt(9)), c.map(Line, Line, state.lines as never, line => c.construct(Line, { id: line.id, qty: line.qty.$plus(1) } as never) as never), state.lines) }),
        ] },
        { state }),
    } as never);
    const proof = await v.proveMachine(v.specifyMachine(writes, { invariants: [], transitions: [grows] }), { backend: "lean", lean });
    expect(names(proof)).toStrictEqual([
      "initial: proved", "state contract: proved", "emitted commands: proved",
      "a line never loses quantity: keys at lines distinct initially: proved",
      "a line never loses quantity: keys at lines stay distinct: proved",
      "a line never loses quantity: proved",
    ]);
    expect(proof.status).toBe("proved");
  });

  it("names the construct of an each it does not read", async () => {
    const Priced = c.object({ id: c.decimal(2), qty: c.int().min(0).max(9) });
    const State = c.object({ lines: c.array(Priced).max(2), note: c.object({ rows: c.array(Line).max(2) }).optional() });
    const declaration = c.machine("priced", { state: State, command: c.boolean(), initial: [{ lines: [] }], update: (state: never) => ({ state }) } as never);
    const reason = async (transition: ReturnType<typeof c.transition>) => {
      const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants: [], transitions: [transition] }), { backend: "lean", ...nowhere });
      return proof.obligations.find(item => item.name === transition.name)?.reason;
    };
    const decimalKey = c.transition<c.Infer<typeof Priced>>("by a decimal", { each: "lines", by: "id" }, (before, after) => after.qty.$gte(before.qty));
    expect(await reason(decimalKey)).toBe("Lean has no translation of a transition over the elements at lines paired by id, a decimal (a key is read as text or a whole number)");
    const throughOptional = c.transition<Lined>("through an optional", { each: "note.rows", by: "id" }, (before, after) => after.qty.$gte(before.qty));
    expect(await reason(throughOptional)).toBe("Lean has no translation of a transition over the records at note.rows, reached through a field of kind optional (only the fields of objects are walked)");
  });
});
