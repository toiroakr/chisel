import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { check as checkTla } from "../src/manyan-check.js";
import { interleavingsToTla } from "../src/tla.js";
import { signed } from "./fixtures/interleave-signed-zero.spec.js";
import { validateTranslation } from "../src/tla-validate.js";

const Stock = c.object({ stock: c.int().min(0).max(1), a: c.boolean(), b: c.boolean() });
type Shop = c.Infer<typeof Stock>;
const Buy = c.variants("type", { buy: c.object({ customer: c.enum(["a", "b"] as const) }) });
const start: Shop = { stock: 1, a: false, b: false };

// Reads the stock, then writes the stock and the buyer's own flag from what it read.
function shop(options: { readonly ifUnchanged?: boolean; readonly writes?: readonly string[] } = {}) {
  return c.machine("shop", {
    state: Stock, command: Buy, initial: [start],
    update: ((state: c.TermOf<Shop>, command: c.TermOf<c.Infer<typeof Buy>>) => ({
      effects: c.choose<readonly c.Effect<Shop>[]>(state.stock.$gte(1), [
        c.effect<Shop>("take", {
          stock: state.stock.$minus(1),
          a: c.choose<boolean>((command as never as c.TermOf<{ customer: string }>).customer.$eq("a"), true, state.a),
          b: c.choose<boolean>((command as never as c.TermOf<{ customer: string }>).customer.$eq("b"), true, state.b),
        }, options),
      ], []),
    })) as never,
  });
}

const once = c.invariant<Shop>("the last unit is sold once", state => state.a.$eq(false).$or(state.b.$eq(false)));
const both = [{ type: "buy" as const, customer: "a" as const }, { type: "buy" as const, customer: "b" as const }];

describe("effects that write only what they change", () => {
  it("lets an effect guard its write on nothing having been written since the command read the state", () => {
    const result = c.runMachine(shop({ ifUnchanged: true }), start, { type: "buy", customer: "a" });
    expect(result.state).toStrictEqual({ stock: 0, a: true, b: false });
  });
});

describe("two copies of a command interleaving on one shared state", () => {
  it("keeps both signs of zero when a stale write depends on the sign at the read", async () => {
    const spec = signed;
    const copies = spec.interleavings!.copies;
    const positive = { n: 0, locked: false }, negative = { n: -0, locked: false };
    expect(v.checkInterleavings(spec, { copies, starts: [positive] }).status).toBe("held");
    for (const opts of [{}, { starts: [positive, negative] }, { starts: [negative, positive] }]) {
      const result = v.checkInterleavings(spec, { copies, ...opts });
      expect(result).toMatchObject({ status: "broken", counterexample: { start: negative } });
    }
    expect(await v.checkInterleavingsTla(spec, { copies })).toMatchObject({
      status: "undetermined", reason: expect.stringContaining("negative zero"),
    });
    expect(() => interleavingsToTla(spec, { copies })).toThrow(/negative zero/);
  });

  it("keeps distinct terminal states even when their JSON is identical", () => {
    const state = c.object({ n: c.int().min(0).max(0) });
    const machine = c.machine("signs", {
      state, command: c.object({}), initialFrom: { schema: state }, update: s => ({ state: s }),
    });
    const spec = v.specifyMachine(machine, { invariants: [] });
    const report = v.checkInterleavings(spec, { copies: [{}] });
    expect(report.status).toBe("held");
    expect(report.terminals.map(t => t.state.n)).toStrictEqual([0, -0]);
    expect(v.checkInterleavings(spec, { copies: [{}], maxStates: 2 }).status).toBe("undetermined");
  });

  it("finds the lost update of a write that is not guarded, with the order of the steps", () => {
    const report = v.checkInterleavings(v.specifyMachine(shop(), { invariants: [once] }), { copies: both });
    expect(report).toMatchObject({ status: "broken", counterexample: { reason: "Invariant the last unit is sold once failed" } });
    const steps = report.counterexample!.steps;
    expect(steps.map(step => step.action)).toStrictEqual(["read", "read", "write", "write"]);
    expect(steps.slice(0, 2).map(step => step.copy).sort()).toStrictEqual([0, 1]);
    expect(steps.slice(2).map(step => step.effect)).toStrictEqual(["take", "take"]);
  });

  it("holds when the write is guarded, and one of the copies ends refused", () => {
    const report = v.checkInterleavings(v.specifyMachine(shop({ ifUnchanged: true }), { invariants: [once] }), { copies: both });
    expect(report.status).toBe("held");
    expect(report.terminals.map(item => item.statuses.join("/"))).toContain("finished/refused");
    expect(report.terminals.map(item => item.statuses.join("/"))).toContain("refused/finished");
    expect([...new Set(report.terminals.map(item => `${item.state.stock}/${item.state.a}/${item.state.b}`))].sort()).toStrictEqual(["0/false/true", "0/true/false"]);
  });

  it("writes the fields it names instead of the ones that changed", () => {
    const report = v.checkInterleavings(v.specifyMachine(shop({ writes: ["stock"] }), { invariants: [once] }), { copies: both });
    expect(report.status).toBe("held");
    expect(report.terminals.every(item => item.state.a === false && item.state.b === false)).toBe(true);
  });

  it("reads and writes in one step for a command that declares a state instead of effects", () => {
    const Counter = c.object({ count: c.int().min(0).max(2) });
    const counting = c.machine("counting", {
      state: Counter, command: c.enum(["add"] as const), initial: [{ count: 0 }],
      update: state => ({ state: { count: state.count.$plus(1) } }),
    });
    const report = v.checkInterleavings(v.specifyMachine(counting), { copies: ["add", "add"] });
    expect(report.status).toBe("held");
    expect(report.terminals.map(item => item.state.count)).toStrictEqual([2]);
  });

  it("starts the next command of a copy with a new read after its effects and the commands they emit", () => {
    const Tally = c.object({ n: c.int().min(0).max(2), done: c.int().min(0).max(2) });
    type Tallied = c.Infer<typeof Tally>;
    const tallying = c.machine("tallying", {
      state: Tally, command: c.enum(["bump", "after"] as const), initial: [{ n: 0, done: 0 }],
      update: ((state: c.TermOf<Tallied>, command: c.TermOf<"bump" | "after">) => c.choose(command.$eq("bump"),
        { effects: [c.effect<Tallied>("count", { n: state.n.$plus(1), done: state.done })], commands: ["after"] } as never,
        { state: { n: state.n, done: state.done.$plus(1) } } as never)) as never,
    });
    const report = v.checkInterleavings(v.specifyMachine(tallying), { copies: ["bump", "bump"] });
    expect(report.status).toBe("held");
    expect(report.terminals.every(item => item.statuses.join("/") === "finished/finished")).toBe(true);
    expect(report.terminals.every(item => item.state.done === 2)).toBe(true);
    expect(report.terminals.map(item => item.state.n).sort()).toStrictEqual([1, 2]);
  });

  it("stays undetermined past the number of copies it is allowed", () => {
    const report = v.checkInterleavings(v.specifyMachine(shop(), { invariants: [once] }), { copies: [...both, ...both.slice(0, 1)] });
    expect(report).toMatchObject({ status: "undetermined", reason: "3 copies exceed maxCopies (2)" });
    expect(v.checkInterleavings(v.specifyMachine(shop({ ifUnchanged: true }), {}), { copies: [...both, ...both.slice(0, 1)], maxCopies: 3 }).status).toBe("held");
  });

  it("stays undetermined when it reaches maxStates before it has seen every interleaving", () => {
    expect(v.checkInterleavings(v.specifyMachine(shop({ ifUnchanged: true })), { copies: both, maxStates: 3 }))
      .toMatchObject({ status: "undetermined" });
  });
});

describe("copies interleaving on one shared state, in TLA+", () => {
  it("finds the lost update of an unguarded write and holds for a guarded one", async () => {
    const unguarded = v.specifyMachine(shop(), { invariants: [once] });
    const guarded = v.specifyMachine(shop({ ifUnchanged: true }), { invariants: [once] });
    expect(await v.checkInterleavingsTla(unguarded, { copies: both })).toMatchObject({ status: "broken", reason: "the last unit is sold once" });
    expect((await v.checkInterleavingsTla(guarded, { copies: both })).status).toBe("held");
  });

  it("agrees with the native checker on the fields a write names", async () => {
    const specification = v.specifyMachine(shop({ writes: ["stock"] }), { invariants: [once] });
    expect(v.checkInterleavings(specification, { copies: both }).status).toBe("held");
    expect((await v.checkInterleavingsTla(specification, { copies: both })).status).toBe("held");
  });

  describe("a command that emits commands", () => {
    const Tally = c.object({ n: c.int().min(0).max(2) });
    type Tallied = c.Infer<typeof Tally>;
    const Go = c.enum(["go", "more", "again", "nope"] as const);
    const emitting = (emitted: "more" | "again" | "nope") => c.machine("emitting", {
      state: Tally, command: Go, initial: [{ n: 0 }],
      update: ((state: c.TermOf<Tallied>, command: c.TermOf<"go" | "more" | "again" | "nope">) => c.choose(command.$eq("go"),
        { effects: [c.effect<Tallied>("count", { n: 1 })], commands: [emitted] } as never,
        c.choose(command.$eq("again"), { state: { n: state.n }, commands: ["again"] } as never, { state: { n: 2 } } as never))) as never,
    });
    const both = async (specification: ReturnType<typeof v.specifyMachine<Tallied, never>>, options: { readonly copies: readonly never[]; readonly maxCommands?: number }) =>
      [v.checkInterleavings(specification as never, options as never).status, (await v.checkInterleavingsTla(specification as never, options as never)).status];

    it("runs the emitted command after the ones queued, as the native checker does", async () => {
      expect(await both(v.specifyMachine(emitting("more")) as never, { copies: ["go", "go"] as never })).toStrictEqual(["held", "held"]);
    });

    it("appends an emitted command behind the ones already queued", async () => {
      const Order = c.enum(["go", "p", "q"] as const);
      const ordered = c.machine("ordered", {
        state: Tally, command: Order, initial: [{ n: 0 }],
        update: ((state: c.TermOf<Tallied>, command: c.TermOf<"go" | "p" | "q">) => c.choose(command.$eq("go"),
          { state: { n: 0 }, commands: ["q"] } as never,
          c.choose(command.$eq("p"), { state: { n: 1 } } as never,
            c.choose(state.n.$eq(1), { state: { n: 2 } } as never, { state: { n: state.n } } as never)))) as never,
      });
      const reached2 = c.invariant<Tallied>("n stays below 2", state => state.n.$lt(2));
      expect(await both(v.specifyMachine(ordered, { invariants: [reached2] }) as never, { copies: ["go", "p"] as never })).toStrictEqual(["broken", "broken"]);
    });

    it("finds a state only an emitted command reaches", async () => {
      const never2 = c.invariant<Tallied>("n stays below 2", state => state.n.$lt(2));
      const specification = v.specifyMachine(emitting("more"), { invariants: [never2] });
      expect(await both(specification as never, { copies: ["go"] as never })).toStrictEqual(["broken", "broken"]);
    });

    it("stays undetermined where a copy runs past maxCommands, as the native checker does", async () => {
      const specification = v.specifyMachine(emitting("again"));
      expect(await both(specification as never, { copies: ["again"] as never, maxCommands: 3 })).toStrictEqual(["undetermined", "undetermined"]);
    });

    it("is broken where the emitted command is not a command of the machine", async () => {
      const Narrow = c.enum(["go", "more"] as const);
      const bad = c.machine("bad", {
        state: Tally, command: Narrow, initial: [{ n: 0 }],
        update: (() => ({ state: { n: 1 }, commands: ["nope"] })) as never,
      });
      expect(v.checkInterleavings(v.specifyMachine(bad), { copies: ["go"] }).status).toBe("broken");
      expect((await v.checkInterleavingsTla(v.specifyMachine(bad), { copies: ["go"] })).status).toBe("broken");
    });
  });
});

describe("what an effect and an interleaving declaration are checked for", () => {
  it("writes the removal of an optional field a copy made", () => {
    const Notes = c.object({ n: c.int().min(0).max(1), note: c.string().optional() });
    const notes = c.machine("notes", {
      state: Notes, command: c.enum(["clear"] as const), initial: [{ n: 0, note: "x" }],
      update: state => ({ effects: [c.effect<c.Infer<typeof Notes>>("drop", { n: state.n })] }),
    });
    const report = v.checkInterleavings(v.specifyMachine(notes), { copies: ["clear"] });
    expect(report.terminals.map(item => item.state)).toStrictEqual([{ n: 0 }]);
  });

  it("refuses a write that names a field the state does not have", () => {
    const report = v.checkInterleavings(v.specifyMachine(shop({ writes: ["nope"] })), { copies: both });
    expect(report).toMatchObject({ status: "broken", counterexample: { reason: expect.stringContaining("nope") } });
  });

  it("refuses an effect whose writes is not a list of names or whose ifUnchanged is not a boolean", () => {
    const wrong = (options: object) => v.checkInterleavings(v.specifyMachine(shop(options as never)), { copies: both });
    expect(wrong({ writes: "stock" })).toMatchObject({ status: "broken", counterexample: { reason: expect.stringContaining("writes") } });
    expect(wrong({ ifUnchanged: "yes" })).toMatchObject({ status: "broken", counterexample: { reason: expect.stringContaining("ifUnchanged") } });
  });

  it("refuses an empty list of copies or starts, and a copy the command schema refuses, where they are declared or run", () => {
    expect(() => v.specifyMachine(shop(), { interleavings: { copies: [] } })).toThrow("no copy to run");
    expect(() => v.specifyMachine(shop(), { interleavings: { copies: [{ type: "sell" } as never] } })).toThrow("Copy 0");
    expect(() => v.specifyMachine(shop(), { interleavings: { copies: both, starts: [] } })).toThrow("no state to start from");
    expect(() => v.checkInterleavings(v.specifyMachine(shop()), { copies: both, starts: [] })).toThrow("no state to start from");
  });

  it("starts from the states it is given", async () => {
    const empty: Shop = { stock: 0, a: false, b: false };
    const specification = v.specifyMachine(shop(), { invariants: [once] });
    expect(v.checkInterleavings(specification, { copies: both, starts: [empty] }).status).toBe("held");
    expect((await v.checkInterleavingsTla(specification, { copies: both, starts: [empty] })).status).toBe("held");
    expect((await v.checkInterleavingsTla(specification, { copies: both })).status).toBe("broken");
  });

  it("holds the state a write leaves to the state schema in TLA+ too", async () => {
    const Drain = c.object({ stock: c.int().min(0).max(1) });
    const draining = c.machine("draining", {
      state: Drain, command: c.enum(["take"] as const), initial: [{ stock: 0 }],
      update: state => ({ effects: [c.effect<c.Infer<typeof Drain>>("take", { stock: state.stock.$minus(1) })] }),
    });
    const specification = v.specifyMachine(draining);
    expect(v.checkInterleavings(specification, { copies: ["take", "take"] }).status).toBe("broken");
    expect((await v.checkInterleavingsTla(specification, { copies: ["take", "take"] })).status).toBe("broken");
  });

  it("is undetermined in TLA+ for a write that names a field the state does not have", async () => {
    const report = await v.checkInterleavingsTla(v.specifyMachine(shop({ writes: ["nope"] })), { copies: both });
    expect(report.status).toBe("undetermined");
  });

  it("refuses a maxCopies that is not a positive integer in TLA+ as it does natively", async () => {
    await expect(v.checkInterleavingsTla(v.specifyMachine(shop()), { copies: both, maxCopies: Number.NaN })).rejects.toThrow("maxCopies");
  });

  it("wraps the conditional values of the TLA+ actions so they cannot swallow what follows", () => {
    const { source } = interleavingsToTla(v.specifyMachine(shop()), { copies: both });
    expect(source).toContain("version' = (IF");
    expect(source).toContain("/\\ (IF pc[p] + 1 = Len(plan[p]) THEN");
    expect(source).toContain("ELSE (UNCHANGED <<status, queue, emits>>))");
  });

  it("reports a model evaluation error as a broken result instead of throwing", () => {
    const Div = c.object({ n: c.int().min(0).max(1) });
    const dividing = c.machine("dividing", {
      state: Div, command: c.enum(["go"] as const), initial: [{ n: 0 }],
      update: state => ({ effects: [c.effect<c.Infer<typeof Div>>("divide", { n: c.quotient(1, state.n) as never })] }),
    });
    expect(v.checkInterleavings(v.specifyMachine(dividing), { copies: ["go"] })).toMatchObject({ status: "broken" });
  });

  it("refuses a write name the state does not have even when the state has no fields", () => {
    const Empty = c.object({});
    const empty = c.machine("empty", {
      state: Empty, command: c.enum(["go"] as const), initial: [{}],
      update: () => ({ effects: [c.effect<c.Infer<typeof Empty>>("noop", {}, { writes: ["x"] })] }),
    });
    expect(v.checkInterleavings(v.specifyMachine(empty), { copies: ["go"] })).toMatchObject({
      status: "broken", counterexample: { reason: expect.stringContaining("x") },
    });
  });

  it("refuses a start that is not a state where the interleavings are declared", () => {
    expect(() => v.specifyMachine(shop(), { interleavings: { copies: both, starts: [{ stock: 9, a: false, b: false }] } })).toThrow("Start 0");
  });

  it("takes the copy limit from the declaration", () => {
    const three = [...both, both[0]!];
    const specification = v.specifyMachine(shop({ ifUnchanged: true }), { interleavings: { copies: three, maxCopies: 3 } });
    expect(v.checkInterleavings(specification, specification.interleavings!).status).toBe("held");
  });
});

describe("the TLA+ translation of interleavings", () => {
  it("holds each effect state to the state schema even when the write does not name the field", async () => {
    const Pair = c.object({ stock: c.int().min(0).max(1), a: c.boolean() });
    const sloppy = c.machine("sloppy", {
      state: Pair, command: c.enum(["go"] as const), initial: [{ stock: 1, a: false }],
      update: () => ({ effects: [c.effect<c.Infer<typeof Pair>>("write", { stock: 5 as never, a: true }, { writes: ["a"] })] }),
    });
    const specification = v.specifyMachine(sloppy);
    expect(v.checkInterleavings(specification, { copies: ["go"] }).status).toBe("broken");
    expect(await v.checkInterleavingsTla(specification, { copies: ["go"] })).toMatchObject({
      status: "broken", reason: "An effect declares a state the state schema does not allow",
    });
  });

  it("applies a transition that pairs records to the pairs", async () => {
    const Item = c.object({ id: c.enum(["a"] as const), n: c.int().min(0).max(1) });
    const Board = c.object({ items: c.array(Item).max(1) });
    type Boarded = c.Infer<typeof Board>;
    const board = c.machine("board", {
      state: Board, command: c.enum(["lower"] as const), initial: [{ items: [{ id: "a", n: 1 }] }],
      update: () => ({ effects: [c.effect<Boarded>("lower", { items: [{ id: "a" as const, n: 0 }] })] }),
    });
    const specification = v.specifyMachine(board, {
      transitions: [c.transition<c.Infer<typeof Item>>("an item never decreases", { each: "items", by: "id" }, (before, after) => after.n.$gte(before.n))],
    });
    expect(v.checkInterleavings(specification, { copies: ["lower"] }).status).toBe("broken");
    expect((await v.checkInterleavingsTla(specification, { copies: ["lower"] })).status).toBe("broken");
  });

  it("enumerates the state schema within the domain limit it is given", async () => {
    const report = await v.checkInterleavingsTla(v.specifyMachine(shop()), { copies: both, domainLimit: 2 });
    expect(report.status).toBe("undetermined");
  });
});

describe("a state with a field that may be left out", () => {
  const Memo = c.object({ n: c.int().min(0).max(1), flag: c.boolean().optional() });
  type MemoState = c.Infer<typeof Memo>;
  const memo = (initial: MemoState[], effects: (state: any) => readonly unknown[]) => c.machine("memo", {
    state: Memo, command: c.enum(["go"] as const), initial,
    update: ((state: c.TermOf<MemoState>) => ({ effects: effects(state) })) as never,
  });
  // The module with one more invariant that says the state is not `state` once the copy has finished: TLC reports it broken exactly where some interleaving ends in that state.
  async function reachesInTla(specification: ReturnType<typeof v.specifyMachine>, state: string): Promise<boolean> {
    const module = interleavingsToTla(specification as never, { copies: ["go"] as never });
    const source = module.source.replace(/\n====$/, `\nOther == status[1] = "finished" => state # ${state}\n====`);
    const result = await checkTla({ source, config: `${module.config} INVARIANT Other` });
    expect(result.status === "success" || result.violation?.name === "Other").toBe(true);
    return result.status !== "success";
  }
  const reachedNatively = (specification: ReturnType<typeof v.specifyMachine>) =>
    v.checkInterleavings(specification as never, { copies: ["go"] as never }).terminals.map(item => item.state);

  it("writes the removal of a field the effect leaves out, as the native checker does", async () => {
    const specification = v.specifyMachine(memo([{ n: 0, flag: true }], state => [c.effect<MemoState>("drop", { n: state.n })]));
    expect(reachedNatively(specification)).toStrictEqual([{ n: 0 }]);
    expect(await reachesInTla(specification, "[n |-> 0]")).toBe(true);
    expect(await reachesInTla(specification, "[n |-> 0, flag |-> TRUE]")).toBe(false);
  });

  it("writes a field the state does not hold when the effect leaves it in", async () => {
    const specification = v.specifyMachine(memo([{ n: 0 }], state => [c.effect<MemoState>("add", { n: state.n, flag: true })]));
    expect(reachedNatively(specification)).toStrictEqual([{ n: 0, flag: true }]);
    expect(await reachesInTla(specification, "[n |-> 0, flag |-> TRUE]")).toBe(true);
    expect(await reachesInTla(specification, "[n |-> 0]")).toBe(false);
  });

  it("writes a field the effect names in writes even where the state does not hold it", async () => {
    const specification = v.specifyMachine(memo([{ n: 0 }], state => [c.effect<MemoState>("name", { n: state.n, flag: true }, { writes: ["flag"] })]));
    expect(reachedNatively(specification)).toStrictEqual([{ n: 0, flag: true }]);
    expect(await reachesInTla(specification, "[n |-> 0, flag |-> TRUE]")).toBe(true);
    expect(await reachesInTla(specification, "[n |-> 0]")).toBe(false);
  });

  it("keeps a field another copy wrote and this effect does not name", async () => {
    const Both = c.object({ n: c.int().min(0).max(1), flag: c.boolean().optional() });
    type BothState = c.Infer<typeof Both>;
    const racing = c.machine("racing", {
      state: Both, command: c.enum(["set", "bump"] as const), initial: [{ n: 0 }],
      update: ((state: c.TermOf<BothState>, command: c.TermOf<string>) => ({
        effects: c.choose<readonly c.Effect<BothState>[]>(command.$eq("set"),
          [c.effect<BothState>("set", { n: state.n, flag: true }, { writes: ["flag"] })],
          [c.effect<BothState>("bump", { n: state.n.$plus(1) }, { writes: ["n"] })]),
      })) as never,
    });
    const specification = v.specifyMachine(racing);
    const copies = ["set", "bump"] as const;
    const native = v.checkInterleavings(specification, { copies });
    expect(native.terminals.map(item => item.state)).toStrictEqual([{ n: 1, flag: true }]);
    const module = interleavingsToTla(specification, { copies });
    const source = module.source.replace(/\n====$/, "\nOther == (status[1] = \"finished\" /\\ status[2] = \"finished\") => state # [n |-> 1, flag |-> TRUE]\n====");
    expect((await checkTla({ source, config: `${module.config} INVARIANT Other` })).violation?.name).toBe("Other");
    const only = module.source.replace(/\n====$/, "\nOnly == (status[1] = \"finished\" /\\ status[2] = \"finished\") => state = [n |-> 1, flag |-> TRUE]\n====");
    expect((await checkTla({ source: only, config: `${module.config} INVARIANT Only` })).status).toBe("success");
  });

  const Stock = c.object({ stock: c.int().min(0).max(1), a: c.boolean(), b: c.boolean(), flag: c.boolean().optional() });
  type StockState = c.Infer<typeof Stock>;
  const sell = (options: { readonly ifUnchanged?: boolean }) => c.machine("sell", {
    state: Stock, command: Buy, initial: [{ stock: 1, a: false, b: false, flag: true }],
    update: ((state: c.TermOf<StockState>, command: c.TermOf<c.Infer<typeof Buy>>) => ({
      effects: c.choose<readonly c.Effect<StockState>[]>(state.stock.$gte(1), [
        c.effect<StockState>("take", {
          stock: state.stock.$minus(1),
          a: c.choose<boolean>((command as never as c.TermOf<{ customer: string }>).customer.$eq("a"), true, state.a),
          b: c.choose<boolean>((command as never as c.TermOf<{ customer: string }>).customer.$eq("b"), true, state.b),
        }, options),
      ], []),
    })) as never,
  });
  const onceMore = c.invariant<StockState>("the last unit is sold once", state => state.a.$eq(false).$or(state.b.$eq(false)));

  it("finds the lost update of an unguarded write to a state that has the field, and holds for a guarded one", async () => {
    const unguarded = v.specifyMachine(sell({}), { invariants: [onceMore] });
    expect(v.checkInterleavings(unguarded, { copies: both }).status).toBe("broken");
    expect((await v.checkInterleavingsTla(unguarded, { copies: both })).status).toBe("broken");
    const guarded = v.specifyMachine(sell({ ifUnchanged: true }), { invariants: [onceMore] });
    expect(v.checkInterleavings(guarded, { copies: both }).status).toBe("held");
    expect((await v.checkInterleavingsTla(guarded, { copies: both })).status).toBe("held");
  });

  it("holds in TLA+ as in TypeScript for a state that may hold no field at all", async () => {
    const Flag = c.object({ flag: c.boolean().optional() });
    type FlagState = c.Infer<typeof Flag>;
    const flagging = c.machine("flagging", {
      state: Flag, command: c.enum(["go"] as const), initial: [{ flag: true }, {}],
      update: (() => ({ effects: [c.effect<FlagState>("drop", {})] })) as never,
    });
    const specification = v.specifyMachine(flagging);
    expect(v.checkInterleavings(specification, { copies: ["go"] }).status).toBe("held");
    const report = await v.checkInterleavingsTla(specification, { copies: ["go"] });
    expect(report.status).toBe("held");
  });

  it("finds in TLA+ as in TypeScript that an effect leaves a state that may hold no field in a state an invariant refuses", async () => {
    const Flags = c.object({ a: c.int().min(0).max(1).optional(), b: c.boolean().optional() });
    type FlagsState = c.Infer<typeof Flags>;
    const flagging = c.machine("flagging", {
      state: Flags, command: c.enum(["go"] as const), initial: [{}],
      update: (() => ({ effects: [c.effect<FlagsState>("set", { b: true })] })) as never,
    });
    const specification = v.specifyMachine(flagging, { invariants: [c.invariant<FlagsState>("the state is never exactly { b: true }", state => (state as never as { $ne(v: unknown): never }).$ne({ b: true }))] });
    expect(v.checkInterleavings(specification, { copies: ["go"] }).status).toBe("broken");
    expect((await v.checkInterleavingsTla(specification, { copies: ["go"] })).status).toBe("broken");
  });

  const Opt = c.object({ n: c.int().min(0).max(1) });
  const withNote = () => c.machine("optional", {
    state: Opt, command: c.variants("type", { go: c.object({ note: c.boolean().optional() }) }), initial: [{ n: 0 }],
    update: state => ({ effects: [c.effect<c.Infer<typeof Opt>>("keep", { n: state.n })] }),
  });

  it("takes an optional field of the command, as checkMachineTla does, with and without the field", async () => {
    const specification = v.specifyMachine(withNote());
    const copies = [{ type: "go" as const }, { type: "go" as const, note: true }];
    expect(v.checkInterleavings(specification, { copies }).status).toBe("held");
    expect(await v.checkMachineTla(specification)).toMatchObject({ status: "held" });
    const report = await v.checkInterleavingsTla(specification, { copies });
    expect(report).toMatchObject({ status: "held", validation: { status: "validated" } });
  });

  it("still finds a broken invariant when the command has an optional field", async () => {
    const Count = c.object({ n: c.int().min(0).max(2) });
    const bump = c.machine("bump", {
      state: Count, command: c.variants("type", { go: c.object({ note: c.boolean().optional() }) }), initial: [{ n: 0 }],
      update: state => ({ effects: [c.effect<c.Infer<typeof Count>>("add", { n: state.n.$plus(1) })] }),
    });
    const limit = c.invariant<c.Infer<typeof Count>>("at most one", state => state.n.$lte(1));
    const specification = v.specifyMachine(bump, { invariants: [limit] });
    const copies = [{ type: "go" as const }, { type: "go" as const, note: true }];
    expect(v.checkInterleavings(specification, { copies }).status).toBe("broken");
    expect((await v.checkInterleavingsTla(specification, { copies })).status).toBe("broken");
  });

  it("reports a deliberately wrong translation of the interleaving Step as a mismatch and checks nothing else", async () => {
    const Flag = c.object({ on: c.boolean() });
    const flip = c.machine("flip", {
      state: Flag, command: c.enum(["go"] as const), initial: [{ on: false }],
      update: ((state: any) => ({ effects: [c.effect<c.Infer<typeof Flag>>("set", { on: c.choose<boolean>(state.on.$eq(false), true, false) })] })) as never,
    });
    const specification = v.specifyMachine(flip);
    const options = { copies: ["go" as const] };
    const sound = await v.checkInterleavingsTla(specification, options);
    expect(sound.reason).toBeUndefined();
    expect(sound).toMatchObject({ status: "held", validation: { status: "validated" } });
    expect(sound.module?.source).toMatch(/Step\(s, c\) == .*TRUE/);
    const report = await v.checkInterleavingsTla(specification, { ...options, validate: (declared, module) =>
      validateTranslation(declared, { ...module, source: module.source.replace(/Step\(s, c\) == .*/, line => line.replace(/TRUE/g, "FALSE")) }) });
    expect(report.status).toBe("mismatch");
    expect(report.reason).toMatch(/does not agree with the TypeScript evaluation: at state/);
    expect(report.mismatches?.[0]).toMatchObject({ what: "step" });
    expect(report.states).toBe(0);
  });

  it("compares the translation on the states reachable from the starts when the check runs from them", async () => {
    const specification = v.specifyMachine(withNote());
    const seen: unknown[] = [];
    const starts = [{ n: 1 }];
    const report = await v.checkInterleavingsTla(specification, { copies: [{ type: "go" }], starts, validate: async (declared, module) => {
      seen.push(declared.machine.initial);
      return validateTranslation(declared, module);
    } });
    expect(seen).toStrictEqual([starts]);
    expect(report.status).toBe("held");
  });

  it("answers undetermined, not held, when the translation could not be compared", async () => {
    const specification = v.specifyMachine(withNote());
    const report = await v.checkInterleavingsTla(specification, { copies: [{ type: "go" }],
      validate: async () => ({ kind: "unvalidated", reason: "the translation could not be validated: boom" }) });
    expect(report).toMatchObject({ status: "undetermined" });
    expect(report.reason).toContain("boom");
  });
});

describe("starts of the interleavings in TLA+", () => {
  it("parses a start as the native checker does, so a left-out field written as undefined is the field left out", async () => {
    const Memo = c.object({ n: c.int().min(0).max(1), flag: c.boolean().optional() });
    const memo = c.machine("memo", {
      state: Memo, command: c.enum(["go"] as const), initial: [{ n: 0 }],
      update: ((state: any) => ({ effects: [c.effect<c.Infer<typeof Memo>>("keep", { n: state.n })] })) as never,
    });
    const starts = [{ n: 1, flag: undefined }] as never[];
    const specification = v.specifyMachine(memo);
    expect(v.checkInterleavings(specification, { copies: ["go"], starts }).status).toBe("held");
    expect((await v.checkInterleavingsTla(specification, { copies: ["go"], starts })).status).toBe("held");
  });
});

describe("failures and crashes between shared writes", () => {
  const state = c.object({ flag: c.boolean() });
  const initial = { flag: false };
  const changed = { flag: true };
  const command = c.object({ guard: c.boolean() });
  const copies = [{ guard: true }, { guard: false }];
  type Flag = c.Infer<typeof state>;
  const machine = c.machine("recovery", {
    state, command, initial: [initial],
    update: (s, cmd) => ({
      effects: c.choose<readonly c.Effect<Flag>[]>(cmd.guard.$eq(true),
        [c.effect<Flag>("guard", changed, { ifUnchanged: true })],
        [c.effect<Flag>("reset", s, { writes: [], failure: initial })]),
    }),
  });

  it("counts equal-value recovery as a write, including when success writes no fields", async () => {
    const spec = v.specifyMachine(machine, { interleavings: { copies, faults: true } });
    expect(v.checkInterleavings(spec, { copies }).terminals).toStrictEqual([{ statuses: ["finished", "finished"], state: changed }]);
    const native = v.checkInterleavings(spec, spec.interleavings!);
    expect(native.status).toBe("held");
    expect(native.terminals).toStrictEqual(expect.arrayContaining([
      { statuses: ["refused", "finished"], state: initial },
      { statuses: ["crashed", "crashed"], state: initial },
      { statuses: ["crashed", "crashed"], state: changed },
      { statuses: ["finished", "crashed"], state: changed },
    ]));
    const checked = await v.checkInterleavingsTla(spec, spec.interleavings!);
    expect(checked.status, checked.reason).toBe("held");
    expect(checked.validation?.interleaving?.complete).toBe(true);
  });

  it("detects a missing fault action even if other outcomes coincide", async () => {
    const result = await v.checkInterleavingsTla(v.specifyMachine(machine), { copies, faults: true,
      validate: (spec, module) => validateTranslation(spec, { ...module, source: module.source.replace("WriteCrash(p)\nBudget", "Run(p)\nBudget") }),
    });
    expect(result).toMatchObject({ status: "mismatch", mismatches: [{ what: "scheduler" }] });
  });

  it("distinguishes actions with identical source and target configurations", async () => {
    const spec = v.specifyMachine(c.machine("noop", {
      state, command, initial: [initial], update: s => ({ effects: [c.effect<Flag>("noop", s)] }),
    }));
    const options = { copies: copies.slice(0, 1), faults: true };
    expect(await v.checkInterleavingsTla(spec, options)).toMatchObject({
      status: "held", validation: { interleaving: { configurations: 4, edges: 6, complete: true } },
    });
    for (const name of ["Run", "Fail", "Crash", "WriteCrash"]) {
      const result = await v.checkInterleavingsTla(spec, { ...options, validate: (declared, module) =>
        validateTranslation(declared, { ...module,
          source: module.source.replace(`\n${name}(p) == /\\ status[p] = "running"`, `\n${name}(p) == /\\ FALSE`),
        }) });
      expect(result, name).toMatchObject({ status: "mismatch", mismatches: [{ what: "interleaving", expected: "6", translated: "5" }] });
    }
  });

  it("checks the complete fault graph even with sampled or unenumerated commands", async () => {
    const spec = v.specifyMachine(c.machine("limited", {
      state, command: c.enum(["a", "b", "c", "d", "e"]), initial: [initial],
      update: s => ({ effects: [c.effect<Flag>("noop", s)] }),
    }));
    for (const domainLimit of [2, 5]) {
      const options = { copies: ["a" as const], faults: true, domainLimit, validationLimit: 4 };
      expect(await v.checkInterleavingsTla(spec, options)).toMatchObject({
        status: "held", validation: { status: "sampled", pairs: domainLimit === 2 ? 0 : 4,
          interleaving: { configurations: 4, edges: 6, complete: true } },
      });
      const result = await v.checkInterleavingsTla(spec, { ...options, validate: (declared, module) =>
        validateTranslation(declared, { ...module, source: module.source.replace("WriteCrash(p)\nBudget", "Run(p)\nBudget") }) });
      expect(result).toMatchObject({ status: "mismatch", mismatches: [{ what: "scheduler" }] });
    }
  });

  it("keeps pending siblings on failure and drops the local queue on death at each write", async () => {
    const commands = c.object({ op: c.enum(["start", "job", "sibling", "child"] as const) });
    const flags = c.object({ flag: c.boolean(), done: c.boolean() });
    type Flags = c.Infer<typeof flags>;
    type Cmd = c.Infer<typeof commands>;
    type Answer = { effects: readonly c.Effect<Flags>[]; commands: readonly Cmd[] } | { state: Flags; commands: readonly Cmd[] };
    const ready = { flag: false, done: false };
    const spec = v.specifyMachine(c.machine("siblings", {
      state: flags, command: commands, initial: [ready],
      update: (s, cmd) => c.choose<Answer>(cmd.op.$eq("start"),
        { state: s, commands: [{ op: "job" }, { op: "sibling" }] },
        c.choose<Answer>(cmd.op.$eq("job"), {
          effects: [c.effect<Flags>("prepare", { flag: true, done: false }), c.effect<Flags>("commit", ready)],
          commands: [{ op: "child" }],
        }, c.choose<Answer>(cmd.op.$eq("sibling"),
          { state: { flag: s.flag, done: true }, commands: [] }, { state: ready, commands: [] }))),
    }));
    const options = { copies: [{ op: "start" as const }], faults: true };
    const report = v.checkInterleavings(spec, options);
    expect(report.status).toBe("held");
    expect(report.terminals).toHaveLength(5);
    expect(report.terminals).toStrictEqual(expect.arrayContaining([
      { statuses: ["crashed"], state: ready },
      { statuses: ["crashed"], state: { flag: true, done: false } },
      { statuses: ["finished"], state: ready },
      { statuses: ["finished"], state: { flag: false, done: true } },
      { statuses: ["finished"], state: { flag: true, done: true } },
    ]));
    const checked = await v.checkInterleavingsTla(spec, options);
    expect(checked.status, checked.reason).toBe("held");
    expect(checked.validation?.interleaving?.complete).toBe(true);
  });

  it("checks failure-only states and reports the effect that violated the invariant", async () => {
    const spec = v.specifyMachine(c.machine("unsafe", {
      state, command, initial: [initial],
      update: s => ({ effects: [c.effect<Flag>("commit", s, { failure: changed })] }),
    }), { invariants: [c.invariant<Flag>("never set", s => s.flag.$eq(false))] });
    const options = { copies: copies.slice(0, 1), faults: true };
    expect(v.checkInterleavings(spec, options)).toMatchObject({ status: "broken", counterexample: {
      steps: [{ action: "read" }, { action: "failed", effect: "commit", after: changed }],
    } });
    const checked = await v.checkInterleavingsTla(spec, options);
    expect(checked.status, checked.reason).toBe("broken");
    expect(checked.validation?.interleaving?.complete).toBe(true);
  });
});
