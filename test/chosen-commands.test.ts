import { describe, expect, it } from "vitest";
import * as c from "../src/runtime.js";
import { checkMachine, invariant, simulateMachine, specifyMachine } from "../src/verification.js";

const Line = c.object({ id: c.string(), amount: c.int().min(1) });
const State = c.object({ paid: c.boolean(), lines: c.array(Line) });
const Command = c.variants("op", { pay: c.object({}), add: c.object({ line: Line }), take: c.object({ line: Line }), unpay: c.object({}) });
type State = c.Infer<typeof State>;

// Lines are added to a paid document only, and it is unpaid only with none left; each mistake lets one through.
const document = (mistake?: "large" | "legacy" | "five") => specifyMachine(c.machine("document", {
  state: State, command: Command, initial: [{ paid: false, lines: [] }],
  update: (state, command) => c.matchValue(Command, command, {
    pay: () => ({ state: { ...state, paid: true } }),
    add: ({ line }) => c.choose(c.or(state.paid, mistake === "large" ? line.amount.$gte(1_000_000) : mistake === "legacy" ? line.id.$eq("LEGACY") : false),
      { state: { ...state, lines: c.append(state.lines, line) } }, { refused: "not paid" }),
    take: ({ line }) => c.choose(state.lines.$any(item => item.$eq(line)), { state: { ...state, lines: [] } }, { refused: "no such line" }),
    unpay: () => c.choose(c.or(state.lines.$length().$eq(0), mistake === "five" ? state.lines.$length().$eq(5) : false), { state: { ...state, paid: false } }, { refused: "lines are left" }),
  }),
}), { invariants: [invariant<State>("lines are of a paid document", state => c.implies(state.lines.$length().$gt(0), state.paid))] });

const Account = c.object({ total: c.int().min(0), paid: c.int().min(0), advance: c.int().min(0), done: c.boolean() });
type Account = c.Infer<typeof Account>;
const Move = c.variants("op", { bill: c.object({ amount: c.int().min(1) }), pay: c.object({ amount: c.int().min(1) }), advance: c.object({ amount: c.int().min(1) }) });
const account = (mistake?: "limit" | "exact" | "rate") => specifyMachine(c.machine("account", {
  state: Account, command: Move, initial: [{ total: 0, paid: 0, advance: 0, done: false }],
  update: (state, command) => c.matchValue(Move, command, {
    bill: ({ amount }) => c.choose(c.and(state.done.$eq(false), state.total.$plus(amount).$lte(mistake === "limit" ? 1_000_001 : 1_000_000)), { state: { ...state, total: state.total.$plus(amount) } }, { refused: "over the limit" }),
    pay: ({ amount }) => c.choose(amount.$lte(state.total.$minus(state.paid)),
      { state: { ...state, paid: state.paid.$plus(amount), done: c.and(amount.$eq(state.total.$minus(state.paid)), mistake === "exact" ? state.total.$lt(50_000) : true) } }, { refused: "over what is left" }),
    advance: ({ amount }) => c.bind(c.int(), c.arithmetic("multiply", amount, 10), left => c.bind(c.int(), c.arithmetic("multiply", state.total, 3), right =>
      c.choose(c.and(state.advance.$eq(0), state.total.$gte(1000), left.$lte(right.$plus(mistake === "rate" ? 10 : 0))), { state: { ...state, advance: amount } }, { refused: "over 30%" }))),
  }),
}), { invariants: [
  invariant<Account>("within the limit", state => state.total.$lte(1_000_000)),
  invariant<Account>("done when paid", state => c.or(state.total.$eq(0), c.iff(state.paid.$eq(state.total), state.done))),
  invariant<Account>("30% at most", state => c.bind(c.int(), c.arithmetic("multiply", state.advance, 10), left => c.bind(c.int(), c.arithmetic("multiply", state.total, 3), right => c.choose(left.$lte(right), true, false)))),
] });

const options = { runs: 600, steps: 25, seed: 3 };

describe("commands chosen where they cannot be listed", () => {
  it.each(["large", "legacy", "five"] as const)("finds a rule that changes at a value far from the smallest ones: %s", mistake => {
    expect(simulateMachine(document(mistake), options).status).toBe("broken");
  });
  it.each(["limit", "exact", "rate"] as const)("finds a border worked out from the state: %s", mistake => {
    expect(simulateMachine(account(mistake), options).status).toBe("broken");
  });

  it("finds nothing in the right rules, claims nothing, and says what it tried", () => {
    const report = simulateMachine(document(), { ...options, runs: 100 });
    expect(report).toMatchObject({ status: "undetermined", reason: "sampled 100 runs, no violation" });
    expect(Object.keys(report.tried!.commands)).toStrictEqual(["pay", "add", "take", "unpay"]);
    expect(Object.values(report.tried!.commands).every(count => count.accepted > 0)).toBe(true);
    expect(report.tried!.values["add.line.amount"]!.distinct).toBeGreaterThan(20);
    expect(report.tried!.longest["state.lines"]).toBeGreaterThan(2);
    expect(simulateMachine(account(), { ...options, runs: 100 }).status).toBe("undetermined");
  });

  it("names a command no run had the machine take", () => {
    const never = c.machine("never", { state: State, command: Command, initial: [{ paid: false, lines: [] }],
      update: (state, command) => c.choose(command.op.$eq("pay"), { state: { ...state, paid: c.not(state.paid) } }, { refused: "not now" }) });
    expect(simulateMachine(specifyMachine(never), { runs: 5 }).reason).toBe("sampled 5 runs, no violation; no run had the machine take add, take, unpay");
  });

  it("draws the same runs for the same seed, and leaves out what it tried where the commands are listed", () => {
    expect(simulateMachine(document("five"), options)).toStrictEqual(simulateMachine(document("five"), options));
    const small = c.machine("small", { state: c.int().min(0).max(3), command: c.enum(["up"]), initial: [0], update: state => ({ state }) });
    expect(simulateMachine(specifyMachine(small)).tried).toBeUndefined();
  });

  it("keeps only accepted commands in a run with draw: accepted", () => {
    const report = simulateMachine(document(), { runs: 5, traces: 5, draw: "accepted", steps: 10 });
    expect(report.traces!.flatMap(trace => trace.steps).every(step => step.refused === undefined)).toBe(true);
  });

  it("draws decimals and 64-bit integers at the border too", () => {
    const money = (type: any, limit: any) => specifyMachine(c.machine("money", { state: c.object({ total: type }), command: c.object({ amount: type }), initial: [{ total: type.placeholder() }],
      update: (_state, command) => c.choose((command as any).amount.$gt(limit), { refused: "too much" }, { state: { total: (command as any).amount } }) }) as any,
      { invariants: [invariant<any>("below the limit", state => state.total.$lt(limit))] });
    expect(simulateMachine(money(c.int64(), 7_000_000_000n), options).status).toBe("broken");
    expect(simulateMachine(money(c.decimal(2), 1234.56), options).status).toBe("broken");
  });

  it("gives checkMachine the constants of the update", () => {
    expect(checkMachine(document("large"), { maxStates: 20 }).status).toBe("broken");
    expect(checkMachine(document("legacy"), { maxStates: 20 }).status).toBe("broken");
  });
});
