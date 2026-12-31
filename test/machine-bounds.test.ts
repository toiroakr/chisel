import { describe, expect, it } from "vitest";
import * as c from "../src/runtime.js";
import { SpecificationError } from "../src/behavior.js";
import { checkMachine, coveringSequences, diagramMachine, explainMachine, invariant, proveMachine, reach, replayMachine, simulateMachine, specifyMachine, always, eventually, checkMachineTla } from "../src/verification.js";

const Line = c.object({ id: c.string(), amount: c.int().min(1) });
const State = c.object({ status: c.enum(["draft", "active", "closed"]), lines: c.array(Line) });
const Command = c.variants("op", { plan: c.object({}), add: c.object({ line: Line }), undo: c.object({ line: Line }), close: c.object({}) });
type State = c.Infer<typeof State>;
type Command = c.Infer<typeof Command>;
const start: State = { status: "draft", lines: [] };

const document = (options: { readonly closes?: "always" } = {}) => c.machine("document", {
  state: State, command: Command, initial: [start],
  update: (state, command) => c.cond([
    [command.op.$eq("plan"), c.choose(state.status.$eq("draft"), { state: { ...state, status: "active" } }, { refused: c.concat("already ", state.status) })],
    [command.op.$eq("add"), c.choose(state.status.$eq("active"), { state: { ...state, lines: c.append(state.lines, command.line) } }, { refused: "not active" })],
    [command.op.$eq("undo"), c.choose(c.and(state.status.$eq("active"), state.lines.$any(line => line.$eq(command.line))), { state: { ...state, lines: [] } }, { refused: "no such line" })],
  ], c.choose(options.closes === "always" ? c.or(state.status.$eq("active"), state.status.$eq("draft")) : c.and(state.status.$eq("active"), state.lines.$length().$eq(0)), { state: { ...state, status: "closed" } }, { refused: "lines are left" })),
});
const Small = c.object({ id: c.enum(["a", "b"]), amount: c.int().min(1).max(2) });
const bounds = {
  state: c.object({ status: c.enum(["draft", "active", "closed"]), lines: c.array(Small).max(2) }),
  command: c.variants("op", { plan: c.object({}), add: c.object({ line: Small }), undo: c.object({ line: Small }), close: c.object({}) }),
};
const closedEmpty = invariant<State>("a closed document holds no line", state => c.implies(state.status.$eq("closed"), state.lines.$length().$eq(0)));

describe("a machine checked over small values and run on any", () => {
  it("is held within the bounds, where its own schemas leave the search undetermined", () => {
    expect(checkMachine(specifyMachine(document(), { invariants: [closedEmpty] }), { maxStates: 50 }).status).toBe("undetermined");
    const report = checkMachine(specifyMachine(document(), { invariants: [closedEmpty], bounds }));
    // draft, closed and an active document of 0, 1 or 2 lines, each one of four; the 16 full ones each take four more.
    expect(report).toStrictEqual({ status: "held", states: 2 + 1 + 4 + 16, transitions: 23 * 10, beyondBounds: 64 });
  });

  it("runs the same machine on values outside them", () => {
    const { machine } = specifyMachine(document(), { bounds });
    expect(c.decideMachine(machine, { status: "active", lines: [] }, { op: "add", line: { id: "0b8f7c1e", amount: 12000 } }))
      .toMatchObject({ accepted: true, state: { status: "active", lines: [{ id: "0b8f7c1e", amount: 12000 }] } });
  });

  it("finds a broken law, and one a step past the bounds breaks", () => {
    const broken = checkMachine(specifyMachine(document({ closes: "always" }), { invariants: [closedEmpty], bounds }));
    expect(broken.status === "broken" && broken.counterexample.commands.map(command => command.op)).toStrictEqual(["plan", "add", "close"]);
    const past = checkMachine(specifyMachine(document(), { invariants: [invariant<State>("at most two", state => state.lines.$length().$lte(2))], bounds }));
    expect(past.status === "broken" && past.counterexample.commands.map(command => command.op)).toStrictEqual(["plan", "add", "add", "add"]);
  });

  it("claims no goal unreachable", () => {
    const report = checkMachine(specifyMachine(document(), { bounds, reaches: [reach<State>("four lines", state => state.lines.$length().$gte(4)), reach<State>("two lines", state => state.lines.$length().$eq(2))] }));
    expect(report.reached?.map(goal => goal.status)).toStrictEqual(["undetermined", "reached"]);
  });

  it("leaves what eventually happens past the bounds undetermined", () => {
    const report = checkMachine(specifyMachine(document(), { bounds, liveness: [eventually<State>("starts as a draft", state => state.status.$eq("draft"))] }));
    expect(report).toMatchObject({ status: "undetermined", reason: "A step leaves the bounds, so what eventually happens after it was not read" });
    expect(checkMachine(specifyMachine(document(), { bounds, liveness: [always<State>("closed is empty", state => c.or(state.status.$ne("closed"), state.lines.$length().$eq(0)))] })).status).toBe("held");
  });

  it("counts steps past the bounds with a collected search and mutants, which stay inside them", () => {
    const specification = specifyMachine(document(), { invariants: [closedEmpty], bounds });
    expect(checkMachine(specification, { counterexamples: "each law" })).toMatchObject({ status: "held", beyondBounds: 64 });
    const mutants = checkMachine(specification, { mutate: true }).mutants!;
    expect(mutants.length).toBeGreaterThan(0);
    expect(mutants.filter(item => item.status === "undetermined")).toStrictEqual([]);
  });

  it("draws the starts of initialFrom from the bounds", () => {
    const anywhere = c.machine("anywhere", { state: State, command: Command, initialFrom: { schema: State, where: state => state.status.$eq("active") }, update: state => ({ state }) });
    expect(checkMachine(specifyMachine(anywhere), {}).states).toBe(0);
    expect(checkMachine(specifyMachine(anywhere, { bounds }))).toMatchObject({ status: "held", states: 1 + 4 + 16 });
    expect(simulateMachine(specifyMachine(anywhere, { bounds }), { runs: 5, traces: 5 }).traces?.every(trace => bounds.state.parse(trace.start).success)).toBe(true);
    const own = c.machine("own", { state: State, command: Command, initialFrom: { schema: State.refine(state => state.lines.$length().$lte(1)) }, update: state => ({ state }) });
    expect(() => specifyMachine(own, { bounds })).toThrow("draws its starts from a schema of its own");
  });

  it("does not let a proof start from the bounded starts only", async () => {
    // From any state but a draft the law fails, so a proof over the bounded starts would claim what the machine does not hold.
    const Count = c.object({ n: c.int() });
    const counter = c.machine("counter", { state: Count, command: c.enum(["stay"]), initialFrom: { schema: Count }, update: state => ({ state }) });
    const specification = specifyMachine(counter, { invariants: [invariant<{ n: number }>("at most two", state => state.n.$lte(2))], bounds: { state: c.object({ n: c.int().min(0).max(2) }) } });
    expect(checkMachine(specification)).toMatchObject({ status: "held", states: 3 });
    expect(specification.machine).toBe(counter);
    expect((await proveMachine(specification)).status).not.toBe("proved");
  });

  it("is read by the replay, the covering sequences and the simulation", async () => {
    const specification = specifyMachine(document(), { bounds });
    let held: State = start;
    const seen: Command[] = [];
    const report = await replayMachine(specification, {
      reset: state => { held = state; },
      run: command => { seen.push(command); const decided = c.decideMachine(specification.machine, held, command); if (!decided.accepted) throw new Error(decided.reason); held = decided.state; },
      read: () => held,
    }, { resetTo: "state" });
    expect(report).toMatchObject({ status: "passed", states: 23, beyondBounds: 64 });
    expect(seen.every(command => bounds.command.parse(command).success)).toBe(true);
    const covering = coveringSequences(specification);
    expect(covering).toMatchObject({ status: "complete", steps: 230 });
    expect(simulateMachine(specification, { runs: 5, traces: 5 }).traces?.flatMap(trace => trace.commands).every(command => bounds.command.parse(command).success)).toBe(true);
  });

  it("says in the explanation and the diagram that only the bounds were searched", () => {
    const specification = specifyMachine(document(), { invariants: [closedEmpty], bounds });
    expect(JSON.stringify(explainMachine(specification, checkMachine(specification)))).toContain("only the declared bounds were searched: 64 steps led out of them");
    expect(JSON.stringify(diagramMachine(specification, { view: state => state.status }))).toContain("only the declared bounds were explored");
  });

  it("refuses bounds that do not fit the machine or the check", async () => {
    const own = document();
    expect(() => specifyMachine(own, { bounds: {} })).toThrow("bounds give a state schema, a command schema or both");
    expect(() => specifyMachine(own, { bounds: { state: c.object({ status: c.enum(["active"]), lines: c.array(Small) }) as never } })).toThrow("initial state 1 is outside bounds.state: $.status");
    expect(() => specifyMachine(own, { bounds: { command: c.variants("op", { add: c.object({ line: c.object({ id: c.string(), amount: c.int().min(0).max(1) }) }) }) as never } })).toThrow("bounds.command holds a command the machine does not take: $.line.amount");
    const specification = specifyMachine(own, { bounds });
    expect(() => checkMachine(specification, { slice: true })).toThrow("slice is not used with the bounds");
    await expect(checkMachineTla(specification)).rejects.toThrow("declares bounds, which the TLA+ translation does not read");
    // @ts-expect-error a bound of another shape
    expect(() => specifyMachine(own, { bounds: { state: c.object({ status: c.int() }) } })).toThrow(SpecificationError);
  });
});

describe("decideMachine", () => {
  const machine = document();
  it("answers the state to write or the reason, read in the state it refuses", () => {
    expect(c.decideMachine(machine, start, { op: "plan" })).toMatchObject({ accepted: true, state: { status: "active", lines: [] } });
    expect(c.decideMachine(machine, { status: "closed", lines: [] }, { op: "plan" })).toStrictEqual({ accepted: false, reason: "already closed" });
    expect(c.decideMachine(machine, { status: "active", lines: [{ id: "x", amount: 1 }] }, { op: "close" })).toStrictEqual({ accepted: false, reason: "lines are left" });
  });

  it("takes a command that changes nothing", () => {
    const idle = c.machine("idle", { state: State, command: Command, initial: [start], update: state => ({ state }) });
    expect(c.decideMachine(idle, start, { op: "close" })).toMatchObject({ accepted: true, state: start });
  });

  it("refuses a command that performs effects, whose failure it could not tell", () => {
    const ship = c.machine("ship", { state: c.enum(["new", "sent"]), command: c.enum(["send"]), initial: ["new"], update: (state, _command) => c.choose(state.$eq("new"), { effects: [c.effect("post", "sent")] }, { refused: "already sent" }) });
    expect(() => c.decideMachine(ship, "new", "send")).toThrow("run it with driveMachine");
    expect(c.decideMachine(ship, "sent", "send")).toStrictEqual({ accepted: false, reason: "already sent" });
  });

  it("refuses a reason that is no text", () => {
    const written = (refused: string) => () => c.machine("written", { state: State, command: Command, initial: [start], update: (_state, _command) => ({ refused }) });
    expect(written("")).toThrow("write the reason as a text");
    const empty = c.machine("empty", { state: c.object({ why: c.string() }), command: c.enum(["go"]), initial: [{ why: "" }], update: (state, _command) => ({ refused: state.why }) });
    expect(() => c.decideMachine(empty, { why: "" }, "go")).toThrow("refuses a command for a reason that is no text");
    expect(c.decideMachine(empty, { why: "late" }, "go")).toStrictEqual({ accepted: false, reason: "late" });
  });

  it("types conditions kept in a list with Rule", () => {
    const rules: [c.Rule, string][] = [];
    expect(rules).toStrictEqual([]);
  });
});

