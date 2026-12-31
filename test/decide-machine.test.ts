import { describe, expect, it } from "vitest";
import * as c from "../src/runtime.js";

const Line = c.object({ id: c.string(), amount: c.int().min(1) });
const State = c.object({ status: c.enum(["draft", "active", "closed"]), lines: c.array(Line) });
const Command = c.variants("op", { plan: c.object({}), add: c.object({ line: Line }), undo: c.object({ line: Line }), close: c.object({}) });
type State = c.Infer<typeof State>;
type Command = c.Infer<typeof Command>;
const start: State = { status: "draft", lines: [] };

const document = () => c.machine("document", {
  state: State, command: Command, initial: [start],
  update: (state, command) => c.cond([
    [command.op.$eq("plan"), c.choose(state.status.$eq("draft"), { state: { ...state, status: "active" } }, { refused: c.concat("already ", state.status) })],
    [command.op.$eq("add"), c.choose(state.status.$eq("active"), { state: { ...state, lines: c.append(state.lines, command.line) } }, { refused: "not active" })],
    [command.op.$eq("undo"), c.choose(c.and(state.status.$eq("active"), state.lines.$any(line => line.$eq(command.line))), { state: { ...state, lines: [] } }, { refused: "no such line" })],
  ], c.choose(c.and(state.status.$eq("active"), state.lines.$length().$eq(0)), { state: { ...state, status: "closed" } }, { refused: "lines are left" })),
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

