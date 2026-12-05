import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

// Two starts per `tag` value; `tag` is never written, `a` and `b` are counters.
const State = c.object({ tag: c.string(), a: c.int().min(0).max(5), b: c.int().min(0).max(3) });
export const grouped = v.specifyMachine(c.machine("grouped", {
  state: State, command: c.enum(["incA", "incB"] as const),
  initial: [{ tag: "x", a: 2, b: 0 }, { tag: "y", a: 2, b: 0 }, { tag: "x", a: 0, b: 0 }],
  update: (state, command) => ({ state: { tag: state.tag,
    a: c.choose<number>(command.$eq("incA").$and(state.a.$lt(5)), state.a.$plus(1), state.a),
    b: c.choose<number>(command.$eq("incB").$and(state.b.$lt(3)), state.b.$plus(1), state.b) } }),
}), { invariants: [c.invariant("under", (s: any) => s.a.$lt(4))] });
