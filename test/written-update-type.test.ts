import { describe, expect, it } from "vitest";
import * as full from "../src/index.js";
import * as c from "../src/runtime.js";
import { checkMachine, specifyMachine } from "../src/verification.js";

const State = c.object({ n: c.int().min(0).max(2), sent: c.boolean(), big: c.boolean() });
type S = c.Infer<typeof State>;
const Command = c.variants("type", { go: c.object({}) });
type C = c.Infer<typeof Command>;

describe("WrittenUpdate, what a machine's update answers", () => {
  it("names the return type of a helper that writes one branch of an update", () => {
    const plain = (state: c.TermOf<S>): c.WrittenUpdate<S, C> => ({ state: { ...state, n: state.n.$plus(1), big: state.n.$gte(1) } });
    const withEffect = (state: c.TermOf<S>): c.WrittenUpdate<S, C> => ({ effects: [c.effect<S>("send", { ...state, sent: true })] });
    const machine = c.machine("helper-typed", {
      state: State, command: Command, initial: [{ n: 0, sent: false, big: false }],
      update: state => c.choose(state.n.$lt(2), plain(state), withEffect(state)),
    });
    expect(c.runMachine(machine, { n: 1, sent: false, big: false }, { type: "go" }).state).toStrictEqual({ n: 2, sent: false, big: true });
    expect(c.runMachine(machine, { n: 2, sent: false, big: true }, { type: "go" }).state).toStrictEqual({ n: 2, sent: true, big: true });
    expect(checkMachine(specifyMachine(machine, {})).status).toBe("held");
  });

  it("is the type the update of machine() returns, in the runtime entry and the full one", () => {
    type Returned = ReturnType<Parameters<typeof c.machine<S, C>>[1]["update"]>;
    const same = <A, B>(_: [A] extends [B] ? ([B] extends [A] ? true : false) : false) => undefined;
    same<Returned, c.WrittenUpdate<S, C>>(true);
    same<full.WrittenUpdate<S, C>, c.WrittenUpdate<S, C>>(true);
    // @ts-expect-error a field the state does not declare
    const stray = (state: c.TermOf<S>): c.WrittenUpdate<S, C> => ({ state: { ...state, other: 1 } });
    // @ts-expect-error a value the field does not take
    const wrong = (state: c.TermOf<S>): c.WrittenUpdate<S, C> => ({ state: { ...state, n: "one" } });
    expect([stray, wrong]).toHaveLength(2);
  });
});
