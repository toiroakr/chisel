import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { checkMachine } from "../src/verification.js";
import { machine, specify } from "../src/plain.js";

// A search with `columns` runs every command in full, so its report is what the quicker reading of the functions is held to.
const same = (specification: Parameters<typeof checkMachine>[0], options = {}) => {
  const quick = checkMachine(specification, options);
  const { matrix: _matrix, ...full } = checkMachine({ ...specification, columns: ["at"] } as typeof specification, options) as ReturnType<typeof checkMachine> & { matrix?: unknown };
  expect(quick).toStrictEqual(full);
  return quick;
};
const At = c.enum(["start", "middle", "end"]);

describe("the search of a machine written with functions", () => {
  it("runs a command that leads nowhere new once, and no more", () => {
    let runs = 0;
    const commands = 50;
    const specification = specify(machine("counter", {
      state: c.object({ n: c.int().min(0).max(20) }), command: c.int().min(1).max(commands), initial: [{ n: 0 }],
      update: ({ n }, command) => { runs++; return command === 1 && n < 20 ? { state: { n: n + 1 } } : { refused: "full" }; },
    }), {});
    const report = checkMachine(specification);
    expect(report).toMatchObject({ status: "held", states: 21, transitions: 21 * commands });
    expect(runs).toBeLessThanOrEqual(report.transitions);
  });

  it("finds a state written with a field left undefined, or holding a rational, as the one its schema reads", () => {
    const report = same(specify(machine("optional", {
      state: c.object({ at: At, note: c.int().min(1).max(2).optional(), rate: c.rational() }), command: c.enum(["note", "clear", "double", "halve"]), initial: [{ at: "start", rate: new c.Rational(1n) }],
      update: (state, command) => {
        switch (command) {
          case "note": return { state: { ...state, note: state.note === 1 ? 2 : 1 } };
          case "clear": return { state: { ...state, note: undefined } };
          case "double": return state.rate.numerator < 4n ? { state: { ...state, rate: state.rate.times(new c.Rational(2n)) } } : { refused: "large enough" };
          case "halve": return state.rate.denominator < 4n ? { state: { ...state, rate: state.rate.dividedBy(new c.Rational(2n)) } } : { refused: "small enough" };
        }
      },
    }), { invariants: { "a note is small": ({ note }) => note === undefined || note < 3 } }));
    expect(report).toMatchObject({ status: "held", states: 15 });
  });

  it("holds the laws of a step that leads to a state found already", () => {
    const back = (laws: Parameters<typeof specify<{ at: "start" | "middle" | "end" }, { op: "on" } | { op: "back" }>>[1]) => specify(machine("walk", {
      state: c.object({ at: At }), command: c.variants("op", { on: c.object({}), back: c.object({}) }), initial: [{ at: "start" }],
      update: ({ at }, command) => command.op === "on" ? { state: { at: at === "start" ? "middle" : "end" } } : { state: { at: "start" } },
    }), laws);
    expect(same(back({ transitions: { "the end is final": (before, after) => before.at !== "end" || after.at === "end" } })))
      .toMatchObject({ status: "broken", counterexample: { commands: [{ op: "on" }, { op: "on" }, { op: "back" }] } });
    // A law that answers no boolean is a mistake in the specification, thrown whichever way the step is read.
    expect(() => checkMachine(back({ transitions: { "answers a boolean": before => (before.at !== "end" || undefined) as boolean } })))
      .toThrow("answers undefined, not true or false");
    expect(same(back({ requires: { back: ({ at }) => at === "end" } })))
      .toMatchObject({ status: "broken", counterexample: { commands: [{ op: "on" }, { op: "back" }] } });
  });

  it("hands a law the state as its schema reads it, whatever order the update wrote its fields in", () => {
    const report = same(specify(machine("ordered", {
      state: c.object({ at: At, n: c.int().min(0).max(2) }), command: c.enum(["reset"]), initial: [{ at: "start", n: 1 }, { at: "start", n: 2 }, { at: "start", n: 0 }],
      update: _state => ({ state: { n: 0, at: "start" } }),
    }), { transitions: { "named in order": (before, after) => before.n !== 2 || Object.keys(after)[0] === "n" } }));
    expect(report).toMatchObject({ status: "broken", counterexample: { start: { n: 2 } } });
  });

  it("holds the events of a step that changes nothing or leads to a state found already", () => {
    const Recorded = c.enum(["moved", "nothing"]);
    const recording = (events: (step: { events: readonly string[]; before: { at: string }; after: { at: string } }) => boolean, event = "nothing") => specify(machine("recorded", {
      state: c.object({ at: At }), command: c.enum(["on", "stay"]), event: Recorded, initial: [{ at: "start" }],
      update: ({ at }, command) => command === "on" ? { state: { at: at === "start" ? "middle" : "start" }, events: ["moved"] } : { state: { at }, events: [event as "nothing"] },
    }), { events: { recorded: events } });
    expect(same(recording(() => true))).toMatchObject({ status: "held", states: 2 });
    expect(same(recording(({ events, before, after }) => before.at !== after.at || events.length === 0))).toMatchObject({ status: "broken", counterexample: { commands: ["stay"] } });
    expect(same(recording(() => true, "other"))).toMatchObject({ status: "broken", counterexample: { commands: ["stay"] } });
  });

  it("says what is wrong with a state that holds itself", () => {
    const report = same(specify(machine("cyclic", {
      state: c.object({ at: At }), command: c.enum(["on"]), initial: [{ at: "start" }],
      update: () => { const state: { at: "end"; extra?: unknown } = { at: "end" }; state.extra = state; return { state }; },
    }), {}));
    expect(report).toMatchObject({ status: "broken", counterexample: { reason: expect.stringContaining("Unexpected key") } });
  });

  it("words an error, a state its schema refuses and a reason that is no text as the run of the command does", () => {
    const wrong = (answer: () => unknown) => specify(machine("wrong", {
      state: c.object({ at: At }), command: c.enum(["on", "fail"]), initial: [{ at: "start" }],
      update: (state, command) => command === "on" ? { state: { at: "middle" } } : answer() as { state: typeof state },
    }), {});
    for (const [answer, reason] of [
      [() => { throw new Error("no such line"); }, "no such line"],
      [() => ({ state: { at: "nowhere" } }), "next state"],
      [() => ({ state: { at: "start", extra: undefined, other: 1 } }), "Unexpected key"],
      [() => ({ refused: " " }), "refuses a command for a reason that is no text"],
      [() => ({ refused: 3 }), "refuses a command for a reason that is no text"],
      [() => undefined, "must return a state"],
    ] as const) expect(same(wrong(answer))).toMatchObject({ status: "broken", counterexample: { commands: ["fail"], reason: expect.stringContaining(reason) } });
  });

  it("explores the effects and the emitted commands of a function in full", () => {
    const report = same(specify(machine("emits", {
      state: c.object({ at: At }), command: c.enum(["on", "finish"]), initial: [{ at: "start" }],
      update: ({ at }, command) => command === "finish" ? { state: { at: "end" } } : at === "start" ? { state: { at: "middle" }, commands: ["finish"] } : { state: { at } },
    }), { invariants: { "never in the middle": ({ at }) => at !== "middle" } }));
    expect(report).toMatchObject({ status: "broken", counterexample: { commands: ["on"] } });
  });
});
