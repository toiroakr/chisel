import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";

describe("a state value that looks like a rule", () => {
  const saved = { kind: "compare", operator: "==", left: 3, right: 4 } as const;
  const State = c.object({
    saved: c.object({ kind: c.literal("compare"), operator: c.literal("=="), left: c.int(), right: c.int() }),
    n: c.int().min(0).max(5),
  });

  it("is kept as data when an update writes it back", () => {
    const m = c.machine("keeper", {
      state: State,
      command: c.enum(["go"] as const),
      initial: [{ saved, n: 0 }],
      update: state => ({ state: { saved, n: state.n.$plus(1) } }),
    });
    expect(c.runMachine(m, { saved, n: 0 }, "go").state).toStrictEqual({ saved, n: 1 });
  });

  it("is kept as data when it is a connective of such values", () => {
    const Inner = c.object({ kind: c.literal("not"), rule: c.object({ kind: c.literal("all"), of: c.int(), element: c.int(), each: c.int() }) });
    const value = { kind: "not", rule: { kind: "all", of: 1, element: 2, each: 3 } } as const;
    const m = c.machine("nested", {
      state: c.object({ v: Inner, n: c.int().min(0).max(5) }),
      command: c.enum(["go"] as const),
      initial: [{ v: value, n: 0 }],
      update: state => ({ state: { v: value, n: state.n.$plus(1) } }),
    });
    expect(c.runMachine(m, { v: value, n: 0 }, "go").state).toStrictEqual({ v: value, n: 1 });
  });

  it("still reads a copy of a real rule as a condition", () => {
    const m = c.machine("copied", {
      state: c.object({ ok: c.boolean() }),
      command: c.enum(["go"] as const),
      initial: [{ ok: false }],
      update: (state, _command) => ({ state: { ok: { ...state.ok.$eq(false) } as never } }),
    });
    expect(c.runMachine(m, { ok: false }, "go").state).toStrictEqual({ ok: true });
  });

  it("reads a hand-written comparison of two constants as data, since nothing but a term tells it from a state value", () => {
    const m = c.machine("constants", {
      state: c.object({ ok: c.boolean() }),
      command: c.enum(["go"] as const),
      initial: [{ ok: false }],
      update: () => ({ state: { ok: { kind: "compare", operator: "==", left: 1, right: 1 } as never } }),
    });
    expect(() => c.runMachine(m, { ok: false }, "go")).toThrow("Expected a boolean");
  });
});
