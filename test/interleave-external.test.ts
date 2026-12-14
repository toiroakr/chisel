import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { validateTranslation } from "../src/tla-validate.js";
import { interleavingsToTla } from "../src/tla.js";
import { interference } from "./fixtures/interleave-external.spec.js";

const state = c.object({ on: c.boolean() });
const off = { on: false };
const on = { on: true };
const copy = { start: true };
const machine = c.machine("guard", {
  state, command: c.object({ start: c.boolean() }), initial: [off],
  update: () => ({ effects: [c.effect<c.Infer<typeof state>>("set", on, { ifUnchanged: true, failure: off })] }),
});
const spec = v.specifyMachine(machine);
const same = { before: off, after: off };
const flip = { before: off, after: on };
const restore = { before: on, after: off };
const options = { copies: [copy], external: [flip, restore], faults: true };

describe("repeatable external writes", () => {
  it("invalidates old reads even when the same value is written repeatedly", async () => {
    const input = { copies: [copy], external: [same] };
    const result = v.checkInterleavings(spec, input);
    expect(result.status).toBe("held");
    expect(result.terminals).toStrictEqual(expect.arrayContaining([
      { statuses: ["finished"], state: on }, { statuses: ["refused"], state: off },
    ]));
    expect(await v.checkInterleavingsTla(spec, input)).toMatchObject({
      status: "held", validation: { interleaving: { complete: true } },
    });
  });

  it("invalidates every in-flight copy and allows fresh reads after a reset", async () => {
    const input = { copies: [copy, copy], external: [same] };
    const report = v.checkInterleavings(spec, input);
    expect(report.terminals).toContainEqual({ statuses: ["refused", "refused"], state: off });
    expect(report.terminals).toContainEqual({ statuses: ["refused", "finished"], state: on });
    expect(report.terminals).toContainEqual({ statuses: ["finished", "refused"], state: on });
    expect(await v.checkInterleavingsTla(spec, input)).toMatchObject({
      status: "held", validation: { interleaving: { complete: true } },
    });
  });

  it("compares cyclic edges when the command domain exceeds the enumeration limit", async () => {
    const large = v.specifyMachine(c.machine("large", {
      state, command: c.enum(["a", "b", "c"]), initial: [off], update: s => ({ state: s }),
    }));
    expect(await v.checkInterleavingsTla(large, { copies: ["a"], external: [flip, restore], domainLimit: 2 }))
      .toMatchObject({ status: "held", validation: { pairs: 0, interleaving: { complete: true } } });
  });

  it("includes recovery, death and external events after a copy stops", async () => {
    const result = v.checkInterleavings(spec, { ...options, maxCommands: 1 });
    expect(result.status).toBe("held");
    for (const status of ["finished", "refused", "crashed"]) {
      for (const value of [off, on]) expect(result.terminals).toContainEqual({ statuses: [status], state: value });
    }
    const checked = await v.checkInterleavingsTla(spec, { ...options, maxCommands: 1 });
    expect(checked.status, checked.reason).toBe("held");
    expect(checked.validation?.interleaving?.complete).toBe(true);
    expect(v.checkInterleavings(spec, { ...options, maxStates: 2 }).status).toBe("undetermined");
    expect((await v.checkInterleavingsTla(spec, { ...options, validationLimit: 2 })).status).toBe("undetermined");
  });

  it("finds an invariant violation that needs an external write followed by a command", async () => {
    const input = interference.interleavings!;
    expect(v.checkInterleavings(interference, { copies: input.copies }).status).toBe("held");
    const report = v.checkInterleavings(interference, input);
    expect(report.status).toBe("broken");
    expect(report.counterexample?.steps[0]).toStrictEqual({ action: "external", index: 1, ...input.external![1] });
    expect(await v.checkInterleavingsTla(interference, input)).toMatchObject({
      status: "broken", validation: { interleaving: { complete: true } },
    });
  });

  it("checks transitions on writes after every copy has finished", async () => {
    const locked = v.specifyMachine(c.machine("direct", {
      state, command: machine.command, initial: [off], update: () => ({ state: on }),
    }), { transitions: [v.transition<c.Infer<typeof state>>("no reset", (a, b) => a.on.$eq(false).$or(b.on.$eq(true)))] });
    const input = { copies: [copy], external: [restore] };
    expect(v.checkInterleavings(locked, input)).toMatchObject({
      status: "broken", counterexample: { steps: [{ action: "run" }, { action: "external", index: 0 }] },
    });
    expect(await v.checkInterleavingsTla(locked, input)).toMatchObject({ status: "broken" });
  });

  it("detects a lost duplicate edge and an incorrect reset of previously fresh guards", async () => {
    const input = { ...options, external: [same, same] };
    for (const [from, to, what] of [
      ["1..2: External(i)", "1..1: External(i)", "scheduler"],
      ["state = Changes[i][1]", "state = Changes[i][1] /\\ i = 1", "interleaving"],
      ["readVersion' = All(0)", "readVersion' = readVersion", "interleaving"],
    ] as const) {
      const checked = await v.checkInterleavingsTla(spec, { ...input, validate: (declared, module) =>
        validateTranslation(declared, { ...module, source: module.source.replace(from, to) }) });
      expect(checked, from).toMatchObject({ status: "mismatch", mismatches: [{ what }] });
    }
  });

  it("keeps default TLA+ text and the native exploration unchanged for an empty environment", () => {
    const base = { copies: [copy] };
    expect(interleavingsToTla(spec, { ...base, external: [] })).toStrictEqual(interleavingsToTla(spec, base));
    expect(v.checkInterleavings(spec, { ...base, external: [] })).toStrictEqual(v.checkInterleavings(spec, base));
  });

  it("rejects malformed edges even if they could never fire", async () => {
    for (const external of [[{ before: on }], [{ before: on, after: { on: 1 } }], [null], new Array(1), false]) {
      const input = { copies: [copy], external: external as never };
      expect(() => v.specifyMachine(machine, { interleavings: input })).toThrow(/External|external/);
      expect(() => v.checkInterleavings(spec, input)).toThrow(/External|external/);
      expect(await v.checkInterleavingsTla(spec, input)).toMatchObject({ status: "undetermined" });
    }
  });
});
