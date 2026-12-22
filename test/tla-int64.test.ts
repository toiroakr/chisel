import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { replayTla } from "../src/tla-itf.js";

describe("signed 64-bit model checking", () => {
  for (const min of [-9223372036854775808n, 9007199254740992n, 9223372036854775805n]) {
    it(`preserves each integer starting at ${min} in a counterexample`, async () => {
      const max = min + 2n;
      const State = c.object({ n: c.int64().min(min).max(max) });
      const machine = c.machine("wide counter", {
        state: State, command: c.boolean(), initial: [{ n: min }],
        update: s => ({ state: { n: c.choose(s.n.$lt(max), c.arithmetic("add", s.n, 1n), s.n) } }),
      });
      const held = v.specifyMachine(machine, { invariants: [c.invariant<c.Infer<typeof State>>("bounded", s => s.n.$lte(max))] });
      expect(await v.checkMachineTla(held)).toMatchObject({ status: "held", validation: { status: "validated" } });
      const broken = v.specifyMachine(machine, { invariants: [c.invariant<c.Infer<typeof State>>("strict", s => s.n.$lt(max))] });
      const report = await v.checkMachineTla(broken);
      expect(report).toMatchObject({ status: "broken", reason: "strict" });
      expect(report.trace?.map(step => step.state)).toEqual([min, min + 1n, max].map(n => `[n |-> ${n}]`));
      expect(await replayTla(broken, report.trace!)).toMatchObject({ status: "replayed" });
    });
  }

  it("refuses mixed number and bigint arithmetic instead of conflating both integer kinds", () => {
    const State = c.int64().min(1n).max(2n);
    const machine = c.machine("mixed", { state: State, command: c.boolean(), initial: [1n],
      update: s => ({ state: c.arithmetic("add", s, 1 as never) }) as never });
    expect(() => v.toTla(v.specifyMachine(machine))).toThrow(/one kind of integer/);
  });
});
