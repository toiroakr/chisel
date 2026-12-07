import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const Item = c.int().min(0).max(2);
const State = c.array(Item).max(2);
type S = c.Infer<typeof State>;
type Term = { $length(): { $lte(other: unknown): never } };

const pushing = c.machine("pushing", { state: State, command: Item, initial: [[]],
  update: ((state: never, command: never) => ({ state: c.choose((state as { $length(): { $lt(n: number): never } }).$length().$lt(2), c.append(state, command as never), state) })) as never });
const lengthAtMost = (limit: number) => v.specifyMachine(pushing, { invariants: [c.invariant<S>(`length at most ${limit}`, state => (state as unknown as Term).$length().$lte(limit))] });

describe("append in a machine update", { timeout: 60_000 }, () => {
  it("adds an element to an array of the state, and finds the state where the array is too long", async () => {
    expect(v.checkMachine(lengthAtMost(1))).toMatchObject({ status: "broken" });
    const report = await v.checkMachineTla(lengthAtMost(1));
    expect(report, report.reason).toMatchObject({ status: "broken" });
    expect(report.module?.source).toContain("Append(");
    expect(v.checkMachine(lengthAtMost(2))).toMatchObject({ status: "held" });
    expect(await v.checkMachineTla(lengthAtMost(2))).toMatchObject({ status: "held" });
  });
  it("refuses something that is not an array", () => {
    const bad = c.machine("bad", { state: c.int().min(0).max(1), command: c.boolean(), initial: [0],
      update: ((state: never) => ({ state: c.append(state, 1 as never) })) as never });
    expect(v.checkMachine(v.specifyMachine(bad))).toMatchObject({ status: "broken" });
  });
});
