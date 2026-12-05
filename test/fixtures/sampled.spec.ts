import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

// 200 candidate starts; eight commands in the order a b c d a b c d, from an armed start, break the invariant.
const names = ["a", "b", "c", "d"] as const;
const state = c.object({ armed: c.boolean(), k: c.int().min(0).max(99), seq: c.int().min(0).max(8) });
const next = (s: any, command: any): any => {
  let seq: any = 0;
  for (let at = 7; at >= 0; at--) seq = c.choose<number>(s.seq.$eq(at).$and(command.$eq(names[at % 4]!)), at + 1, seq);
  return c.choose<number>(s.seq.$eq(8), 8, seq);
};
export const ordered = v.specifyMachine(
  c.machine("ordered", { state, command: c.enum(names), initialFrom: { schema: c.object({ armed: c.boolean(), k: c.int().min(0).max(99), seq: c.int().min(0).max(0) }) },
    update: (s, command) => ({ state: { armed: s.armed, k: s.k, seq: next(s, command) } }) }),
  { invariants: [c.invariant<c.Infer<typeof state>>("not all eight", s => s.armed.$eq(false).$or(s.seq.$lt(8)))] });
