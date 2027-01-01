import { existsSync } from "node:fs";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { invariant, proveMachine, specifyMachine } from "../src/verification.js";
import { checks } from "../src/world.js";

// A condition on what is not there holds when it runs, so a law that says it fails is broken, and no proof may say otherwise.
const O = c.object({ x: c.int(), y: c.boolean() }), L = c.array(c.enum(["p", "q"]));
const State = c.object({ n: c.int().min(0), a: O.optional(), b: O.optional(), r: O, l: L.optional(), t: c.int().optional(), m: c.variants("k", { k1: c.object({}), k2: c.object({ z: c.int(), p: c.object({ x: c.int().optional() }) }) }) });
const there = { a: { x: 1, y: true }, b: { x: 2, y: true }, r: { x: 3, y: true }, l: ["p" as const], t: 0, m: { k: "k2" as const, z: 0, p: {} } };
// What may be left out is left out only past a count no search comes to.
const machine = c.machine("late", { state: State, command: c.enum(["tick", "drop"]), initial: [{ n: 0, ...there }],
  update: ((state: any, command: any) => c.choose<any>(command.$eq("tick").$and(state.n.$lt(1000000)), { state: { ...state, n: state.n.$plus(1) } },
    c.choose<any>(command.$eq("drop").$and(state.n.$gte(1000000)), { state: { n: state.n, b: state.b, r: state.r, m: { k: "k1" } } }, { state }))) as never });

describe("what is not there", () => {
  it.skipIf(!existsSync(process.env.CHISEL_LEAN ?? "")).each<[string, (state: any) => unknown]>([
    ["an optional object beside another", state => state.a.$eq(state.b).$not()],
    ["an optional object beside one that is there", state => state.a.$eq(state.r).$not()],
    ["a list", state => state.l.$eq(["q"]).$not()],
    ["what all hold of a list", state => state.l.$all((item: any) => item.$eq("q")).$not()],
    ["a field of another case", state => state.m.z.$gt(0).$not()],
    ["a key of an object of another case", state => state.m.p.$hasKey("x").$not()],
  ])("is not proved to fail a condition: %s", async (name, law) => {
    const specification = specifyMachine(machine, { invariants: [invariant(name, law as never)] });
    const before = { n: 1000000, ...there }, after = c.runMachine(machine, before as never, "drop").state;
    expect([before, after].map(state => checks(specification.invariants[0]!.holds, state))).toStrictEqual([true, false]);
    expect((await proveMachine(specification, { backend: "lean" })).status).toBe("undetermined");
  }, 60_000);

  it.skipIf(!existsSync(process.env.CHISEL_LEAN ?? ""))("is proved of where a condition holds of it", async () => {
    const specification = specifyMachine(machine, { invariants: [invariant("held", ((state: any) => c.and(state.a.$eq(state.a), state.m.k.$eq("k2").$not().$or(state.$hasKey("a")), state.t.$eq(0))) as never)] });
    expect((await proveMachine(specification, { backend: "lean" })).status).toBe("proved");
  }, 60_000);
});
