// Measures the engines chisel has for proving things, on the same models, and prints the results as JSON.
// Run: CHISEL_LEAN=$(which lean) npx tsx bench/engines.ts > bench/engines.json
// Not part of the published package ("files" is dist and schema) and not run by CI: wall-clock numbers belong to the machine they were taken on.
import { mkdtempSync, readFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath } from "node:url";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { proveEquivalent, proveProperty, selfTerm } from "../src/verification.js";
import { domainOf } from "../src/domain.js";
import { deepEqual } from "../src/equal.js";
import { interpret } from "../src/model.js";

const lean = process.env.CHISEL_LEAN ?? "lean";
const REPEATS = 7;

const model = (id: string, build: (input: any) => any) => (c.model(id, build as never) as unknown as { expression: unknown }).expression;

// Wall-clock median and minimum, and CPU time (user + system) of this process and, where `childCpu` is given, of the child it ran.
async function time<T>(run: () => Promise<T> | T, repeats = REPEATS, childCpu?: () => number): Promise<{ readonly ms: number; readonly minMs: number; readonly cpuMs: number; readonly value: T }> {
  const walls: number[] = [];
  const cpus: number[] = [];
  let value!: T;
  for (let index = 0; index < repeats; index++) {
    const before = process.cpuUsage();
    const start = performance.now();
    value = await run();
    walls.push(performance.now() - start);
    const used = process.cpuUsage(before);
    cpus.push((used.user + used.system) / 1000 + (childCpu?.() ?? 0));
  }
  walls.sort((a, b) => a - b);
  cpus.sort((a, b) => a - b);
  return { ms: walls[Math.floor(walls.length / 2)]!, minMs: walls[0]!, cpuMs: cpus[Math.floor(cpus.length / 2)]!, value };
}

const cpuFile = join(mkdtempSync(join(tmpdir(), "chisel-bench-")), "cpu");
process.env.LEAN_CPU_FILE = cpuFile;
process.env.CHISEL_LEAN_REAL = lean;
const timedLean = join(dirname(fileURLToPath(import.meta.url)), "lean-timed.sh");
function leanChildCpu(): number {
  try {
    const text = readFileSync(`${cpuFile}.raw`, "utf8");
    const field = (name: string) => Number(new RegExp(`^${name} ([0-9.]+)`, "m").exec(text)?.[1] ?? 0);
    return (field("user") + field("sys")) * 1000;
  } catch { return 0; }
}

// What chisel can do natively about "do these two models answer alike": run both on every value of the domain.
// It is a proof only where the domain is exhaustive (`exhaustive`), otherwise a sample.
function enumerate(left: unknown, right: unknown, schema: never, limit: number): { readonly values: number; readonly exhaustive: boolean; readonly differs: boolean } {
  const domain = domainOf(schema, limit);
  let differs = false;
  for (const input of domain.values) {
    let a: unknown, b: unknown;
    try { a = interpret(left, input); b = interpret(right, input); } catch { continue; }
    if (!deepEqual(a, b)) { differs = true; break; }
  }
  return { values: domain.values.length, exhaustive: domain.exhaustive, differs };
}

const equivalence: unknown[] = [];

for (const n of [3, 15, 63, 255, 1000]) {
  const schema = c.object({ a: c.int().min(0).max(n), b: c.int().min(0).max(n) }) as never;
  const max1 = model(`max1-${n}`, input => c.choose(input.a.$gte(input.b), input.a, input.b));
  const max2 = model(`max2-${n}`, input => c.choose(input.b.$lte(input.a), input.a, input.b));
  const inputs = (n + 1) ** 2;
  const limit = inputs * 4;
  const native = await time(() => enumerate(max1, max2, schema, limit));
  const leanOnly = await time(() => proveEquivalent(max1, max2, schema, { lean: timedLean, candidates: 1 }), 5, leanChildCpu);
  equivalence.push({ workload: "max, two spellings", n, inputs,
    native: { ...native.value, ms: native.ms, cpuMs: native.cpuMs }, lean: { status: (leanOnly.value as { status: string }).status, ms: leanOnly.ms, minMs: leanOnly.minMs, cpuMs: leanOnly.cpuMs } });
}

for (const length of [2, 3, 4, 6, 8]) {
  const schema = c.object({ xs: c.array(c.int().min(0).max(3)).max(length) }) as never;
  const accFirst = model(`sum1-${length}`, input => c.fold(c.int(), c.int(), input.xs, 0, (acc: any, x: any) => c.arithmetic("add", acc, x)));
  const elementFirst = model(`sum2-${length}`, input => c.fold(c.int(), c.int(), input.xs, 0, (acc: any, x: any) => c.arithmetic("add", x, acc)));
  const inputs = Array.from({ length: length + 1 }, (_, size) => 4 ** size).reduce((total, size) => total + size, 0);
  const native = await time(() => enumerate(accFirst, elementFirst, schema, inputs * 4));
  const leanOnly = await time(() => proveEquivalent(accFirst, elementFirst, schema, { lean: timedLean, candidates: 1 }), 5, leanChildCpu);
  equivalence.push({ workload: "fold sum, two spellings", n: length, inputs,
    native: { ...native.value, ms: native.ms, cpuMs: native.cpuMs }, lean: { status: (leanOnly.value as { status: string }).status, ms: leanOnly.ms, minMs: leanOnly.minMs, cpuMs: leanOnly.cpuMs } });
}

// No upper bound: the domain is not finite, so enumerating it proves nothing, and Lean's statement is unchanged.
{
  const schema = c.object({ a: c.int().min(0), b: c.int().min(0), xs: c.array(c.int().min(0)) }) as never;
  const max1 = model("max1-open", input => c.choose(input.a.$gte(input.b), input.a, input.b));
  const max2 = model("max2-open", input => c.choose(input.b.$lte(input.a), input.a, input.b));
  const native = await time(() => enumerate(max1, max2, schema, 100000));
  const leanOnly = await time(() => proveEquivalent(max1, max2, schema, { lean: timedLean, candidates: 1 }), 5, leanChildCpu);
  equivalence.push({ workload: "max, two spellings, unbounded ints", n: null, inputs: null,
    native: { ...native.value, ms: native.ms, cpuMs: native.cpuMs }, lean: { status: (leanOnly.value as { status: string }).status, ms: leanOnly.ms, minMs: leanOnly.minMs, cpuMs: leanOnly.cpuMs } });
}

{
  const schema = c.object({ a: c.int().min(0).max(1000), b: c.int().min(0) }) as never;
  const max = model("max", input => c.choose(input.a.$gte(input.b), input.a, input.b));
  const notMax = model("not max", input => c.choose(input.a.$gt(input.b), input.a, input.a));
  const refuted = await time(() => proveEquivalent(max, notMax, schema, { lean }));
  equivalence.push({ workload: "differing models", n: null, inputs: null, lean: { status: (refuted.value as { status: string }).status, ms: refuted.ms }, note: "refuted by chisel's own run, Lean not asked" });
  const halved = model("halved", input => c.quotient(input.a, 2));
  const outside = await time(() => proveEquivalent(halved, halved, schema, { lean }));
  equivalence.push({ workload: "quotient (outside the translation)", n: null, inputs: null,
    lean: { status: (outside.value as { status: string; reason?: string }).status, ms: outside.ms, reason: (outside.value as { reason?: string }).reason } });
}

// Properties (proveProperty): an algebraic law over two integers, and an induction over a list of any length.
const properties: unknown[] = [];
for (const n of [15, 255]) {
  const schema = c.object({ a: c.int().min(0).max(n), b: c.int().min(0).max(n) }) as never;
  const left = model(`add-ab-${n}`, input => c.arithmetic("add", input.a, input.b));
  const right = model(`add-ba-${n}`, input => c.arithmetic("add", input.b, input.a));
  const inputs = (n + 1) ** 2;
  const native = await time(() => enumerate(left, right, schema, inputs * 4));
  const leanRun = await time(() => proveProperty({ kind: "relation", left, operator: "==", right } as never, schema, { lean: timedLean, candidates: 1 } as never), 5, leanChildCpu);
  properties.push({ workload: "commutativity of add", n, inputs, native: { ...native.value, ms: native.ms, cpuMs: native.cpuMs },
    lean: { status: (leanRun.value as { status: string }).status, ms: leanRun.ms, minMs: leanRun.minMs, cpuMs: leanRun.cpuMs } });
}
for (const length of [4, 8, null]) {
  const element = c.int().min(0).max(3);
  const schema = c.object({ xs: length === null ? c.array(c.int().min(0)) : c.array(element).max(length) }) as never;
  const total = model(`total-${length}`, input => c.fold(c.int(), c.int(), input.xs, 0, (sum: any, x: any) => c.arithmetic("add", sum, x)));
  const inputs = length === null ? null : Array.from({ length: length + 1 }, (_, size) => 4 ** size).reduce((all, size) => all + size, 0);
  let native: { readonly values: number; readonly exhaustive: boolean; readonly ok: boolean; readonly ms: number; readonly cpuMs: number };
  {
    const measured = await time(() => {
      const domain = domainOf(schema, inputs === null ? 100000 : inputs * 4);
      let ok = true;
      for (const input of domain.values) if ((interpret(total, input) as number) < 0) { ok = false; break; }
      return { values: domain.values.length, exhaustive: domain.exhaustive, ok };
    });
    native = { ...measured.value, ms: measured.ms, cpuMs: measured.cpuMs };
  }
  const leanRun = await time(() => proveProperty({ kind: "fold", fold: total, invariant: selfTerm<number>().$gte(0) } as never, schema, { lean: timedLean, candidates: 1 } as never), 5, leanChildCpu);
  properties.push({ workload: "fold sum stays >= 0", n: length, inputs, native, lean: { status: (leanRun.value as { status: string }).status, ms: leanRun.ms, minMs: leanRun.minMs, cpuMs: leanRun.cpuMs } });
}

// Machines: a counter 0..n, a command that steps it, an invariant that holds.
const machines: unknown[] = [];
for (const n of [2, 8, 32, 128, 512, 2048]) {
  const declaration = c.machine(`counter-${n}`, {
    state: c.int().min(0).max(n), command: c.boolean(), initial: [0],
    update: state => ({ state: c.choose(state.$lt(n), state.$plus(1), state) }),
  });
  const specification = v.specifyMachine(declaration, { invariants: [c.invariant<number>("bounded", state => state.$lte(n))] });
  const native = await time(() => v.checkMachine(specification));
  const tla = await time(() => v.checkMachineTla(specification), 3);
  const prove = await time(() => v.proveMachine(specification), 3);
  machines.push({ workload: "counter with a bound", n,
    native: { status: (native.value as { status: string }).status, states: (native.value as { states?: number }).states, ms: native.ms, cpuMs: native.cpuMs },
    tla: { status: (tla.value as { status: string }).status, states: (tla.value as { states: number }).states, ms: tla.ms, cpuMs: tla.cpuMs },
    prove: { status: (prove.value as { status: string }).status, ms: prove.ms, cpuMs: prove.cpuMs } });
}
{
  const declaration = c.machine("open-counter", { state: c.int(), command: c.int(), initial: [0], update: state => ({ state }) });
  const specification = v.specifyMachine(declaration, { invariants: [c.invariant<number>("nonnegative", state => state.$gte(0))] });
  const native = await time(() => v.checkMachine(specification));
  const tla = await time(() => v.checkMachineTla(specification), 3);
  const prove = await time(() => v.proveMachine(specification), 3);
  machines.push({ workload: "open state space (int, int)", n: null,
    native: { status: (native.value as { status: string }).status, ms: native.ms, cpuMs: native.cpuMs },
    tla: { status: (tla.value as { status: string }).status, ms: tla.ms, cpuMs: tla.cpuMs },
    prove: { status: (prove.value as { status: string }).status, ms: prove.ms, cpuMs: prove.cpuMs } });
}

// The native verifier on a model it reads (constructions and postconditions of one implementation).
const verifier: unknown[] = [];
for (const flags of [2, 4, 8]) {
  const names = Array.from({ length: flags }, (_, index) => `f${index}`);
  const behavior = c.behavior(`count-${flags}`, {
    input: c.variants("kind", { request: c.object(Object.fromEntries(names.map(name => [name, c.boolean()]))) }),
    result: c.int().min(0).max(flags), effects: c.variants("kind", {}),
  });
  const implementation = c.implement(behavior, { cases: { request: c.model("count", (input: any) => ({
    result: names.map(name => c.choose(input[name].$eq(true), 1, 0)).reduce((total: any, next: any) => c.arithmetic("add", total, next)), effects: [] })) as never } as never });
  const run = await time(() => c.verify(implementation as never));
  verifier.push({ workload: "verify: count the true flags", n: flags, inputs: 2 ** flags, status: (run.value as { status: string }).status, ms: run.ms, cpuMs: run.cpuMs });
}

const load = (await import("node:os")).loadavg();
console.log(JSON.stringify({ environment: { node: process.version, platform: `${process.platform} ${process.arch}`, cpus: (await import("node:os")).cpus().length, loadAverageAtEnd: load, lean: (await import("node:child_process")).spawnSync(lean, ["--version"]).stdout?.toString().trim() ?? null }, equivalence, properties, machines, verifier }, null, 2));
