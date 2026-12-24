// Run from a source checkout with node --import tsx bench/proof-backends.mjs MODE.
// The same script runs against the parent of #525. See docs/backend-measurements.md.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync, readdirSync, statSync } from "node:fs";
import { cpus, release } from "node:os";
import { join } from "node:path";
import { gzipSync } from "node:zlib";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { replayTla } from "../src/tla-itf.js";
import { orderSpecification } from "../examples/order-machine.spec.js";

const mode = process.argv[2];
const lock = JSON.parse(readFileSync("package-lock.json", "utf8")).packages;
const legacy = Boolean(lock[""].dependencies["tla-ts"]);
const result = { mode, node: process.version, platform: process.platform, arch: process.arch,
  os: release(), cpu: cpus()[0]?.model, samples: {} };

async function measure(name, run, verify) {
  verify(await run());
  const ms = [];
  for (let n = 0; n < 5; n++) {
    const start = performance.now();
    const report = await run();
    ms.push(performance.now() - start);
    verify(report);
  }
  result.samples[name] = { ms, medianMs: [...ms].sort((a, b) => a - b)[2] };
}

function proved(report, engine, ...names) {
  assert.equal(report.status, "proved", report.reason);
  assert.equal(report.engine, engine);
  assert.deepEqual(report.obligations, ["initial", "state contract", "emitted commands", ...names]
    .map(name => ({ name, status: "proved" })));
}

const max = 9223372036854775807n;
async function checks() {
  assert.equal(mode === "legacy", legacy, "Use legacy only on the pre-#525 checkout");
  delete process.env.CHISEL_Z3;
  if (!legacy) {
    const { manyanBinary } = await import("../src/native-manyan.js");
    if (mode === "native") {
      delete process.env.CHISEL_MANYAN;
      const binary = await manyanBinary();
      assert.ok(binary, "Native Manyan unavailable. Refusing to time WASM as native");
      process.env.CHISEL_MANYAN = binary;
      result.executableBytes = statSync(binary).size;
    } else {
      process.env.CHISEL_MANYAN = "wasm";
      assert.equal(await manyanBinary(), undefined);
    }
  }
  await measure("order", () => v.checkMachineTla(orderSpecification), report => {
    assert.equal(report.status, "held", report.reason);
    assert.deepEqual(report.validation, { status: "validated", pairs: 20, of: 20 });
    assert.equal(report.states, 21);
  });
  const machine = c.machine("counter", { state: c.int().min(0).max(2), command: c.enum(["advance"]), initial: [0],
    update: n => ({ state: c.choose(n.$lt(2), n.$plus(1), n) }) });
  const broken = v.specifyMachine(machine, { invariants: [c.invariant("strict", n => n.$lt(2))] });
  const safe = v.specifyMachine(machine, { invariants: [c.invariant("bounded", n => n.$lte(2))] });
  async function counterexample(spec, states, pairs) {
    const report = await v.checkMachineTla(spec);
    assert.equal(report.status, "broken", report.reason);
    assert.equal(report.reason, "strict");
    assert.deepEqual(report.validation, { status: "validated", pairs, of: pairs });
    assert.deepEqual(report.trace.map(step => step.state), states);
    return replayTla(spec, report.trace);
  }
  const replayed = report => assert.equal(report.status, "replayed", report.reason);
  await measure("counterAndReplay", () => counterexample(broken, ["0", "1", "2"], 3), replayed);
  await measure("finiteInduction", () => v.proveMachine(safe, { lean: "/nonexistent/lean" }),
    report => proved(report, legacy ? undefined : "manyan", "bounded"));
  const wideMachine = c.machine("wide", { state: c.int64().min(max - 2n).max(max), command: c.boolean(), initial: [max - 2n],
    update: n => ({ state: c.choose(n.$lt(max), c.arithmetic("add", n, 1n), n) }) });
  const wide = v.specifyMachine(wideMachine, { invariants: [c.invariant("strict", n => n.$lt(max))] });
  if (legacy) {
    const report = await v.checkMachineTla(wide);
    assert.equal(report.status, "undetermined");
    assert.match(report.reason, /TLC reads integers/);
    result.wideRefusal = report.reason;
  } else {
    await measure("int64AndReplay", () => counterexample(wide, [max - 2n, max - 1n, max].map(String), 6), replayed);
  }
}

async function smt() {
  const z3 = process.env.CHISEL_TEST_Z3;
  assert.ok(z3, "Set CHISEL_TEST_Z3 to the verified Z3 executable");
  result.solver = execFileSync(z3, ["-version"], { encoding: "utf8" }).trim();
  result.executableBytes = statSync(z3).size;
  const prove = spec => v.proveMachine(spec, { backend: "smt", z3, lean: "/nonexistent/lean" });
  const increment = guarded => v.specifyMachine(c.machine("increment", {
    state: c.int64(), command: c.boolean(), initial: [0n],
    update: n => ({ state: guarded ? c.choose(n.$lt(max), c.arithmetic("add", n, 1n), n) : c.arithmetic("add", n, 1n) }),
  }));
  const safe = increment(true), unsafe = increment(false);
  await measure("int64", () => prove(safe), report => proved(report, "smt"));
  await measure("overflow", () => prove(unsafe), report => {
    assert.equal(report.status, "undetermined");
    assert.match(report.reason, /state contract: Z3 returned sat\b/);
  });
  const items = c.array(c.int64().min(0n)).max(3);
  const arrays = v.specifyMachine(c.machine("arrays", {
    state: c.object({ xs: items }), command: c.object({ ys: items }), initial: [{ xs: [0n] }],
    update: (state, command) => ({ state: { xs: c.choose(command.ys.$length().$gt(0), command.ys, state.xs) } }),
  }), { invariants: [c.invariant("nonnegative", state => state.xs.$all(item => item.$gte(0n)))] });
  await measure("boundedArrays", () => prove(arrays), report => proved(report, "smt", "nonnegative"));
}

function bytes(dir) {
  let size = 0;
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const path = join(dir, entry.name);
    if (entry.isDirectory()) size += bytes(path);
    if (entry.isFile()) size += statSync(path).size;
  }
  return size;
}

async function sizes() {
  const { build } = await import("esbuild");
  const [pack] = JSON.parse(execFileSync("npm", ["pack", "--offline", "--ignore-scripts", "--dry-run", "--json"]));
  assert.ok(pack.files.some(file => file.path === "dist/cli.js"), "Compile first");
  assert.ok(!pack.files.some(file => /(^|\/)(manyan|z3)(\.exe)?$/i.test(file.path)));
  result.package = { compressed: pack.size, unpacked: pack.unpackedSize };
  const deps = legacy ? ["tla-ts", "@typescript/typescript6", "@typescript/old"] : ["@soasme/manyan"];
  if (!legacy) assert.ok(!Object.keys(lock).some(path => path.endsWith("/tla-ts")));
  result.installed = Object.fromEntries(deps.map(name => [name, bytes("node_modules/" + name)]));
  result.bundles = {};
  for (const entry of ["src/lean/index.ts", "src/runtime.ts", "test/fixtures/lean/a.ts"]) {
    const out = await build({ entryPoints: [entry], bundle: true, write: false, platform: "node", format: "esm",
      external: ["temporal-spec"], minify: true, metafile: true });
    for (const path of Object.keys(out.metafile.inputs))
      assert.doesNotMatch(path, /tla-ts|manyan|smt-machine|z3-download|verification\.ts/);
    const data = out.outputFiles[0].contents;
    result.bundles[entry] = { bytes: data.length, gzip: gzipSync(data).length, sha256: createHash("sha256").update(data).digest("hex") };
  }
}

if (mode === "size") await sizes();
else if (mode === "smt") await smt();
else if (["legacy", "native", "wasm"].includes(mode)) await checks();
else throw new Error("Expected legacy, native, wasm, smt or size");
console.log(JSON.stringify(result, null, 2));
