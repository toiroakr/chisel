import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { build } from "esbuild";
import { describe, expect, it, vi } from "vitest";

async function dependencies(entry: string): Promise<Set<string>> {
  const result = await build({ entryPoints: [entry], bundle: true, platform: "node", format: "esm",
    write: false, metafile: true });
  return new Set(Object.keys(result.metafile.inputs));
}

describe("production import graph", () => {
  const excluded = ["src/machine-check.ts", "src/world.ts", "src/tla.ts", "src/domain.ts", "src/proof.ts", "src/specification.ts", "src/verification.ts",
    "src/checks.ts", "src/guard-scope.ts", "src/absence.ts", "src/off-grid.ts", "src/border.ts", "src/partition.ts", "src/guard-borders.ts", "src/ways.ts", "src/interval.ts", "src/feasibility.ts"];
  function expectRuntimeOnly(imports: ReadonlySet<string>): void {
    const normalized = [...imports].map(path => path.replaceAll("\\", "/").replace(/^\.\//, ""));
    for (const name of excluded) expect(normalized.some(path => path === name || path.endsWith(`/${name}`)), name).toBe(false);
    for (const name of ["@soasme/manyan", "zod", "@politty", "tsx"]) {
      expect(normalized.some(path => path.includes(`node_modules/${name}/`)), name).toBe(false);
    }
  }
  it("evaluates linear terms without registering decimal.js", async () => {
    vi.resetModules();
    const c = await import("../src/runtime.js");
    const State = c.object({ n: c.number() });
    const machine = c.machine("addition", {
      state: State, command: c.enum(["add"]), initial: [{ n: 0 }],
      update: state => ({ state: { n: state.n.$plus(0.2) } }),
    });
    expect(c.runMachine(machine, { n: 1 }, "add").state).toEqual({ n: 1.2 });
    expect(c.runMachine(machine, { n: 0.1 }, "add").state).toEqual({ n: 0.3 });
  });

  it("points the package root at the production entry", () => {
    const manifest = JSON.parse(readFileSync(resolve(import.meta.dirname, "../package.json"), "utf8"));
    expect(manifest.exports["."].import).toBe("./dist/lean/index.js");
    expect(manifest.exports["."].types).toBe("./dist/lean/index.d.ts");
    expect(manifest.exports["./runtime"].import).toBe("./dist/runtime.js");
    expect(manifest.exports["./full"].import).toBe("./dist/index.js");
  });
  it("builds the package root from the function-based runtime alone", async () => {
    const imports = [...await dependencies(resolve(import.meta.dirname, "../src/lean/index.ts"))].map(path => path.replaceAll("\\", "/"));
    for (const name of [...excluded, "src/rule.ts", "src/model.ts", "src/schema.ts", "src/behavior.ts", "src/exact.ts", "src/equal.ts", "src/data.ts", "src/dependency.ts", "src/machine.ts", "src/protocol.ts", "src/conformance.ts"]) {
      expect(imports.some(path => path === name || path.endsWith(`/${name}`)), name).toBe(false);
    }
    for (const name of ["decimal.js", "zod", "@soasme/manyan", "tsx"]) expect(imports.some(path => path.includes(`node_modules/${name}/`)), name).toBe(false);
  });

  it.each(["a", "p"])("builds a decision from the function-based runtime (fixture %s, with and without a protocol) with no analysis, no protocol analysis and no recording harness", async fixture => {
    const imports = [...await dependencies(resolve(import.meta.dirname, `fixtures/lean/${fixture}.ts`))].map(path => path.replaceAll("\\", "/"));
    for (const name of [...excluded, "src/protocol.ts", "src/conformance.ts", "src/rule.ts", "src/model.ts", "src/behavior.ts", "src/machine.ts"]) {
      expect(imports.some(path => path === name || path.endsWith(`/${name}`)), name).toBe(false);
    }
    for (const name of ["decimal.js", "zod", "@soasme/manyan", "tsx"]) expect(imports.some(path => path.includes(`node_modules/${name}/`)), name).toBe(false);
  });

  it("excludes verification tools and TLA+ from the runtime entry", async () => {
    const entry = resolve(import.meta.dirname, "../src/runtime.ts");
    const imports = await dependencies(entry);
    expectRuntimeOnly(imports);
    expect([...imports].some(path => path.endsWith("src/machine.ts"))).toBe(true);
  });

  it("lets production code declare, implement and perform a behavior from the runtime entry", async () => {
    const runtime = await import("../src/runtime.js");
    for (const name of ["behavior", "implement", "model", "choose", "perform", "performSync", "dependency", "decode", "encode"]) {
      expect(typeof (runtime as Record<string, unknown>)[name], name).toBe("function");
    }
  });

  it("exports the number types and temporal arithmetic a model reads at run time", async () => {
    const runtime = await import("../src/runtime.js");
    for (const name of ["int64", "rational", "Rational", "plus", "minus", "between", "quotient"]) {
      expect(typeof (runtime as Record<string, unknown>)[name], name).toBe("function");
    }
  });

  it("leaves decimal.js out of the runtime entry", async () => {
    const imports = await dependencies(resolve(import.meta.dirname, "../src/runtime.ts"));
    expect([...imports].some(path => path.replaceAll("\\", "/").includes("node_modules/decimal.js/"))).toBe(false);
  });

  it("keeps the runtime entry within its size budget", async () => {
    const result = await build({ entryPoints: [resolve(import.meta.dirname, "../src/runtime.ts")], bundle: true, platform: "node", format: "esm",
      write: false, external: ["temporal-spec", "@soasme/manyan"] });
    expect(result.outputFiles[0]!.text.length).toBeLessThan(165_000);
  });

  it("says where decimal comes from when the runtime entry is used alone", async () => {
    vi.resetModules();
    const runtime = await import("../src/runtime.js");
    expect(() => runtime.decimal(2)).toThrow(/@toiroakr\/chisel\/full/);
    expect(() => runtime.decode(runtime.object({ a: runtime.int() }), { a: 1 })).not.toThrow();
  });

  it("lets the runtime entry hold decimals once the decimal entry is loaded", async () => {
    vi.resetModules();
    const runtime = await import("../src/runtime.js");
    expect(() => runtime.decimal(2)).toThrow();
    await import("../src/decimal.js");
    const { Decimal } = await import("decimal.js");
    expect(runtime.decimal(2).parse(new Decimal("1.25")).success).toBe(true);
  });

  it("publishes the decimal entry beside the others", () => {
    const manifest = JSON.parse(readFileSync(resolve(import.meta.dirname, "../package.json"), "utf8"));
    expect(manifest.exports["./decimal"].import).toBe("./dist/decimal.js");
  });

  it("reads decimals once the full entry is loaded", async () => {
    vi.resetModules();
    const full = await import("../src/index.js");
    expect(full.decimal(2).parse(new (await import("decimal.js")).Decimal("1.25")).success).toBe(true);
  });

  it("keeps the production example independent from its specification", async () => {
    const imports = await dependencies(resolve(import.meta.dirname, "../examples/order-machine.ts"));
    expectRuntimeOnly(imports);
    expect([...imports].some(path => path.endsWith("/order-machine.spec.ts"))).toBe(false);
    expect([...imports].some(path => path.endsWith("/src/verification.ts"))).toBe(false);
  });
});
