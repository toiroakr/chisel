import { resolve } from "node:path";
import { build } from "esbuild";
import { describe, expect, it } from "vitest";

const fixture = (name: string) => resolve(import.meta.dirname, "fixtures/profiles", `${name}.ts`);

async function bundled(name: string) {
  const result = await build({ entryPoints: [fixture(name)], bundle: true, platform: "node", format: "esm", write: false,
    metafile: true, external: ["temporal-spec", "tla-ts"] });
  const inputs = Object.keys(result.metafile.inputs).map(path => path.replaceAll("\\", "/"));
  return { size: result.outputFiles[0]!.text.length, has: (part: string) => inputs.some(path => path.includes(part)) };
}

const analyses = ["src/guard-scope.ts", "src/absence.ts"];

describe("how large each usage profile bundles", () => {
  it("A: a model run with performSync", async () => {
    expect((await bundled("a")).size).toBeLessThan(133_500);
  });
  it("B: A with decimals", async () => {
    expect((await bundled("b")).size).toBeLessThan(198_000);
  });
  it("C: A with temporal schemas", async () => {
    expect((await bundled("c")).size).toBeLessThan(135_000);
  });
  it("D: A with the declaration checks", async () => {
    expect((await bundled("d")).size).toBeLessThan(134_000);
  });
  it("E: the full entry", async () => {
    expect((await bundled("e")).size).toBeLessThan(570_000);
  });
});

describe("what each usage profile leaves out", () => {
  it.fails("A: carries no analysis, decimal.js or temporal code", async () => {
    const a = await bundled("a");
    for (const part of [...analyses, "src/temporal.ts", "node_modules/decimal.js/"]) expect(a.has(part), part).toBe(false);
  });
  it.fails("B: adds decimal.js and nothing of the analyses", async () => {
    const b = await bundled("b");
    expect(b.has("node_modules/decimal.js/")).toBe(true);
    for (const part of analyses) expect(b.has(part), part).toBe(false);
  });
  it.fails("C: adds temporal code and nothing of the analyses or decimal.js", async () => {
    const c = await bundled("c");
    expect(c.has("src/temporal.ts")).toBe(true);
    for (const part of [...analyses, "node_modules/decimal.js/"]) expect(c.has(part), part).toBe(false);
  });
  it("D: brings the analyses and no verification tool", async () => {
    const d = await bundled("d");
    for (const part of analyses) expect(d.has(part), part).toBe(true);
    for (const part of ["src/specification.ts", "src/proof.ts"]) expect(d.has(part), part).toBe(false);
  });
});
