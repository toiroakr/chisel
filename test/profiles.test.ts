import { resolve } from "node:path";
import { build } from "esbuild";
import { describe, expect, it } from "vitest";

const fixture = (name: string) => resolve(import.meta.dirname, "fixtures/profiles", `${name}.ts`);

async function bundled(name: string) {
  const result = await build({ entryPoints: [fixture(name)], bundle: true, platform: "node", format: "esm", write: false,
    metafile: true, external: ["temporal-spec", "@soasme/manyan"] });
  const inputs = Object.entries(Object.values(result.metafile.outputs)[0]!.inputs).filter(([, used]) => used.bytesInOutput > 0).map(([path]) => path.replaceAll("\\", "/"));
  const text = result.outputFiles[0]!.text;
  return { text, size: text.length, has: (part: string) => inputs.some(path => path.includes(part)) };
}

const analyses = ["src/guard-scope.ts", "src/absence.ts"];

describe("how large each usage profile bundles", () => {
  // Re-measured after integrating main and validating malformed rule trees.
  // A/B/C measured 73,435 / 138,208 / 77,999 bytes (unminified); retain a narrow
  // budget rather than disabling profile checks. D/E keep their existing caps.
  it("A: a model run with performSync", async () => {
    expect((await bundled("a")).size).toBeLessThan(73_550);
  });
  it("B: A with decimals", async () => {
    expect((await bundled("b")).size).toBeLessThan(138_320);
  });
  it("C: A with temporal schemas and arithmetic", async () => {
    expect((await bundled("c")).size).toBeLessThan(78_120);
  });
  it("D: A with the declaration checks", async () => {
    expect((await bundled("d")).size).toBeLessThan(147_420);
  });
  it("E: the full entry", async () => {
    // Budget the user owns; bytes measured: origin/main 719,721, PR 159 720,629, PR 162 724,106, PR 158 719,991, more PRs coming.
    expect((await bundled("e")).size).toBeLessThan(740_000);
  });
});

describe("what each usage profile leaves out", () => {
  it("A: carries no rewrite of a model for the analyses", async () => {
    const { text } = await bundled("a");
    for (const name of ["inlineInputBindings", "translationOf", "independentParts", "satisfyComparison", "arithmeticOf", "roundOf", "roundedAt", "moveTemporal", "disregardedPaths"]) expect(text, name).not.toContain(`function ${name}(`);
  });
  it("A: carries no analysis, decimal.js or temporal code", async () => {
    const a = await bundled("a");
    for (const part of [...analyses, "src/temporal.ts", "node_modules/decimal.js/"]) expect(a.has(part), part).toBe(false);
  });
  it("B: adds decimal.js and nothing of the analyses", async () => {
    const b = await bundled("b");
    expect(b.has("node_modules/decimal.js/")).toBe(true);
    for (const part of analyses) expect(b.has(part), part).toBe(false);
  });
  it("C: adds temporal code and nothing of the analyses or decimal.js", async () => {
    const c = await bundled("c");
    expect(c.has("src/temporal.ts")).toBe(true);
    for (const part of [...analyses, "node_modules/decimal.js/"]) expect(c.has(part), part).toBe(false);
  });
  it("D: brings the analyses and no verification tool", async () => {
    const d = await bundled("d");
    for (const part of analyses) expect(d.has(part), part).toBe(true);
    for (const part of ["src/specification.ts", "src/proof.ts"]) expect(d.has(part), part).toBe(false);
  });
  it("E: brings the analyses and no machine verification tool", async () => {
    const e = await bundled("e");
    for (const part of [...analyses, "src/specification.ts", "src/machine.ts", "src/world.ts"]) expect(e.has(part), part).toBe(true);
    for (const part of ["src/machine-check.ts", "src/simulate.ts", "src/interleave.ts", "src/replay.ts", "src/tla.ts", "src/tla-validate.ts"]) expect(e.has(part), part).toBe(false);
  });
});

describe("where the verification tools are taken from", () => {
  const left = ["specifyMachine", "isMachineSpecification", "checkMachine", "reach", "simulateMachine", "checkInterleavings", "replayMachine", "toTla", "checkMachineTla", "checkInterleavingsTla", "proveMachine"];
  it("the full entry no longer exports them and the verification entry exports every one", async () => {
    const full = await import("../src/index.js");
    const verification = await import("../src/verification.js");
    for (const name of left) {
      expect(name in full, `full ${name}`).toBe(false);
      expect(typeof (verification as Record<string, unknown>)[name], `verification ${name}`).toBe("function");
    }
  });
});
