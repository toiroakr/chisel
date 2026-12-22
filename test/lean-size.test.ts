import { resolve } from "node:path";
import { gzipSync } from "node:zlib";
import { build } from "esbuild";
import { describe, expect, it } from "vitest";

async function sizes(name: string) {
  const entryPoints = [resolve(import.meta.dirname, "fixtures/lean", `${name}.ts`)];
  const plain = await build({ entryPoints, bundle: true, platform: "node", format: "esm", write: false, external: ["temporal-spec", "@soasme/manyan", "z3-solver"] });
  const minified = await build({ entryPoints, bundle: true, platform: "node", format: "esm", write: false, minify: true, external: ["temporal-spec", "@soasme/manyan", "z3-solver"] });
  const code = minified.outputFiles[0]!.contents;
  return { plain: plain.outputFiles[0]!.text.length, minified: code.length, gzip: gzipSync(code).length, text: plain.outputFiles[0]!.text };
}

describe("a decision run from the function-based runtime", () => {
  it("stays within today's size", async () => {
    const found = await sizes("a");
    expect(found.plain).toBeLessThan(17_850);
    expect(found.minified).toBeLessThan(9_700);
    expect(found.gzip).toBeLessThan(4_000);
  });

  it("holds neither the protocol nor the input-case clauses where a decision writes none", async () => {
    const found = await sizes("a");
    for (const text of ["is not a declared effect", "before every", "Protocol ", "function given"]) expect(found.text, text).not.toContain(text);
  });

  it("holds them where a decision writes them, for a few kilobytes more", async () => {
    const found = await sizes("p");
    for (const text of ["is not a declared effect", "Protocol ", "function given"]) expect(found.text, text).toContain(text);
    expect(found.plain).toBeLessThan(21_300);
    expect(found.minified).toBeLessThan(11_750);
    expect(found.gzip).toBeLessThan(4_700);
  });

  it.fails("reaches the size of the smallest state machine libraries", async () => {
    const found = await sizes("a");
    expect(found.plain).toBeLessThan(6_000);
    expect(found.minified).toBeLessThan(3_000);
    expect(found.gzip).toBeLessThan(1_300);
  });
});
