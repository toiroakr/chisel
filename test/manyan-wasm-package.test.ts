import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { expect, it } from "vitest";
import { manyanVersion } from "../src/manyan-download.js";

const root = new URL("../", import.meta.url);
const installed = new URL("node_modules/@soasme/manyan/", root);
const name = "@soasme/manyan";
const version = "0.38.2";

function json(path: string, base = root) {
  return JSON.parse(readFileSync(new URL(path, base), "utf8"));
}

function digest(path: string, base = root) {
  return createHash("sha256").update(readFileSync(new URL(path, base))).digest("hex");
}

it("locks the WASM fallback to the Manyan release reviewed for native and npm use", () => {
  expect(manyanVersion).toBe(version);
  expect(json("package.json").dependencies[name]).toBe(version);
  const { packages } = json("package-lock.json");
  expect(packages[""].dependencies[name]).toBe(version);
  expect(packages[`node_modules/${name}`]).toMatchObject({
    version,
    resolved: "https://registry.npmjs.org/@soasme/manyan/-/manyan-0.38.2.tgz",
    integrity: "sha512-MEBm6B9JT8EyJvbL5jG6Ft9hUAzNeM0XfiwbfLYs9ZOyrHgTNO6aU58ppVN52ZFX+OfTniuAon4sznSfMqkqZA==",
    license: "MIT",
  });
  expect(json("package.json", installed)).toMatchObject({ name, version, license: "MIT" });
});

it("matches the reproduced WASM and generated glue to the installed fallback", () => {
  expect(digest("manyan.wasm", installed)).toBe("15207f9710508b533dbcc307b610935751906eb7a27668a7ace5da051a67d49c");
  expect(digest("manyan.mjs", installed)).toBe("7667647de2f56588bc34aa5cebdb6a9f2a819f2ca074fcf3b4c5da9e17ae20af");
});

it("preserves the upstream MIT license and the reviewed Emscripten attribution corpus", () => {
  const license = digest("LICENSE", installed);
  expect(license).toBe("f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68");
  expect(digest("licenses/manyan.txt")).toBe(license);
  expect(digest("licenses/emscripten-7.0.0-manyan-wasm.txt")).toBe("4e1e8fdeb479d109ecafe7eb141a4bc731643043be8c2d3107d1aeff978b5431");
});
