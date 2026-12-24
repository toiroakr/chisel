import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { expect, it } from "vitest";
import { manyanVersion } from "../src/manyan-download.js";

const root = new URL("../", import.meta.url);
const installed = new URL("node_modules/@soasme/manyan/", root);
const name = "@soasme/manyan";
const version = "0.33.2";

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
    resolved: "https://registry.npmjs.org/@soasme/manyan/-/manyan-0.33.2.tgz",
    integrity: "sha512-I2g3UREGz12FhV1v9ALJW7eEyp9QvUps/oRc6TOLqcUYgOz5HK5wRF4uny/hcqbTa/MacfszI1nplGrZfVJEZA==",
    license: "MIT",
  });
  expect(json("package.json", installed)).toMatchObject({ name, version, license: "MIT" });
});

it("matches the reproduced WASM and generated glue to the installed fallback", () => {
  expect(digest("manyan.wasm", installed)).toBe("029d83f23d0f8b06c7fcf914e319e9cd5d8a34d410d2471850be2a9f2b6e72ae");
  expect(digest("manyan.mjs", installed)).toBe("8940d85542b80d987ee69c0decc8a8a53b541b663830a2c2bef94b675643999a");
});

it("preserves the upstream MIT license and the reviewed Emscripten attribution corpus", () => {
  const license = digest("LICENSE", installed);
  expect(license).toBe("f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68");
  expect(digest("licenses/manyan.txt")).toBe(license);
  expect(digest("licenses/emscripten-7.0.0-manyan-wasm.txt")).toBe("166bc9646ff20bd20c957aa507eb4a06f4bae4e8cd8c936ae279dcc8d55b1788");
});
