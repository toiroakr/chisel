import { readFile } from "node:fs/promises";
import { join } from "node:path";
import { manyanVersion, nativeTarget, prepareNativeManyan } from "../src/manyan-download.js";
import { fetchForManyanCI } from "./ci-manyan-fetch.js";
const pkg = JSON.parse(await readFile(new URL("../package.json", import.meta.url), "utf8"));
if (pkg.dependencies["@soasme/manyan"] !== manyanVersion) throw new Error("Update the native Manyan manifest when changing the WASM version");
const target = nativeTarget();
const local = process.env.CHISEL_MANYAN_BUILD;
const fetcher = local && target?.format === "exe"
  ? async () => new Response(new Uint8Array(await readFile(join(local, target.name!))))
  : process.env.CI && !local ? fetchForManyanCI : undefined;
const binary = await prepareNativeManyan({ timeout: 120000, fetcher }).catch(error => {
  // CI must exercise actual native binaries, not silently pass with WASM.
  if (process.env.CI || local) throw error;
  process.emitWarning(`Native Manyan unavailable; using WASM: ${error instanceof Error ? error.message : String(error)}`, { code: "CHISEL_MANYAN_FALLBACK" });
  return undefined;
});
console.log(binary ? `Prepared Manyan ${manyanVersion}: ${binary}` : "No native Manyan release for this platform; using WASM");
