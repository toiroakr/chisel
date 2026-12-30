import { readFile } from "node:fs/promises";
import { manyanVersion, nativeTarget, prepareNativeManyan } from "../src/manyan-download.js";
import { fetchForManyanCI } from "./ci-manyan-fetch.js";
const pkg = JSON.parse(await readFile(new URL("../package.json", import.meta.url), "utf8"));
if (pkg.dependencies["@soasme/manyan"] !== manyanVersion) throw new Error("Update the native Manyan manifest when changing the WASM version");
const target = nativeTarget();
const fetcher = process.env.CI ? fetchForManyanCI : undefined;
const binary = await prepareNativeManyan({ timeout: 120000, fetcher }).catch(error => {
  // CI must exercise actual native binaries, not silently pass with WASM.
  if (process.env.CI) throw error;
  process.emitWarning(`Native Manyan unavailable; using WASM: ${error instanceof Error ? error.message : String(error)}`, { code: "CHISEL_MANYAN_FALLBACK" });
  return undefined;
});
console.log(binary ? `Prepared Manyan ${target!.version}: ${binary}` : "No native Manyan release for this platform; using WASM");
