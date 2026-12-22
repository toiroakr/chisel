import { expect, it, vi } from "vitest";
import { mkdtemp, readFile, rm, writeFile, access } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { manyanBinary } from "../src/native-manyan.js";
import { check } from "../src/manyan-check.js";
import { runIsolated } from "../src/isolated.js";

const supported = ["linux-x64", "linux-arm64", "darwin-x64", "darwin-arm64"].includes(`${process.platform}-${process.arch}`);
it("selects the native executable prepared for this platform, while allowing an explicit WASM override", async () => {
  vi.stubEnv("CHISEL_MANYAN", undefined);
  try {
    const binary = await manyanBinary();
    if (supported) expect(binary).toMatch(/manyan-native[/\\].*[/\\]manyan$/);
    else expect(binary).toBeUndefined();
    vi.stubEnv("CHISEL_MANYAN", "wasm");
    expect(await manyanBinary()).toBeUndefined();
    vi.stubEnv("CHISEL_MANYAN", "/explicit/manyan");
    expect(await manyanBinary()).toBe("/explicit/manyan");
  } finally { vi.unstubAllEnvs(); }
});

it("gives the same exact 64-bit counterexample with native and WASM", async () => {
  const source = "---- MODULE Wide ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 9223372036854775807\nNext == UNCHANGED x\nInv == x < 9223372036854775807\n====";
  const config = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
  vi.stubEnv("CHISEL_MANYAN", undefined);
  try {
    const native = await check({ source, config });
    vi.stubEnv("CHISEL_MANYAN", "wasm");
    const wasm = await check({ source, config });
    expect(native).toEqual(wasm);
    expect(native).toMatchObject({ status: "invariant-violation", violation: { trace: [{ state: { x: 9223372036854775807n } }] } });
  } finally { vi.unstubAllEnvs(); }
});

it.skipIf(process.platform === "win32")("kills the OS process and removes its model directory on isolated timeout", async () => {
  const directory = await mkdtemp(join(tmpdir(), "chisel-test-native-"));
  try {
    const binary = join(directory, "manyan");
    const marker = join(directory, "started.json");
    await writeFile(binary, `#!${process.execPath}\nrequire('node:fs').writeFileSync(${JSON.stringify(marker)}, JSON.stringify({pid:process.pid,cwd:process.cwd()}));setInterval(()=>{},1000);\n`, { mode: 0o755 });
    vi.stubEnv("CHISEL_MANYAN", binary);
    const result = await runIsolated(["model-check", fileURLToPath(new URL("../examples/order-machine.spec.ts", import.meta.url)), "--engine", "tla"], 4000);
    expect(result.error).toContain("worker was terminated");
    const { pid, cwd } = JSON.parse(await readFile(marker, "utf8"));
    expect(() => process.kill(pid, 0)).toThrow();
    await expect(access(cwd)).rejects.toMatchObject({ code: "ENOENT" });
  } finally { vi.unstubAllEnvs(); await rm(directory, { recursive: true, force: true }); }
}, 10000);
