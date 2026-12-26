import { expect, it, vi } from "vitest";
import { chmod, mkdir, mkdtemp, readFile, readdir, rm, writeFile, access, stat, symlink } from "node:fs/promises";
import { tmpdir } from "node:os";
import { createHash } from "node:crypto";
import { basename, dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { manyanBinary } from "../src/native-manyan.js";
import { manyanVersion, nativeTarget, prepareNativeManyan } from "../src/manyan-download.js";
import { check } from "../src/manyan-check.js";
import { runIsolated } from "../src/isolated.js";

const windowsNotices = [
  "manyan.txt", "mingw-w64.txt", "zig.txt", "zig-libcxx.txt",
  "zig-0.17.1-manyan-crt-stdarg.txt", "zig-0.17.1-manyan-headers.txt",
  "zig-0.17.1-manyan-mingw-references.txt", "zig-0.17.1-manyan-mingw-selected.txt",
  "zig-0.17.1-manyan-llvm.txt", "zig-0.17.1-manyan-musl.txt",
  "zig-0.17.1-manyan-musl-math.txt", "mingw-w64-widl.txt",
];
const windowsFiles = ["manyan.exe", ...windowsNotices].sort();

const target = nativeTarget();
const supported = target !== undefined;
it("selects the native executable prepared for this platform, while allowing an explicit WASM override", async () => {
  vi.stubEnv("CHISEL_MANYAN", undefined);
  try {
    const binary = await manyanBinary();
    if (supported && (binary !== undefined || process.env.CI)) {
      expect(binary).toBeDefined();
      expect(basename(binary!)).toBe(target.executable);
      if (process.platform === "win32") expect((await readdir(dirname(binary!))).sort()).toStrictEqual(windowsFiles);
      if (process.platform === "linux") {
        const runtime = await readFile(join(dirname(binary!), "manyan-linux-runtime-0220bad2c8f5.txt"));
        expect(runtime.equals(await readFile(new URL("../licenses/manyan-linux-runtime.txt", import.meta.url)))).toBe(true);
      }
      const fetcher = vi.fn<typeof fetch>().mockRejectedValue(new Error("offline"));
      expect(await prepareNativeManyan({ fetcher })).toBe(binary);
      expect(fetcher).not.toHaveBeenCalled();
    } else expect(binary).toBeUndefined();
    vi.stubEnv("CHISEL_MANYAN", "wasm");
    expect(await manyanBinary()).toBeUndefined();
    vi.stubEnv("CHISEL_MANYAN", "/explicit/manyan");
    expect(await manyanBinary()).toBe("/explicit/manyan");
  } finally { vi.unstubAllEnvs(); }
});

it("selects distinct, DLL-free Windows executables for x64 and arm64", () => {
  expect(nativeTarget("win32", "arm64")).not.toBe(nativeTarget("win32", "x64"));
  expect(nativeTarget("win32", "arm64")).toMatchObject({ format: "exe", name: "manyan-0.33.2-windows-arm64.exe", executable: "manyan.exe" });
  expect(nativeTarget("win32", "x64")).toMatchObject({ format: "exe", name: "manyan-0.33.2-windows-x86_64.exe", executable: "manyan.exe", files: { "manyan.exe": expect.any(String) } });
  expect(nativeTarget("darwin", "arm64")?.suffix).toBe("macos-arm64");
  expect(nativeTarget("linux", "x64")?.suffix).toBe("linux-x86_64");
  expect(nativeTarget("win32", "ia32")).toBeUndefined();
});

it("rejects an incomplete Manyan installation offline without replacing its contents", async () => {
  const cache = await mkdtemp(join(tmpdir(), "chisel-manyan-partial-"));
  const target = nativeTarget("linux", "x64")!;
  const directory = join(cache, manyanVersion, target.suffix);
  const license = join(directory, "LICENSE");
  const fetcher = vi.fn<typeof fetch>().mockRejectedValue(new Error("offline"));
  try {
    await mkdir(directory, { recursive: true });
    await writeFile(license, "partial");
    await expect(prepareNativeManyan({ cache, target, fetcher })).rejects.toThrow("Invalid Manyan cache");
    expect(fetcher).not.toHaveBeenCalled();
    expect(await readFile(license, "utf8")).toBe("partial");
  } finally { await rm(cache, { recursive: true, force: true }); }
});

it.each(["arm64", "x64"] as const)("migrates Linux %s runtime notices offline and refuses a corrupt copy", async arch => {
  const cache = await mkdtemp(join(tmpdir(), "chisel-manyan-linux-"));
  const bytes = Buffer.from("fixture");
  const files = { manyan: createHash("sha256").update(bytes).digest("hex"), LICENSE: nativeTarget("linux", arch)!.files.LICENSE! };
  const linux = { ...nativeTarget("linux", arch)!, files };
  const directory = join(cache, manyanVersion, linux.suffix);
  const binary = join(directory, "manyan");
  const notice = join(directory, "manyan-linux-runtime-0220bad2c8f5.txt");
  const fetcher = vi.fn<typeof fetch>().mockRejectedValue(new Error("offline"));
  const prepare = () => prepareNativeManyan({ target: linux, cache, fetcher });
  try {
    await mkdir(directory, { recursive: true });
    await writeFile(binary, bytes);
    await writeFile(join(directory, "LICENSE"), await readFile(new URL("../licenses/manyan.txt", import.meta.url)));
    const initial = await stat(binary, { bigint: true });
    expect(await Promise.all([prepare(), prepare()])).toEqual([binary, binary]);
    if (process.platform !== "win32") {
      await chmod(binary, 0o600);
      await prepare();
      const ready = await stat(binary, { bigint: true });
      expect(ready.mode & 0o7777n).toBe(0o755n);
      await prepare();
      expect((await stat(binary, { bigint: true })).ctimeNs).toBe(ready.ctimeNs);
    }
    const packaged = await readFile(new URL("../licenses/manyan-linux-runtime.txt", import.meta.url));
    expect((await readFile(notice)).equals(packaged)).toBe(true);
    packaged[0] = packaged[0]! ^ 1;
    await writeFile(notice, packaged);
    await expect(prepare()).rejects.toThrow("Invalid Manyan source notice");
    expect((await readFile(notice)).equals(packaged)).toBe(true);
    expect(await stat(binary, { bigint: true })).toMatchObject({ dev: initial.dev, ino: initial.ino, mtimeNs: initial.mtimeNs });
    expect(fetcher).not.toHaveBeenCalled();
  } finally { await rm(cache, { recursive: true, force: true }); }
});

it.each(["arm64", "x64"] as const)("installs and repairs Windows %s notices offline without replacing the executable", async arch => {
  const cache = await mkdtemp(join(tmpdir(), "chisel-manyan-exe-"));
  try {
    const bytes = Buffer.from("test exe bytes");
    const digest = createHash("sha256").update(bytes).digest("hex");
    const target = { ...nativeTarget("win32", arch)!, archiveHash: digest, size: bytes.length, files: { "manyan.exe": digest } };
    const fetcher = vi.fn<typeof fetch>().mockResolvedValue(new Response(bytes));
    const binary = (await prepareNativeManyan({ target, cache, fetcher }))!;
    expect(await readFile(binary)).toEqual(bytes);
    const directory = dirname(binary);
    const initial = await stat(binary, { bigint: true });
    expect((await readdir(directory)).sort()).toStrictEqual(windowsFiles);
    const prepare = () => prepareNativeManyan({ target, cache, fetcher });
    for (const name of windowsNotices) {
      const packaged = await readFile(new URL(`../licenses/${name}`, import.meta.url));
      const notice = join(directory, name);
      expect((await readFile(notice)).equals(packaged)).toBe(true);
      await rm(notice);
    }
    expect(await Promise.all([prepare(), prepare()])).toEqual([binary, binary]);
    expect((await readdir(directory)).sort()).toStrictEqual(windowsFiles);
    for (const name of windowsNotices) {
      const notice = join(directory, name);
      const packaged = await readFile(new URL(`../licenses/${name}`, import.meta.url));
      expect((await readFile(notice)).equals(packaged)).toBe(true);
      const altered = Buffer.from(packaged);
      altered[0] = altered[0]! ^ 1;
      await writeFile(notice, altered);
      await expect(prepare()).rejects.toThrow("Invalid Manyan source notice");
      expect((await readFile(notice)).equals(altered)).toBe(true);
      await writeFile(notice, packaged);
    }
    // A missing notice must not trigger repair before all present files pass validation.
    const missing = join(directory, "manyan.txt");
    const corrupt = join(directory, "mingw-w64.txt");
    const original = await readFile(corrupt);
    const altered = Buffer.from(original);
    altered[0] = altered[0]! ^ 1;
    await rm(missing);
    await writeFile(corrupt, altered);
    await expect(prepare()).rejects.toThrow("Invalid Manyan source notice");
    expect(await readFile(corrupt)).toStrictEqual(altered);
    await expect(access(missing)).rejects.toMatchObject({ code: "ENOENT" });
    await writeFile(corrupt, original);
    expect(await prepare()).toBe(binary);
    expect(await stat(binary, { bigint: true })).toMatchObject({ dev: initial.dev, ino: initial.ino, mtimeNs: initial.mtimeNs });
    if (process.platform !== "win32") {
      const notice = join(directory, "manyan.txt");
      await rm(notice);
      await symlink(fileURLToPath(new URL("../licenses/manyan.txt", import.meta.url)), notice);
      await expect(prepare()).rejects.toThrow("Invalid Manyan source notice");
    }
    expect(await readFile(binary)).toEqual(bytes);
    expect(fetcher).toHaveBeenCalledTimes(1);
  } finally { await rm(cache, { recursive: true, force: true }); }
});

it("keeps the prior compiler build separate from a new Windows release", async () => {
  const cache = await mkdtemp(join(tmpdir(), "chisel-manyan-upgrade-"));
  try {
    const old = join(cache, "0.33.2", "windows-arm64", "manyan.exe");
    await mkdir(dirname(old), { recursive: true });
    await writeFile(old, "old binary");
    const bytes = Buffer.from("new binary");
    const digest = createHash("sha256").update(bytes).digest("hex");
    const target = { ...nativeTarget("win32", "arm64")!, archiveHash: digest, size: bytes.length, files: { "manyan.exe": digest } };
    const fetcher = vi.fn<typeof fetch>().mockResolvedValue(new Response(bytes));
    const binary = (await prepareNativeManyan({ target, cache, fetcher }))!;
    expect(binary).not.toBe(old);
    expect(await readFile(binary)).toEqual(bytes);
    expect(await readFile(old, "utf8")).toBe("old binary");
    expect(await prepareNativeManyan({ target, cache, fetcher })).toBe(binary);
    expect(fetcher).toHaveBeenCalledOnce();
  } finally { await rm(cache, { recursive: true, force: true }); }
});

it("cancels unsuccessful HTTP response bodies", async () => {
  const cache = await mkdtemp(join(tmpdir(), "chisel-manyan-http-"));
  try {
    const cancel = vi.fn();
    const body = new ReadableStream({ cancel });
    const fetcher = vi.fn<typeof fetch>().mockResolvedValue(new Response(body, { status: 503 }));
    await expect(prepareNativeManyan({ cache, target: nativeTarget("win32", "x64")!, fetcher })).rejects.toThrow("HTTP 503");
    expect(cancel).toHaveBeenCalledOnce();
  } finally { await rm(cache, { recursive: true, force: true }); }
});

it("rejects a mismatched release without installing any file", async () => {
  const cache = await mkdtemp(join(tmpdir(), "chisel-invalid-manyan-"));
  try {
    const windows = nativeTarget("win32", "x64")!;
    const fetcher = vi.fn<typeof fetch>().mockResolvedValue(new Response(new Uint8Array(windows.size)));
    await expect(prepareNativeManyan({ target: windows, cache, fetcher })).rejects.toThrow("checksum mismatch");
    expect(fetcher).toHaveBeenCalledWith("https://github.com/toiroakr/chisel/releases/download/manyan-v0.33.2-zig.2/manyan-0.33.2-windows-x86_64.exe", expect.anything());
    await expect(access(join(cache, "manyan-v0.33.2-zig.2"))).rejects.toMatchObject({ code: "ENOENT" });
  } finally { await rm(cache, { recursive: true, force: true }); }
});

it.skipIf(!supported)("falls back offline without downloading again in the same process", async () => {
  const cache = await mkdtemp(join(tmpdir(), "chisel-offline-manyan-"));
  const fetcher = vi.fn<typeof fetch>().mockRejectedValue(new Error("offline"));
  vi.stubEnv("CHISEL_MANYAN_CACHE", cache);
  vi.stubEnv("CHISEL_MANYAN", undefined);
  vi.stubGlobal("fetch", fetcher);
  const warning = vi.spyOn(process, "emitWarning").mockImplementation(() => {});
  try {
    expect(await manyanBinary()).toBeUndefined();
    expect(await manyanBinary()).toBeUndefined();
    expect(fetcher).toHaveBeenCalledTimes(1);
    expect(warning).toHaveBeenCalled();
  } finally { warning.mockRestore(); vi.unstubAllGlobals(); vi.unstubAllEnvs(); await rm(cache, { recursive: true, force: true }); }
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

it("reports a native parser error without crashing", async () => {
  vi.stubEnv("CHISEL_MANYAN", undefined);
  try {
    const result = await check({
      source: "---- MODULE Broken ----\nVARIABLE x\nInit == x =\nNext == UNCHANGED x\n====",
      config: "INIT Init\nNEXT Next\n",
    });
    expect(result.status).toBe("error");
    expect(result.failure?.message).toMatch(/Parse Error/);
  } finally { vi.unstubAllEnvs(); }
});

it.skipIf(process.platform === "win32")("kills the OS process and removes its model directory on isolated timeout", async () => {
  const directory = await mkdtemp(join(tmpdir(), "chisel-test-native-"));
  // The timeout is measured by the controller from worker creation. On slow
  // runners, worker startup can consume that entire budget before the child
  // exists. Drive the real controller's timer only after observing its child.
  const realSetTimeout = globalThis.setTimeout;
  let pending: ReturnType<typeof runIsolated> | undefined;
  try {
    const binary = join(directory, "manyan");
    const marker = join(directory, "started.json");
    await writeFile(binary, `#!${process.execPath}
const fs = require('node:fs'); fs.writeFileSync(${JSON.stringify(marker + ".tmp")}, JSON.stringify({pid:process.pid,cwd:process.cwd()})); fs.renameSync(${JSON.stringify(marker + ".tmp")}, ${JSON.stringify(marker)}); setInterval(()=>{},1000);
`, { mode: 0o755 });
    vi.stubEnv("CHISEL_MANYAN", binary);
    vi.useFakeTimers({ toFake: ["setTimeout", "clearTimeout"] });
    pending = runIsolated(["model-check", fileURLToPath(new URL("../examples/order-machine.spec.ts", import.meta.url)), "--engine", "tla"], 4000);
    const deadline = Date.now() + 20000;
    let started: string;
    for (;;) {
      try {
        started = await readFile(marker, "utf8");
        break;
      } catch (error) {
        if ((error as NodeJS.ErrnoException).code !== "ENOENT") throw error;
      }
      if (Date.now() >= deadline) throw new Error("Native Manyan child did not start within 20 seconds");
      await new Promise<void>(resolve => realSetTimeout(resolve, 25));
    }
    const { pid, cwd } = JSON.parse(started);
    expect(() => process.kill(pid, 0)).not.toThrow();
    await vi.advanceTimersByTimeAsync(4000);
    const result = await pending;
    expect(result.error).toContain("worker was terminated");
    expect(() => process.kill(pid, 0)).toThrow();
    await expect(access(cwd)).rejects.toMatchObject({ code: "ENOENT" });
  } finally {
    // A startup/marker failure must still terminate the worker and any native
    // process instead of leaving the fixture or timer running.
    try {
      if (pending) {
        await vi.advanceTimersByTimeAsync(4000);
        await pending;
      }
    } finally {
      vi.useRealTimers();
      vi.unstubAllEnvs();
      await rm(directory, { recursive: true, force: true });
    }
  }
}, 30000);
