import { expect, it, vi } from "vitest";
import { chmod, mkdir, mkdtemp, readFile, readdir, rm, writeFile, access, stat, symlink } from "node:fs/promises";
import { tmpdir } from "node:os";
import { createHash } from "node:crypto";
import { basename, dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { gzipSync } from "node:zlib";
import { manyanBinary } from "../src/native-manyan.js";
import { manyanVersion, nativeTarget, prepareNativeManyan } from "../src/manyan-download.js";
import { check } from "../src/manyan-check.js";
import { runIsolated } from "../src/isolated.js";
import { wheel } from "./support/wheel.js";

const windowsFiles = ["LICENSE", "THIRD-PARTY-NOTICES", "cygwin1.dll", "manyan.exe"];
const unixFiles = ["LICENSE", "THIRD-PARTY-NOTICES", "manyan"];
const sha = (bytes: Uint8Array) => createHash("sha256").update(bytes).digest("hex");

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
      else expect((await readdir(dirname(binary!))).sort()).toStrictEqual(unixFiles);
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

it("selects the official Windows wheels, whose x64 files both architectures run", () => {
  const x64 = nativeTarget("win32", "x64")!, arm64 = nativeTarget("win32", "arm64")!;
  expect(x64.url).toMatch(/^https:\/\/files\.pythonhosted\.org\/.*\/manyan-0\.38\.2-py3-none-win_amd64\.whl$/);
  expect(arm64.url).toMatch(/^https:\/\/files\.pythonhosted\.org\/.*\/manyan-0\.38\.2-py3-none-win_arm64\.whl$/);
  expect(Object.keys(x64.files).sort()).toStrictEqual(windowsFiles);
  expect(arm64.files).toStrictEqual(x64.files);
  expect(nativeTarget("darwin", "arm64")?.suffix).toBe("macos-arm64");
  expect(nativeTarget("linux", "x64")?.suffix).toBe("linux-x86_64");
  expect(nativeTarget("win32", "ia32")).toBeUndefined();
});

/** The Windows target of an architecture, reading a wheel of the test's own. */
function windowsFixture(arch: "arm64" | "x64") {
  const contents = Object.fromEntries(windowsFiles.map(name => [name, Buffer.from(`test ${name}`)]));
  const official = nativeTarget("win32", arch)!;
  const archive = wheel(Object.fromEntries(windowsFiles.map(name => [official.members![name]!.member, contents[name]!])));
  const members = Object.fromEntries(windowsFiles.map(name =>
    [name, { member: official.members![name]!.member, size: contents[name]!.length, hash: sha(contents[name]!) }]));
  const target = { ...official, archiveHash: sha(archive), size: archive.length, members,
    files: Object.fromEntries(windowsFiles.map(name => [name, members[name]!.hash])) };
  return { target, contents, archive };
}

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

/** A Unix target whose archive holds the test's own files under the author's names. */
function unixFixture(platform: "darwin" | "linux", arch: "arm64" | "x64") {
  const official = nativeTarget(platform, arch)!;
  const contents = Object.fromEntries(unixFiles.map(name => [name, Buffer.from(`test ${name}`)]));
  const blocks = unixFiles.flatMap(name => {
    const header = Buffer.alloc(512), content = contents[name]!;
    header.write(`manyan-${manyanVersion}-${official.suffix}/${name}`);
    header.write(content.length.toString(8).padStart(11, "0"), 124);
    header.write("0", 156);
    return [header, content, Buffer.alloc(512 - content.length % 512)];
  });
  const archive = gzipSync(Buffer.concat([...blocks, Buffer.alloc(1024)]));
  const target = { ...official, archiveHash: sha(archive), size: archive.length,
    files: Object.fromEntries(unixFiles.map(name => [name, sha(contents[name]!)])) };
  return { target, contents, archive };
}

it.each([["linux", "arm64"], ["linux", "x64"], ["darwin", "arm64"], ["darwin", "x64"]] as const)(
  "installs the author's notices beside the %s %s executable and refuses a changed one", async (platform, arch) => {
    const cache = await mkdtemp(join(tmpdir(), "chisel-manyan-unix-"));
    try {
      expect(Object.keys(nativeTarget(platform, arch)!.files).sort()).toStrictEqual(unixFiles);
      const { target, contents, archive } = unixFixture(platform, arch);
      const fetcher = vi.fn<typeof fetch>(async () => new Response(new Uint8Array(archive)));
      const prepare = () => prepareNativeManyan({ target, cache, fetcher });
      const [binary, other] = await Promise.all([prepare(), prepare()]);
      expect(other).toBe(binary);
      const directory = dirname(binary!);
      expect((await readdir(directory)).sort()).toStrictEqual(unixFiles);
      const downloads = fetcher.mock.calls.length;
      if (process.platform !== "win32") {
        await chmod(binary!, 0o600);
        await prepare();
        const ready = await stat(binary!, { bigint: true });
        expect(ready.mode & 0o7777n).toBe(0o755n);
        await prepare();
        expect((await stat(binary!, { bigint: true })).ctimeNs).toBe(ready.ctimeNs);
      }
      for (const name of unixFiles) {
        await writeFile(join(directory, name), "changed");
        await expect(prepare()).rejects.toThrow("Invalid Manyan cache");
        await writeFile(join(directory, name), contents[name]!);
      }
      expect(await prepare()).toBe(binary);
      expect(fetcher).toHaveBeenCalledTimes(downloads);
    } finally { await rm(cache, { recursive: true, force: true }); }
  });

it.each(["arm64", "x64"] as const)("installs the Windows %s wheel's files together and refuses a changed one", async arch => {
  const cache = await mkdtemp(join(tmpdir(), "chisel-manyan-wheel-"));
  try {
    const { target, contents, archive } = windowsFixture(arch);
    const fetcher = vi.fn<typeof fetch>(async () => new Response(new Uint8Array(archive)));
    const prepare = () => prepareNativeManyan({ target, cache, fetcher });
    const binary = (await prepare())!;
    const directory = dirname(binary);
    expect((await readdir(directory)).sort()).toStrictEqual(windowsFiles);
    for (const name of windowsFiles) expect(await readFile(join(directory, name))).toStrictEqual(contents[name]);
    expect(await prepare()).toBe(binary);
    for (const name of windowsFiles) {
      await writeFile(join(directory, name), "changed");
      await expect(prepare()).rejects.toThrow("Invalid Manyan cache");
      await writeFile(join(directory, name), contents[name]!);
    }
    expect(await prepare()).toBe(binary);
    expect(fetcher).toHaveBeenCalledOnce();
  } finally { await rm(cache, { recursive: true, force: true }); }
});

it("keeps the build an older Chisel installed on Windows", async () => {
  const cache = await mkdtemp(join(tmpdir(), "chisel-manyan-upgrade-"));
  try {
    const old = join(cache, "manyan-v0.33.2-zig.2", "windows-arm64", "manyan.exe");
    await mkdir(dirname(old), { recursive: true });
    await writeFile(old, "old binary");
    const { target, contents, archive } = windowsFixture("arm64");
    const fetcher = vi.fn<typeof fetch>(async () => new Response(new Uint8Array(archive)));
    const binary = (await prepareNativeManyan({ target, cache, fetcher }))!;
    expect(binary).not.toBe(old);
    expect(await readFile(binary)).toStrictEqual(contents["manyan.exe"]);
    expect(await readFile(old, "utf8")).toBe("old binary");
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
    expect(fetcher).toHaveBeenCalledWith(windows.url, expect.anything());
    await expect(access(join(cache, windows.version))).rejects.toMatchObject({ code: "ENOENT" });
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
