import { createHash } from "node:crypto";
import { mkdir, mkdtemp, readFile, readdir, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { expect, it, vi } from "vitest";
import manyan from "../src/manyan-notices.json" with { type: "json" };
import z3 from "../src/z3-notices.json" with { type: "json" };
import { nativeTarget, prepareNativeManyan } from "../src/manyan-download.js";
import { cachedInstallation } from "../src/native-notices.js";
import { prepareZ3 } from "../src/z3-download.js";

const binary = Buffer.from("fixture");
const hash = createHash("sha256").update(binary).digest("hex");
const sourceName = "Z3-SOURCE-NOTICES.txt";

it.each(["linux-x64", "linux-arm64", "darwin-x64", "darwin-arm64", "win32-x64", "win32-arm64"] as const)(
  "rejects a missing Z3 notice in %s before downloading or reusing an executable", async key => {
    const cache = await mkdtemp(join(tmpdir(), "notice-manifest-"));
    const fetcher = vi.fn<typeof fetch>().mockRejectedValue(new Error("offline"));
    const executable = key.startsWith("win32") ? "z3.exe" : "z3";
    const target = { url: "https://example.invalid/z3", archiveSize: binary.length, archiveHash: hash,
      binarySize: binary.length, binaryHash: hash, executable };
    const prepare = () => prepareZ3({ key, cache, target, fetcher });
    const original = z3.windows.slice();
    try {
      const directory = join(cache, z3.version, key);
      const remove = key.startsWith("win32") ? "zig-mingw-stdarg.txt"
        : key.startsWith("darwin") ? "zig-libcxx.txt" : sourceName;
      z3.windows.splice(z3.windows.findIndex(p => p.cacheName === remove), 1);
      await expect(prepare()).rejects.toThrow(/notice inventory/);
      expect(fetcher).not.toHaveBeenCalled();
      await mkdir(directory, { recursive: true });
      await writeFile(join(directory, executable), binary);
      await expect(prepare()).rejects.toThrow(/notice inventory/);
      expect(await readdir(directory)).toStrictEqual([executable]);
      expect(await readFile(join(directory, executable))).toStrictEqual(binary);
    } finally {
      z3.windows.splice(0, z3.windows.length, ...original);
      await rm(cache, { recursive: true, force: true });
    }
  },
);

it("rejects an empty, duplicated, redirected or rewritten Manyan inventory before network or cache writes", async () => {
  const cache = await mkdtemp(join(tmpdir(), "notice-manifest-"));
  const fetcher = vi.fn<typeof fetch>().mockRejectedValue(new Error("offline"));
  const target = { ...nativeTarget("win32", "arm64")!, archiveHash: hash, size: binary.length, files: { "manyan.exe": hash } };
  const original = manyan.windows.slice();
  const first = original[0]!;
  const prepare = () => prepareNativeManyan({ cache, target, fetcher });
  try {
    for (const pins of [[], original.slice(1), [original[1]!, ...original.slice(1)],
      ...[{ source: "licenses/zig.txt" }, { cacheName: "other.txt" }, { size: first.size + 1 }, { sha256: hash }]
        .map(change => [{ ...first, ...change }, ...original.slice(1)])]) {
      manyan.windows.splice(0, manyan.windows.length, ...pins);
      await expect(prepare()).rejects.toThrow(/notice inventory/);
    }
    expect(fetcher).not.toHaveBeenCalled();
    expect(await readdir(cache)).toStrictEqual([]);
    const directory = join(cache, manyan.releaseTag, target.suffix);
    await mkdir(directory, { recursive: true });
    await writeFile(join(directory, "manyan.exe"), binary);
    manyan.windows.length = 0;
    await expect(prepare()).rejects.toThrow(/notice inventory/);
    expect(await readdir(directory)).toStrictEqual(["manyan.exe"]);
  } finally {
    manyan.windows.splice(0, manyan.windows.length, ...original);
    await rm(cache, { recursive: true, force: true });
  }
});

it("links each Windows Manyan cache notice in the packaged recovery guide", async () => {
  const guide = await readFile(new URL("../licenses/README.md", import.meta.url), "utf8");
  const windows = guide.split(/^## /m).find(section => section.startsWith("Windows Manyan "));
  expect(windows).toContain(manyan.releaseTag);
  const links = Array.from(windows?.matchAll(/\]\(([^()\s/]+\.txt)\)/g) ?? [], match => match[1]);
  expect(links.sort()).toStrictEqual(manyan.windows.map(pin => pin.cacheName).sort());
});

it("accepts a concurrent installation only after rechecking its files", async () => {
  const cache = await mkdtemp(join(tmpdir(), "chisel-concurrent-install-"));
  const directory = join(cache, "install");
  const path = join(directory, "solver");
  try {
    await expect(cachedInstallation("Z3", directory, async () => false)).resolves.toBe(false);
    await mkdir(directory);
    await expect(cachedInstallation("Z3", directory, async () => false)).resolves.toBe(false);
    const verify = vi.fn(async () => (await readFile(path)).equals(binary)).mockImplementationOnce(async () => {
      await writeFile(path, binary);
      return false;
    });
    await expect(cachedInstallation("Z3", directory, verify)).resolves.toBe(true);
    expect(verify).toHaveBeenCalledTimes(2);
  } finally { await rm(cache, { recursive: true, force: true }); }
});
