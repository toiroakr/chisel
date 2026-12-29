import { createHash } from "node:crypto";
import { chmod, link, mkdtemp, mkdir, open, readFile, readdir, rm, symlink, truncate, writeFile, stat } from "node:fs/promises";
import { tmpdir } from "node:os";
import { delimiter, dirname, join } from "node:path";
import { deflateRawSync } from "node:zlib";
import { describe, expect, it, vi } from "vitest";
import { extractZ3, localZ3, prepareZ3, z3Target, type Z3Target } from "../src/z3-download.js";

vi.mock("node:fs/promises", async (importOriginal) => {
  const actual = await importOriginal<typeof import("node:fs/promises")>();
  return { ...actual, link: vi.fn(actual.link), open: vi.fn(actual.open) };
});

const hash = (bytes: Buffer) => createHash("sha256").update(bytes).digest("hex");
function fixture(): { archive: Buffer; target: Z3Target; binary: Buffer } {
  const binary = Buffer.from("test executable");
  const name = Buffer.from("archive/bin/z3");
  const compressed = deflateRawSync(binary);
  const local = Buffer.alloc(30);
  local.writeUInt32LE(0x04034b50); local.writeUInt16LE(8, 8); local.writeUInt16LE(name.length, 26);
  const central = Buffer.alloc(46);
  central.writeUInt32LE(0x02014b50); central.writeUInt16LE(8, 10); central.writeUInt32LE(compressed.length, 20);
  central.writeUInt32LE(binary.length, 24); central.writeUInt16LE(name.length, 28);
  const end = Buffer.alloc(22);
  end.writeUInt32LE(0x06054b50); end.writeUInt16LE(1, 8); end.writeUInt16LE(1, 10);
  end.writeUInt32LE(central.length + name.length, 12); end.writeUInt32LE(local.length + name.length + compressed.length, 16);
  const archive = Buffer.concat([local, name, compressed, central, name, end]);
  return { archive, binary, target: { url: "https://example.invalid/z3", archiveHash: hash(archive), archiveSize: archive.length,
    binaryHash: hash(binary), binarySize: binary.length, member: name.toString(), executable: "z3" } };
}
describe("managed native Z3", () => {
  it("pins four Unix architectures and two Windows ones", () => {
    const pins = [
      ["linux", "x64", "https://files.pythonhosted.org/packages/7e/46/fae38234604627a175c91baa0a02bcb4c42786e33102a0f83cd3604e5965/z3_solver-5.5.0.0-py3-none-manylinux_2_27_x86_64.whl", "fd14a8733748c4e5a6f8aa458ab592753436c97ee0900a17bcfd6f618bc7d060", "da6ff4e0768c4deb4fff02b9feb77d7f0a300fcef85dccb96dff896330e874fa"],
      ["linux", "arm64", "https://files.pythonhosted.org/packages/d0/a2/e73af2bcc8d59f9b6b459e381fb3002d5df83342ceefc26ec24329cd8d90/z3_solver-5.5.0.0-py3-none-manylinux_2_38_aarch64.whl", "c5b8e9128dc835a341ab603541e8439af2c8643ee90900f77dc37e8edd6442f4", "61a9fdcb995c7d0a8f63d9afed24bf60415362458c24a6ba19b9d4678aadb59a"],
      ["darwin", "arm64", "https://files.pythonhosted.org/packages/18/76/018e4426dde0cceb3b88bccd553aed4c5e8bf594e44d8cb37dfaebc39a79/z3_solver-5.5.0.0-py3-none-macosx_13_0_arm64.whl", "e891d3a0e31f5899d3beed8345b4565787cb59d9e2bb205ec86a776674096e89", "f14c495a26147f522d49e0ee82f875163b36599d39ebbaa8e6559f669f0e56b0"],
      ["darwin", "x64", "https://files.pythonhosted.org/packages/b3/f0/2995c99438e948678e293c97dfecc86680384e51e1d31af1fe6b34dc5d55/z3_solver-5.5.0.0-py3-none-macosx_13_0_x86_64.whl", "a48f023c77cbd15a9b1a91289e72a4cf186670478a06434e1bc77c98c76b2374", "925b53d178c6bcc9f6c91ab4a47d6295a991cba710b92328a9ce5aaab35e04cc"],
    ] as const;
    for (const [os, arch, url, archiveHash, binaryHash] of pins) {
      expect(z3Target(os, arch)).toMatchObject({ url, archiveHash, binaryHash });
    }
    const names = (arch: "x64" | "arm64") => z3Target("win32", arch)!.libraries!.map(library => library.name);
    // The Visual C++ runtime each z3.exe imports; the ARM64 one imports no vcruntime140_1.dll.
    expect(names("x64")).toStrictEqual(["msvcp140.dll", "vcruntime140.dll", "vcruntime140_1.dll"]);
    expect(names("arm64")).toStrictEqual(["msvcp140.dll", "vcruntime140.dll"]);
    expect(z3Target("win32", "ia32")).toBeUndefined();
    expect(z3Target("linux", "ia32")).toBeUndefined();
  });
  it("keeps the pinned runtime libraries beside a wheel's executable and verifies them on reuse", async () => {
    const { archive, target, binary } = fixture();
    // The fixture wheel holds one member, so the library is read from the same one.
    const library = { member: target.member!, name: "msvcp140.dll", size: binary.length, hash: hash(binary) };
    const windows: Z3Target = { ...target, executable: "z3.exe", libraries: [library] };
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-libraries-"));
    const fetcher = vi.fn<typeof fetch>(async () => new Response(new Uint8Array(archive)));
    try {
      const options = { target: windows, cache, key: "win32-x64", fetcher };
      for (const [changed, message] of [
        [{ ...library, hash: "0".repeat(64) }, "msvcp140.dll checksum"], [{ ...library, member: "other" }, "Missing Z3 msvcp140.dll"],
      ] as const) {
        await expect(prepareZ3({ ...options, target: { ...windows, libraries: [changed] } })).rejects.toThrow(message);
        expect(await readdir(cache)).toStrictEqual([]);
      }
      fetcher.mockClear();
      const path = (await prepareZ3(options))!;
      // The notices of the executable Chisel builds with Zig are not the official wheel's.
      expect((await readdir(dirname(path))).sort()).toStrictEqual(["Z3-SOURCE-NOTICES.txt", "msvcp140.dll", "z3.exe"]);
      expect(await prepareZ3(options)).toBe(path);
      expect(fetcher).toHaveBeenCalledTimes(1);
      await writeFile(join(dirname(path), "msvcp140.dll"), "modified");
      await expect(prepareZ3(options)).rejects.toThrow("Invalid Z3 cache");
      await rm(join(dirname(path), "msvcp140.dll"));
      await expect(prepareZ3(options)).rejects.toThrow("Invalid Z3 cache");
      expect(fetcher).toHaveBeenCalledTimes(1);
    } finally { await rm(cache, { recursive: true, force: true }); }
  });
  it("extracts only the pinned executable, refusing wrong archive or binary digests", () => {
    const { archive, target, binary } = fixture();
    expect(extractZ3(archive, target)).toStrictEqual(binary);
    expect(() => extractZ3(archive, { ...target, archiveHash: "0".repeat(64) })).toThrow("archive checksum");
    expect(() => extractZ3(archive, { ...target, binaryHash: "0".repeat(64) })).toThrow("executable checksum");
    expect(() => extractZ3(archive, { ...target, member: "other" })).toThrow("Missing Z3");
  });
  it("verifies and caches raw pinned executables without interpreting them as ZIP", async () => {
    const binary = Buffer.from("raw test executable");
    const target: Z3Target = { url: "https://example.invalid/z3.exe", archiveSize: binary.length, archiveHash: hash(binary),
      binarySize: binary.length, binaryHash: hash(binary), executable: "z3.exe" };
    expect(extractZ3(binary, target)).toStrictEqual(binary);
    expect(() => extractZ3(binary, { ...target, binaryHash: "0".repeat(64) })).toThrow("executable checksum");
    expect(() => extractZ3(binary, { ...target, archiveHash: "0".repeat(64) })).toThrow("archive checksum");
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-raw-"));
    try {
      const fetcher: typeof fetch = async () => new Response(new Uint8Array(binary));
      const path = (await prepareZ3({ target, cache, key: "fixture", fetcher }))!;
      expect(await readFile(path)).toStrictEqual(binary);
    } finally { await rm(cache, { recursive: true, force: true }); }
  });
  it("caches verified bytes, does not fetch twice, and rejects a modified cache", async () => {
    const { archive, target, binary } = fixture();
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-fixture-"));
    let downloads = 0;
    const fetcher: typeof fetch = async () => { downloads++; return new Response(new Uint8Array(archive)); };
    try {
      const options = { target, cache, key: "fixture", fetcher };
      const path = (await prepareZ3(options))!;
      expect(await readFile(path)).toStrictEqual(binary);
      expect(hash(await readFile(join(dirname(path), "Z3-SOURCE-NOTICES.txt")))).toBe("2c90791d4397261e25658fb2ad0bc7c98b292606e55f2cc816f431f38b224d3b");
      if (process.platform !== "win32") {
        expect((await stat(path)).mode & 0o111).toBe(0o111);
        await chmod(path, 0o600);
        await prepareZ3(options);
        const ready = await stat(path, { bigint: true });
        expect(ready.mode & 0o7777n).toBe(0o755n);
        await prepareZ3(options);
        expect((await stat(path, { bigint: true })).ctimeNs).toBe(ready.ctimeNs);
      }
      expect(await prepareZ3(options)).toBe(path);
      expect(downloads).toBe(1);
      await writeFile(path, "modified");
      await expect(prepareZ3(options)).rejects.toThrow("Invalid Z3 cache");
      expect(downloads).toBe(1);
    } finally { await rm(cache, { recursive: true, force: true }); }
  }, 15_000);
  it.each([
    ["darwin-x64", ["linux-x64", "linux-arm64"], "539dd7aed86e8a4f12cbdd0e6c50c189c7d74847e4fecc64ce2c6ee3a01da38b"],
    ["darwin-arm64", ["linux-x64", "linux-arm64"], "539dd7aed86e8a4f12cbdd0e6c50c189c7d74847e4fecc64ce2c6ee3a01da38b"],
    ["linux-arm64", ["linux-x64", "darwin-arm64"], "78e2af021af17b003d88dbf00ccb3ef6956989b2c9f55b92cfd0caa78dfdc158"],
    ["linux-x64", ["linux-arm64", "darwin-arm64"], "f3030847f290356a5d485d67f6ae693fb2b839a26939e676d5a9c9e838001731"],
  ] as const)("installs the %s runtime notice and repairs it offline without touching the CLI", async (targetKey, otherKeys, digest) => {
    const { target, binary, archive } = fixture();
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-unix-"));
    const mac = targetKey.startsWith("darwin");
    const noticeName = mac ? "z3-macos-libcxx-539dd7aed86e.txt" : `z3-${targetKey}-runtime-${digest.slice(0, 12)}.txt`;
    const fetcher = vi.fn<typeof fetch>(async () => new Response(new Uint8Array(archive)));
    try {
      const options = { target, cache, key: targetKey, fetcher };
      const path = (await prepareZ3(options))!;
      const notice = join(dirname(path), noticeName);
      const before = await stat(path);
      const bytes = await readFile(notice);
      expect(hash(bytes)).toBe(digest);
      await rm(notice);
      await Promise.all([prepareZ3(options), prepareZ3(options)]);
      expect(await readFile(notice)).toStrictEqual(bytes);
      expect((await stat(path)).ino).toBe(before.ino);
      expect(await readFile(path)).toStrictEqual(binary);
      await writeFile(notice, "corrupt");
      await expect(prepareZ3(options)).rejects.toThrow("Invalid Z3 source notice");
      expect(await readFile(notice, "utf8")).toBe("corrupt");
      expect(fetcher).toHaveBeenCalledTimes(1);
      for (const key of otherKeys) {
        const other = (await prepareZ3({ ...options, key }))!;
        expect(await readdir(dirname(other))).not.toContain(noticeName);
      }
    } finally { await rm(cache, { recursive: true, force: true }); }
  });
  it("migrates a verified legacy cache concurrently without download or clobber", async () => {
    const { target, binary } = fixture();
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-notices-"));
    const directory = join(cache, "5.5.0", "fixture");
    const path = join(directory, target.executable);
    const notice = join(directory, "Z3-SOURCE-NOTICES.txt");
    try {
      await mkdir(directory, { recursive: true });
      await writeFile(path, binary);
      const fetcher = vi.fn<typeof fetch>(async () => { throw new Error("unexpected download"); });
      const options = { target, cache, key: "fixture", fetcher };
      expect(await Promise.all([prepareZ3(options), prepareZ3(options)])).toStrictEqual([path, path]);
      expect(fetcher).not.toHaveBeenCalled();
      expect(hash(await readFile(notice))).toBe("2c90791d4397261e25658fb2ad0bc7c98b292606e55f2cc816f431f38b224d3b");
      expect(await readFile(path)).toStrictEqual(binary);
      expect((await readdir(directory)).sort()).toStrictEqual(["Z3-SOURCE-NOTICES.txt", target.executable].sort());
      await writeFile(notice, "corrupt");
      await expect(prepareZ3(options)).rejects.toThrow("Invalid Z3 source notice");
      expect(await readFile(notice, "utf8")).toBe("corrupt");
      await rm(notice);
      await writeFile(notice, await readFile(new URL("../licenses/z3-windows-source.txt", import.meta.url)));
      expect(await prepareZ3(options)).toBe(path);
      expect(await readFile(path)).toStrictEqual(binary);
      expect(fetcher).not.toHaveBeenCalled();
    } finally { await rm(cache, { recursive: true, force: true }); }
  });
  it("never clobbers a competing notice at the publication boundary", async () => {
    const { target, binary } = fixture();
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-notice-compete-"));
    const directory = join(cache, "5.5.0", "fixture");
    const path = join(directory, target.executable);
    const notice = join(directory, "Z3-SOURCE-NOTICES.txt");
    const actual = await vi.importActual<typeof import("node:fs/promises")>("node:fs/promises");
    const fetcher = vi.fn<typeof fetch>(async () => { throw new Error("unexpected download"); });
    try {
      await mkdir(directory, { recursive: true });
      await writeFile(path, binary);
      const competitor = Buffer.from("competing notice must remain byte-for-byte");
      vi.mocked(link).mockImplementationOnce(async (source, destination) => {
        expect(destination).toBe(notice);
        // The completed staging file contains the exact notice, but the
        // competing writer wins BEFORE the exclusive hard link.
        expect(hash(await readFile(source))).toBe("2c90791d4397261e25658fb2ad0bc7c98b292606e55f2cc816f431f38b224d3b");
        await writeFile(destination, competitor, { flag: "wx" });
        await actual.link(source, destination);
      });
      await expect(prepareZ3({ target, cache, key: "fixture", fetcher })).rejects.toThrow("Cannot migrate verified Z3 cache");
      expect(await readFile(notice)).toStrictEqual(competitor);
      expect(await readFile(path)).toStrictEqual(binary);
      expect((await readdir(directory)).sort()).toStrictEqual([target.executable, "Z3-SOURCE-NOTICES.txt"].sort());
      expect(fetcher).not.toHaveBeenCalled();
    } finally { await rm(cache, { recursive: true, force: true }); }
  });
  it("rejects an oversized sparse notice without opening it", async () => {
    const { target, binary } = fixture();
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-notice-size-"));
    const directory = join(cache, "5.5.0", "fixture");
    const notice = join(directory, "Z3-SOURCE-NOTICES.txt");
    try {
      await mkdir(directory, { recursive: true });
      await writeFile(join(directory, target.executable), binary);
      await writeFile(notice, "");
      await truncate(notice, 64 * 1024 * 1024);
      vi.mocked(open).mockClear();
      await expect(prepareZ3({ target, cache, key: "fixture" })).rejects.toThrow("Invalid Z3 source notice");
      expect(vi.mocked(open).mock.calls.some(([path]) => path === notice)).toBe(false);
      expect((await stat(notice)).size).toBe(64 * 1024 * 1024);
    } finally { await rm(cache, { recursive: true, force: true }); }
  });
  it.runIf(process.platform !== "win32")("refuses a symlink substituted between lstat and open", async () => {
    const { target, binary } = fixture();
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-notice-race-"));
    const directory = join(cache, "5.5.0", "fixture");
    const notice = join(directory, "Z3-SOURCE-NOTICES.txt");
    const sentinel = join(cache, "sentinel");
    const actual = await vi.importActual<typeof import("node:fs/promises")>("node:fs/promises");
    try {
      await mkdir(directory, { recursive: true });
      await writeFile(join(directory, target.executable), binary);
      const validNotice = await readFile(new URL("../licenses/z3-windows-source.txt", import.meta.url));
      await writeFile(notice, validNotice);
      await writeFile(sentinel, validNotice);
      vi.mocked(open).mockImplementationOnce(async (path, flags, mode) => {
        expect(path).toBe(notice);
        await rm(notice);
        await symlink(sentinel, notice);
        return actual.open(path, flags, mode);
      });
      await expect(prepareZ3({ target, cache, key: "fixture" })).rejects.toThrow("Invalid Z3 source notice");
      expect(await readFile(sentinel)).toStrictEqual(validNotice);
    } finally { await rm(cache, { recursive: true, force: true }); }
  });
  it.runIf(process.platform !== "win32" && process.getuid?.() !== 0)("fails closed on a read-only legacy cache and permits notice-only offline recovery", async () => {
    const { target, binary } = fixture();
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-readonly-"));
    const directory = join(cache, "5.5.0", "fixture");
    const path = join(directory, target.executable);
    const notice = join(directory, "Z3-SOURCE-NOTICES.txt");
    const fetcher = vi.fn<typeof fetch>(async () => { throw new Error("unexpected download"); });
    const options = { target, cache, key: "fixture", fetcher };
    try {
      await mkdir(directory, { recursive: true });
      await writeFile(path, binary);
      await chmod(directory, 0o500);
      await expect(prepareZ3(options)).rejects.toThrow(/Cannot migrate verified Z3 cache.*prepopulate/);
      expect(await readFile(path)).toStrictEqual(binary);
      expect(await readdir(directory)).toStrictEqual([target.executable]);
      await chmod(directory, 0o700);
      await writeFile(notice, await readFile(new URL("../licenses/z3-windows-source.txt", import.meta.url)));
      await chmod(directory, 0o500);
      expect(await prepareZ3(options)).toBe(path);
      expect(await readFile(path)).toStrictEqual(binary);
      expect(fetcher).not.toHaveBeenCalled();
    } finally {
      await chmod(directory, 0o700).catch(() => {});
      await rm(cache, { recursive: true, force: true });
    }
  });
  it.runIf(process.platform !== "win32")("rejects symlinked cache notices without touching the target", async () => {
    const { target, binary } = fixture();
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-notice-link-"));
    const directory = join(cache, "5.5.0", "fixture");
    const sentinel = join(cache, "sentinel");
    try {
      await mkdir(directory, { recursive: true });
      await writeFile(join(directory, target.executable), binary);
      const validNotice = await readFile(new URL("../licenses/z3-windows-source.txt", import.meta.url));
      expect(hash(validNotice)).toBe("2c90791d4397261e25658fb2ad0bc7c98b292606e55f2cc816f431f38b224d3b");
      await writeFile(sentinel, validNotice);
      await symlink(sentinel, join(directory, "Z3-SOURCE-NOTICES.txt"));
      await expect(prepareZ3({ target, cache, key: "fixture" })).rejects.toThrow("Invalid Z3 source notice");
      expect(await readFile(sentinel)).toStrictEqual(validNotice);
    } finally { await rm(cache, { recursive: true, force: true }); }
  });
  const windowsNotices = [
    "mingw-w64.txt", "z3.txt", "Z3-SOURCE-NOTICES.txt",
    "mingw-w64-widl.txt", "zig-0.15.2-z3-header-notices.txt", "zig-libcxx-ryu.txt", "zig-libcxx-unicode.txt",
    "zig-libcxx.txt", "zig-libcxxabi.txt", "zig-libunwind.txt", "zig-mingw-pthread.txt",
    "zig-mingw-stdarg.txt", "zig-windows-runtime.txt", "zig.txt",
  ] as const;
  async function expectedWindowsNotices() {
    return new Map(await Promise.all(windowsNotices.map(async name => [name,
      await readFile(new URL(`../licenses/${name === "Z3-SOURCE-NOTICES.txt" ? "z3-windows-source.txt" : name}`, import.meta.url)),
    ] as const)));
  }
  it("installs all Windows notice files and repairs missing notices offline without replacing the binary", async () => {
    const binary = Buffer.from("fixture executable");
    const target: Z3Target = { url: "https://example.invalid/z3.exe", archiveSize: binary.length, archiveHash: hash(binary),
      binarySize: binary.length, binaryHash: hash(binary), executable: "z3.exe" };
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-win-notices-"));
    try {
      const fetcher = vi.fn<typeof fetch>(async () => new Response(new Uint8Array(binary)));
      const options = { target, cache, key: "win32-x64", fetcher };
      const path = (await prepareZ3(options))!;
      const dir = dirname(path);
      const initial = await stat(path);
      const expected = await expectedWindowsNotices();
      expect((await readdir(dir)).sort()).toEqual([...windowsNotices, "z3.exe"].sort());
      for (const [name, bytes] of expected) {
        expect((await readFile(join(dir, name))).equals(bytes)).toBe(true);
        await rm(join(dir, name));
      }
      expect(await Promise.all([prepareZ3(options), prepareZ3(options)])).toEqual([path, path]);
      expect(fetcher).toHaveBeenCalledTimes(1);
      expect((await stat(path)).ino).toBe(initial.ino);
      expect(await readFile(path)).toEqual(binary);
      for (const [name, bytes] of expected) expect((await readFile(join(dir, name))).equals(bytes)).toBe(true);
      for (const [name, bytes] of expected) {
        const modified = Buffer.from(bytes);
        modified[0] = modified[0]! ^ 1;
        await writeFile(join(dir, name), modified);
        await expect(prepareZ3(options)).rejects.toThrow("Invalid Z3 source notice");
        expect((await readFile(join(dir, name))).equals(modified)).toBe(true);
        await writeFile(join(dir, name), bytes);
      }
      // A corrupt present notice must block migration before any missing file is restored.
      const first = windowsNotices[0], second = windowsNotices[1];
      await rm(join(dir, first));
      await writeFile(join(dir, second), "corrupt");
      await expect(prepareZ3(options)).rejects.toThrow("Invalid Z3 source notice");
      expect(await readdir(dir)).not.toContain(first);
      await writeFile(join(dir, second), expected.get(second)!);
      expect(await prepareZ3(options)).toBe(path);
      expect(await readFile(join(dir, first))).toEqual(expected.get(first));
      expect(fetcher).toHaveBeenCalledTimes(1);
    } finally { await rm(cache, { recursive: true, force: true }); }
  }, 15_000);
  it.runIf(process.platform !== "win32")("rejects a valid-byte symlink at every Windows notice path", async () => {
    const binary = Buffer.from("fixture executable");
    const target: Z3Target = { url: "https://example.invalid/z3.exe", archiveSize: binary.length, archiveHash: hash(binary),
      binarySize: binary.length, binaryHash: hash(binary), executable: "z3.exe" };
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-win-links-"));
    try {
      const fetcher = vi.fn<typeof fetch>(async () => new Response(new Uint8Array(binary)));
      const options = { target, cache, key: "win32-arm64", fetcher };
      const path = (await prepareZ3(options))!;
      for (const [name, bytes] of await expectedWindowsNotices()) {
        const notice = join(dirname(path), name);
        const outside = join(cache, "outside");
        await writeFile(outside, bytes);
        await rm(notice);
        await symlink(outside, notice);
        await expect(prepareZ3(options)).rejects.toThrow("Invalid Z3 source notice");
        expect((await readFile(outside)).equals(bytes)).toBe(true);
        await rm(notice);
        await writeFile(notice, bytes);
      }
      expect(fetcher).toHaveBeenCalledTimes(1);
      expect(await readFile(path)).toEqual(binary);
    } finally { await rm(cache, { recursive: true, force: true }); }
  }, 15_000);
  it("skips a directory masquerading as a PATH executable", async () => {
    const root = await mkdtemp(join(tmpdir(), "chisel-z3-path-"));
    const first = join(root, "first"), second = join(root, "second");
    const name = process.platform === "win32" ? "z3.exe" : "z3";
    try {
      await mkdir(join(first, name), { recursive: true });
      await mkdir(second);
      const binary = join(second, name);
      await writeFile(binary, "test", { mode: 0o755 });
      vi.stubEnv("CHISEL_Z3", undefined);
      vi.stubEnv("PATH", first + delimiter + second);
      expect(await localZ3()).toBe(binary);
    } finally { vi.unstubAllEnvs(); await rm(root, { recursive: true, force: true }); }
  });
  it("rejects an incomplete or oversized response before installing", async () => {
    const { archive, target } = fixture();
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-fixture-"));
    try {
      for (const bytes of [archive.subarray(0, 12), Buffer.concat([archive, archive])]) {
        const fetcher: typeof fetch = async () => new Response(new Uint8Array(bytes));
        await expect(prepareZ3({ target, cache, key: "fixture", fetcher })).rejects.toThrow(/Incomplete|exceeds/);
        expect(await readdir(cache)).toStrictEqual([]);
      }
    } finally { await rm(cache, { recursive: true, force: true }); }
  });
});
