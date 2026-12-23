import { createHash } from "node:crypto";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { deflateRawSync } from "node:zlib";
import { describe, expect, it } from "vitest";
import { extractZ3, prepareZ3, z3Target, type Z3Target } from "../src/z3-download.js";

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
  it("pins four Unix architectures without treating Windows CRT-dependent releases as standalone", () => {
    for (const os of ["linux", "darwin"]) for (const arch of ["x64", "arm64"]) expect(z3Target(os as NodeJS.Platform, arch as NodeJS.Architecture)?.archiveHash).toMatch(/^[a-f0-9]{64}$/);
    expect(z3Target("win32", "x64")).toBeUndefined();
    expect(z3Target("linux", "ia32")).toBeUndefined();
  });
  it("extracts only the pinned executable, refusing wrong archive or binary digests", () => {
    const { archive, target, binary } = fixture();
    expect(extractZ3(archive, target)).toStrictEqual(binary);
    expect(() => extractZ3(archive, { ...target, archiveHash: "0".repeat(64) })).toThrow("archive checksum");
    expect(() => extractZ3(archive, { ...target, binaryHash: "0".repeat(64) })).toThrow("executable checksum");
    expect(() => extractZ3(archive, { ...target, member: "other" })).toThrow("Missing Z3");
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
      expect(await prepareZ3(options)).toBe(path);
      expect(downloads).toBe(1);
      await writeFile(path, "modified");
      await expect(prepareZ3(options)).rejects.toThrow("Invalid Z3 cache");
    } finally { await rm(cache, { recursive: true, force: true }); }
  });
  it("rejects an incomplete or oversized response before installing", async () => {
    const { archive, target } = fixture();
    const cache = await mkdtemp(join(tmpdir(), "chisel-z3-fixture-"));
    try {
      for (const bytes of [archive.subarray(0, 12), Buffer.concat([archive, archive])]) {
        const fetcher: typeof fetch = async () => new Response(new Uint8Array(bytes));
        await expect(prepareZ3({ target, cache, key: "fixture", fetcher })).rejects.toThrow(/Incomplete|exceeds/);
      }
    } finally { await rm(cache, { recursive: true, force: true }); }
  });
});
