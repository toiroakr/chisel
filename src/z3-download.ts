import { createHash } from "node:crypto";
import { constants } from "node:fs";
import { access, mkdir, mkdtemp, readFile, rename, rm, stat, writeFile } from "node:fs/promises";
import { homedir } from "node:os";
import { delimiter, dirname, join, resolve } from "node:path";
import { inflateRawSync } from "node:zlib";
import { cachedInstallation, ensureExecutableMode, ensureNotices, packagedNotices, reviewedNotices, type NoticePin } from "./native-notices.ts";
import manifest from "./z3-assets.json" with { type: "json" };
import noticeManifest from "./z3-notices.json" with { type: "json" };

export const z3Version = manifest.version;
export interface Z3Target {
  readonly url: string;
  readonly archiveSize: number;
  readonly archiveHash: string;
  readonly binarySize: number;
  readonly binaryHash: string;
  /** ZIP member for a wheel; omit for a pinned raw executable. */
  readonly member?: string;
  readonly executable: string;
}
export function z3Target(platform = process.platform, arch = process.arch): Z3Target | undefined {
  return (manifest.targets as Readonly<Record<string, Z3Target>>)[`${platform}-${arch}`];
}
export function z3Cache(): string {
  if (process.env.CHISEL_Z3_CACHE !== undefined) return resolve(process.env.CHISEL_Z3_CACHE);
  const base = process.platform === "win32" ? process.env.LOCALAPPDATA || join(homedir(), "AppData", "Local")
    : process.platform === "darwin" ? join(homedir(), "Library", "Caches")
    : process.env.XDG_CACHE_HOME || join(homedir(), ".cache");
  return resolve(base, "chisel", "z3");
}
const sha = (bytes: Uint8Array) => createHash("sha256").update(bytes).digest("hex");

const sourceNoticeName = "Z3-SOURCE-NOTICES.txt";
function noticePins(key: string): readonly NoticePin[] {
  if (z3Version !== noticeManifest.version) throw new Error("Z3 source notice version must be updated");
  if (key === "win32-x64" || key === "win32-arm64") return reviewedNotices("Z3 Windows", noticeManifest.windows);
  const pins = noticeManifest.windows.filter(pin => pin.cacheName === sourceNoticeName);
  if (key === "darwin-x64" || key === "darwin-arm64") {
    const libcxx = noticeManifest.windows.filter(pin => pin.cacheName === "zig-libcxx.txt")
      .map(pin => ({ ...pin, cacheName: "z3-macos-libcxx-539dd7aed86e.txt" }));
    return reviewedNotices("Z3 macOS", [...pins, ...libcxx]);
  }
  if (key === "linux-x64") return reviewedNotices("Z3 Linux x64", [...pins, {
    source: "licenses/z3-linux-x64-runtime.txt",
    cacheName: "z3-linux-x64-runtime-f3030847f290.txt",
    size: 80768,
    sha256: "f3030847f290356a5d485d67f6ae693fb2b839a26939e676d5a9c9e838001731",
  }]);
  if (key !== "linux-arm64") return reviewedNotices("Z3 Unix", pins);
  return reviewedNotices("Z3 Linux ARM64", [...pins, {
    source: "licenses/z3-linux-arm64-runtime.txt",
    cacheName: "z3-linux-arm64-runtime-78e2af021af1.txt",
    size: 77026,
    sha256: "78e2af021af17b003d88dbf00ccb3ef6956989b2c9f55b92cfd0caa78dfdc158",
  }]);
}

// Read a pinned raw executable or exactly one member of a digest-verified wheel.
// Never extract archive paths or other contents (in particular, no Python code).
export function extractZ3(archive: Buffer, target: Z3Target): Buffer {
  if (archive.length !== target.archiveSize || sha(archive) !== target.archiveHash) throw new Error("Z3 archive checksum mismatch");
  if (target.member === undefined) {
    if (archive.length !== target.binarySize || sha(archive) !== target.binaryHash) throw new Error("Z3 executable checksum mismatch");
    return archive;
  }
  // The pinned wheels use the ordinary ZIP format with no archive comment.
  const end = archive.length - 22;
  if (end < 0 || archive.readUInt32LE(end) !== 0x06054b50 ||
      archive.readUInt16LE(end + 4) !== 0 || archive.readUInt16LE(end + 6) !== 0 ||
      archive.readUInt16LE(end + 8) !== archive.readUInt16LE(end + 10) ||
      archive.readUInt16LE(end + 20) !== 0) throw new Error("Invalid Z3 ZIP directory");
  const start = archive.readUInt32LE(end + 16);
  if (start + archive.readUInt32LE(end + 12) !== end) throw new Error("Invalid Z3 ZIP directory size");
  let answer: Buffer | undefined;
  let at = start;
  for (let i = 0; i < archive.readUInt16LE(end + 10); i++) {
    if (at + 46 > end || archive.readUInt32LE(at) !== 0x02014b50) throw new Error("Invalid Z3 ZIP entry");
    const nameLength = archive.readUInt16LE(at + 28);
    const next = at + 46 + nameLength + archive.readUInt16LE(at + 30) + archive.readUInt16LE(at + 32);
    if (next > end) throw new Error("Invalid Z3 ZIP entry size");
    const name = archive.toString("utf8", at + 46, at + 46 + nameLength);
    if (name === target.member) {
      const method = archive.readUInt16LE(at + 10);
      const compressed = archive.readUInt32LE(at + 20);
      const size = archive.readUInt32LE(at + 24);
      const offset = archive.readUInt32LE(at + 42);
      if (answer !== undefined || archive.readUInt16LE(at + 8) & 1 || size !== target.binarySize ||
          offset + 30 > start || archive.readUInt32LE(offset) !== 0x04034b50 ||
          archive.readUInt16LE(offset + 8) !== method) throw new Error("Invalid Z3 binary entry");
      const localName = archive.readUInt16LE(offset + 26);
      const data = offset + 30 + localName + archive.readUInt16LE(offset + 28);
      if (data + compressed > start || archive.toString("utf8", offset + 30, offset + 30 + localName) !== name) throw new Error("Invalid Z3 ZIP data");
      const bytes = archive.subarray(data, data + compressed);
      answer = method === 0 ? bytes : method === 8 ? inflateRawSync(bytes, { maxOutputLength: target.binarySize }) : undefined;
      if (answer === undefined || answer.length !== target.binarySize || sha(answer) !== target.binaryHash) throw new Error("Z3 executable checksum mismatch");
    }
    at = next;
  }
  if (at !== end || answer === undefined) throw new Error("Missing Z3 executable");
  return answer;
}

function binaryPath(target: Z3Target, cache: string, key: string): string {
  return join(cache, z3Version, key, target.executable);
}
async function verified(path: string, target: Z3Target): Promise<boolean> {
  try {
    const info = await stat(path);
    if (!info.isFile() || info.size !== target.binarySize) return false;
    const contents = await readFile(path);
    return contents.length === target.binarySize && sha(contents) === target.binaryHash;
  } catch { return false; }
}
export async function prepareZ3(options: {
  target?: Z3Target; key?: string; cache?: string; fetcher?: typeof fetch; signal?: AbortSignal;
} = {}): Promise<string | undefined> {
  const target = options.target ?? z3Target();
  if (!target) return undefined;
  const cache = options.cache ?? z3Cache();
  const key = options.key ?? `${process.platform}-${process.arch}`;
  const binary = binaryPath(target, cache, key);
  const root = join(cache, z3Version);
  const directory = join(root, key);
  const pins = noticePins(key);
  options.signal?.throwIfAborted();
  if (await cachedInstallation("Z3", directory, () => verified(binary, target))) {
    await ensureNotices("Z3", directory, pins, options.signal);
    await ensureExecutableMode(binary); options.signal?.throwIfAborted(); return binary;
  }
  options.signal?.throwIfAborted();
  const notices = await packagedNotices("Z3", pins);
  options.signal?.throwIfAborted();
  const response = await (options.fetcher ?? fetch)(target.url, { signal: options.signal ?? AbortSignal.timeout(30000) });
  if (!response.ok || !response.body) {
    await response.body?.cancel().catch(() => {});
    throw new Error(`Z3 download: HTTP ${response.status}`);
  }
  const archive = Buffer.alloc(target.archiveSize);
  const reader = response.body.getReader();
  let length = 0;
  try {
    for (;;) {
      const { value, done } = await reader.read();
      if (done) break;
      if (length + value.length > archive.length) { await reader.cancel(); throw new Error("Z3 archive exceeds pinned size"); }
      archive.set(value, length);
      length += value.length;
    }
  } finally { reader.releaseLock(); }
  if (length !== archive.length) throw new Error("Incomplete Z3 archive download");
  const bytes = extractZ3(archive, target);
  options.signal?.throwIfAborted();
  await mkdir(root, { recursive: true, mode: 0o700 });
  options.signal?.throwIfAborted();
  const stage = await mkdtemp(join(root, ".stage-"));
  try {
    options.signal?.throwIfAborted();
    await writeFile(join(stage, target.executable), bytes, { mode: 0o755, signal: options.signal });
    for (const [name, notice] of notices) await writeFile(join(stage, name), notice, { mode: 0o644, signal: options.signal });
    options.signal?.throwIfAborted();
    try { await rename(stage, directory); }
    catch (error) {
      if (!await verified(binary, target)) throw new Error(`Invalid Z3 cache at ${directory}; remove it and retry`, { cause: error });
    }
    if (!await verified(binary, target)) throw new Error("Z3 cache failed verification");
    await ensureNotices("Z3", directory, pins, options.signal);
    await ensureExecutableMode(binary);
    options.signal?.throwIfAborted();
    return binary;
  } finally { await rm(stage, { recursive: true, force: true }); }
}

export async function localZ3(): Promise<string | undefined> {
  if (process.env.CHISEL_Z3 !== undefined) return process.env.CHISEL_Z3;
  for (const directory of process.env.PATH === undefined ? [] : process.env.PATH.split(delimiter)) {
    const candidate = resolve(directory || ".", process.platform === "win32" ? "z3.exe" : "z3");
    try {
      if (!(await stat(candidate)).isFile()) continue;
      await access(candidate, constants.X_OK);
      return candidate;
    } catch { /* try next */ }
  }
  const target = z3Target();
  if (target) {
    const binary = binaryPath(target, z3Cache(), `${process.platform}-${process.arch}`);
    if (await verified(binary, target)) {
      await ensureNotices("Z3", dirname(binary), noticePins(`${process.platform}-${process.arch}`));
      await ensureExecutableMode(binary); return binary;
    }
  }
  return undefined;
}
