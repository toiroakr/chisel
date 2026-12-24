import { createHash } from "node:crypto";
import { constants } from "node:fs";
import { access, chmod, link, lstat, mkdir, mkdtemp, open, readFile, rename, rm, stat, writeFile } from "node:fs/promises";
import { homedir } from "node:os";
import { delimiter, dirname, join, resolve } from "node:path";
import { inflateRawSync } from "node:zlib";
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

// Windows candidates need all thirteen audited notices; upstream Unix wheels
// retain the existing source-notice migration. This does not enable a new
// managed target: z3-assets.json is unchanged until publication is verified.
interface NoticePin {
  readonly source: string;
  readonly cacheName: string;
  readonly size: number;
  readonly sha256: string;
}
const sourceNoticeName = "Z3-SOURCE-NOTICES.txt";
function noticePins(key: string): readonly NoticePin[] {
  if (z3Version !== noticeManifest.version) throw new Error("Z3 source notice version must be updated");
  const windows = key === "win32-x64" || key === "win32-arm64";
  return windows ? noticeManifest.windows : noticeManifest.windows.filter(pin => pin.cacheName === sourceNoticeName);
}
function missing(error: unknown): boolean {
  return typeof error === "object" && error !== null && "code" in error && error.code === "ENOENT";
}
async function checkedNotice(path: string | URL, pin: NoticePin): Promise<Buffer | undefined> {
  const invalid = (cause?: unknown) => new Error(`Invalid Z3 source notice at ${path}; stop Chisel and replace only this notice with the exact packaged ${pin.source} (SHA-256 ${pin.sha256}); keep the verified executable`, { cause });
  let before;
  try { before = await lstat(path, { bigint: true }); }
  catch (error) { if (missing(error)) return undefined; throw error; }
  const size = BigInt(pin.size);
  if (!before.isFile() || before.size !== size) throw invalid();
  // On Unix, do not follow a replacement symlink or block on a FIFO.
  // Windows pathname identity checks are a fallback, not a hostile-cache guarantee.
  let file;
  try { file = await open(path, constants.O_RDONLY | (constants.O_NOFOLLOW ?? 0) | (constants.O_NONBLOCK ?? 0)); }
  catch (error) { throw invalid(error); }
  try {
    const opened = await file.stat({ bigint: true });
    const same = (info: typeof opened) => info.isFile() && info.dev === opened.dev && info.ino === opened.ino &&
      info.size === size && info.mtimeNs === opened.mtimeNs;
    if (!same(before) || !same(opened)) throw invalid();
    const bytes = Buffer.alloc(pin.size + 1);
    let length = 0;
    while (length < bytes.length) {
      const { bytesRead } = await file.read(bytes, length, bytes.length - length, length);
      if (bytesRead === 0) break;
      length += bytesRead;
    }
    if (length !== pin.size || sha(bytes.subarray(0, length)) !== pin.sha256 ||
        !same(await file.stat({ bigint: true })) || !same(await lstat(path, { bigint: true }))) throw invalid();
    return bytes.subarray(0, length);
  } catch (error) { throw invalid(error); }
  finally { await file.close(); }
}
async function packagedNotices(pins: readonly NoticePin[]): Promise<ReadonlyMap<string, Buffer>> {
  const bytes = new Map<string, Buffer>();
  for (const pin of pins) {
    const path = new URL(`../${pin.source}`, import.meta.url);
    const notice = await checkedNotice(path, pin);
    if (!notice) throw new Error(`Missing Z3 packaged source notice: ${pin.source}`);
    bytes.set(pin.cacheName, notice);
  }
  return bytes;
}
async function ensureNotices(directory: string, pins: readonly NoticePin[], signal?: AbortSignal): Promise<void> {
  signal?.throwIfAborted();
  if (!(await lstat(directory)).isDirectory()) throw new Error("Invalid Z3 cache directory");
  // Validate every present notice before writing any missing one.
  const absent: NoticePin[] = [];
  for (const pin of pins) {
    if (!await checkedNotice(join(directory, pin.cacheName), pin)) absent.push(pin);
  }
  // For Windows, also validate the full packaged notice set even on cache hits.
  if (absent.length === 0 && pins.length === 1) return;
  const bytes = await packagedNotices(pins);
  if (absent.length === 0) return;
  signal?.throwIfAborted();
  let stage: string | undefined;
  try {
    stage = await mkdtemp(join(directory, ".notice-"));
    for (const pin of absent) {
      const temporary = join(stage, pin.cacheName);
      const path = join(directory, pin.cacheName);
      await writeFile(temporary, bytes.get(pin.cacheName)!, { mode: 0o644, signal });
      signal?.throwIfAborted();
      // Never overwrite a competing notice. A competing valid notice is fine;
      // a corrupt one must be fixed explicitly without changing the binary.
      try { await link(temporary, path); }
      catch (error) { if (!await checkedNotice(path, pin)) throw error; }
    }
    for (const pin of pins) {
      if (!await checkedNotice(join(directory, pin.cacheName), pin)) throw new Error("Z3 source notice failed verification");
    }
  } catch (error) {
    signal?.throwIfAborted();
    const recovery = absent.map(pin => `${pin.cacheName} from ${pin.source} (SHA-256 ${pin.sha256})`).join("; ");
    throw new Error(`Cannot migrate verified Z3 cache at ${directory}; a writable directory and hard-link support are required for automatic migration. Stop Chisel and prepopulate missing notices with the exact packaged files: ${recovery}. Or prepare on a writable hard-link-capable filesystem. Keep the verified executable.`, { cause: error });
  } finally { if (stage !== undefined) await rm(stage, { recursive: true, force: true }); }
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
  if (await verified(binary, target)) {
    await ensureNotices(directory, pins, options.signal);
    await chmod(binary, 0o755); options.signal?.throwIfAborted(); return binary;
  }
  options.signal?.throwIfAborted();
  const notices = await packagedNotices(pins);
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
    await ensureNotices(directory, pins, options.signal);
    await chmod(binary, 0o755);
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
      await ensureNotices(dirname(binary), noticePins(`${process.platform}-${process.arch}`));
      await chmod(binary, 0o755); return binary;
    }
  }
  return undefined;
}
