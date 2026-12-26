import { createHash } from "node:crypto";
import { constants } from "node:fs";
import { chmod, link, lstat, mkdtemp, open, readdir, rm, stat, writeFile } from "node:fs/promises";
import { join } from "node:path";

type Solver = "Z3" | "Manyan";
const sha = (bytes: Uint8Array) => createHash("sha256").update(bytes).digest("hex");
export interface NoticePin {
  readonly source: string;
  readonly cacheName: string;
  readonly size: number;
  readonly sha256: string;
}

// File hashes alone cannot detect a deleted row. Bind the reviewed, ordered
// [source, cacheName, size, sha256] tuples independently of the package JSON.
// Recompute these only after reviewing a release's source and notice changes.
const inventories = {
  "Manyan Windows": "83d64d7b9722c14285e54f7f00c832685b48f0dbbc8527e9aa604e36eccdc601",
  "Z3 Windows": "8a5f9f090c0c83996fe58636c9fe5b9ab866bf73274f582d5f7959642212e1a0",
  "Z3 macOS": "00a3678d4f19301f7a7f037f3975e7ed15708ad6208490a21d09abcdfa52c9bc",
  "Z3 Unix": "5dca28278a4292a2b7ca6f0327950801220e709fc7176bac33bbeba1a3952c91",
  "Z3 Linux x64": "7304bb8d2d9900f101e3f6586355a8f9b3723e4a5bc7b0a6fa6b69e89630c22f",
  "Z3 Linux ARM64": "c333ddaf0dcb5451b0961a690e87c9f97702bb1f5a6a20947d88d823b982e977",
};
export function reviewedNotices(target: keyof typeof inventories, pins: readonly NoticePin[]): readonly NoticePin[] {
  // Snapshot the selected rows before any asynchronous cache or network work.
  const rows = pins.map(({ source, cacheName, size, sha256 }) => [source, cacheName, size, sha256] as const);
  if (sha(Buffer.from(JSON.stringify(rows))) !== inventories[target]) {
    throw new Error(`Invalid ${target} notice inventory. Restore the matching Chisel package and notice files.`);
  }
  return rows.map(([source, cacheName, size, sha256]) => ({ source, cacheName, size, sha256 }));
}

function missing(error: unknown): boolean {
  return typeof error === "object" && error !== null && "code" in error && error.code === "ENOENT";
}

export async function cachedInstallation(
  solver: Solver, directory: string, verify: () => Promise<boolean>,
): Promise<boolean> {
  if (await verify()) return true;
  try {
    if ((await readdir(directory)).length === 0) return false;
  } catch (error) {
    if (missing(error)) return false;
    throw error;
  }
  // A concurrent installer may have published a complete directory since the first check.
  if (await verify()) return true;
  throw new Error(`Invalid ${solver} cache at ${directory}; remove it and retry`);
}

async function checkedNotice(solver: Solver, path: string | URL, pin: NoticePin): Promise<Buffer | undefined> {
  const invalid = (cause?: unknown) => new Error(`Invalid ${solver} source notice at ${path}; stop Chisel and replace only this notice with the exact packaged ${pin.source} (SHA-256 ${pin.sha256}); keep the verified executable`, { cause });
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
export async function packagedNotices(solver: Solver, pins: readonly NoticePin[]): Promise<ReadonlyMap<string, Buffer>> {
  const bytes = new Map<string, Buffer>();
  for (const pin of pins) {
    const path = new URL(`../${pin.source}`, import.meta.url);
    const notice = await checkedNotice(solver, path, pin);
    if (!notice) throw new Error(`Missing ${solver} packaged source notice: ${pin.source}`);
    bytes.set(pin.cacheName, notice);
  }
  return bytes;
}
export async function ensureNotices(solver: Solver, directory: string, pins: readonly NoticePin[], signal?: AbortSignal): Promise<void> {
  signal?.throwIfAborted();
  if (!(await lstat(directory)).isDirectory()) throw new Error(`Invalid ${solver} cache directory`);
  // Validate every present notice before writing any missing one.
  const absent: NoticePin[] = [];
  for (const pin of pins) {
    if (!await checkedNotice(solver, join(directory, pin.cacheName), pin)) absent.push(pin);
  }
  // For Windows, also validate the full packaged notice set even on cache hits.
  if (absent.length === 0 && pins.length === 1) return;
  const bytes = await packagedNotices(solver, pins);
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
      catch (error) { if (!await checkedNotice(solver, path, pin)) throw error; }
    }
    for (const pin of pins) {
      if (!await checkedNotice(solver, join(directory, pin.cacheName), pin)) throw new Error(`${solver} source notice failed verification`);
    }
  } catch (error) {
    signal?.throwIfAborted();
    const recovery = absent.map(pin => `${pin.cacheName} from ${pin.source} (SHA-256 ${pin.sha256})`).join("; ");
    throw new Error(`Cannot migrate verified ${solver} cache at ${directory}; a writable directory and hard-link support are required for automatic migration. Stop Chisel and prepopulate missing notices with the exact packaged files: ${recovery}. Or prepare on a writable hard-link-capable filesystem. Keep the verified executable.`, { cause: error });
  } finally { if (stage !== undefined) await rm(stage, { recursive: true, force: true }); }
}

export async function ensureExecutableMode(binary: string): Promise<void> {
  // Even chmod with the existing mode can invalidate a running advisory check's ctime snapshot.
  if (process.platform === "win32" || ((await stat(binary)).mode & 0o7777) !== 0o755) {
    await chmod(binary, 0o755);
  }
}
