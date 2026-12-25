import { createHash } from "node:crypto";
import { mkdir, mkdtemp, readFile, rename, rm, writeFile } from "node:fs/promises";
import { homedir } from "node:os";
import { join, resolve } from "node:path";
import { gunzipSync } from "node:zlib";
import { cachedInstallation, ensureExecutableMode, ensureNotices, packagedNotices, reviewedNotices } from "./native-notices.ts";
import notices from "./manyan-notices.json" with { type: "json" };
import windowsManifest from "./manyan-windows.json" with { type: "json" };

export const manyanVersion = windowsManifest.version;
const licenseHash = "f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68";
const linuxRuntime = {
  source: "licenses/manyan-linux-runtime.txt",
  cacheName: "manyan-linux-runtime-c1066c94e46f.txt",
  size: 391125,
  sha256: "c1066c94e46fbdaef46a0d0f750f4b4816449a33271c1f3cc1ee8b2d3989146b",
};
interface Target {
  readonly suffix: string;
  readonly archiveHash: string;
  readonly size: number;
  readonly files: Readonly<Record<string, string>>;
  readonly executable: string;
  readonly format: "tar.gz" | "exe";
  readonly name?: string;
}
const unix = (suffix: string, archiveHash: string, size: number, binaryHash: string): Target => ({ suffix, archiveHash, size, files: { manyan: binaryHash, LICENSE: licenseHash }, executable: "manyan", format: "tar.gz" });
const windows = (arch: keyof typeof windowsManifest.targets): Target => {
  const target = windowsManifest.targets[arch];
  return { suffix: `windows-${arch}`, archiveHash: target.sha256, size: target.size, files: { "manyan.exe": target.sha256 }, executable: "manyan.exe", format: "exe", name: target.name };
};
const targets: Readonly<Record<string, Target>> = {
  "linux-arm64": unix("linux-arm64", "180da58b68b91313061467be95211468c0d2c5f07ed056a4ddf304913288a5ec", 1546492, "5aaa6d32dd86c6916a26f0a9da71dd5a747cb8d8c372e97def925f1fcdfaf919"),
  "linux-x64": unix("linux-x86_64", "52b306060818a04acf505bb1a74297f07b41c19c21767b0ad45bf1b6ca657c4b", 1527965, "0310912a81fabd7b0dadae2e8b5ab1773b10a2cb00cd1f0cb5494cfc2bcc5362"),
  "darwin-arm64": unix("macos-arm64", "c65f11a0cebd9aff3bc556c6f15623d21158442d345c88f8092f0bc7ced8da40", 855757, "732dbefcdc1b0d577aa6556d4cff7c1490f8548e71cf37f46c9791229b6bbe55"),
  "darwin-x64": unix("macos-x86_64", "1c0fcdc1c55c22abab393fcd5637c7956673fb589c1d53e09f874dbcf5eb3de4", 896758, "7206cdf10f74883725505f8c9292c0504fdf997039be003b0b09175834017ab0"),
  "win32-x64": windows("x64"),
  "win32-arm64": windows("arm64"),
};
export function nativeTarget(platform = process.platform, arch = process.arch): Target | undefined {
  return targets[`${platform}-${arch}`];
}
export function nativeCache(): string {
  if (process.env.CHISEL_MANYAN_CACHE !== undefined) return resolve(process.env.CHISEL_MANYAN_CACHE);
  const base = process.platform === "win32" ? process.env.LOCALAPPDATA || join(homedir(), "AppData", "Local")
    : process.platform === "darwin" ? join(homedir(), "Library", "Caches")
    : process.env.XDG_CACHE_HOME || join(homedir(), ".cache");
  return resolve(base, "chisel", "manyan");
}
const sha = (bytes: Uint8Array) => createHash("sha256").update(bytes).digest("hex");
function folder(target: Target): string { return `manyan-${manyanVersion}-${target.suffix}`; }
export function assetURL(target: Target): string {
  return target.format === "exe"
    ? `https://github.com/toiroakr/chisel/releases/download/${windowsManifest.releaseTag}/${target.name}`
    : `https://github.com/soasme/manyan/releases/download/v${manyanVersion}/${folder(target)}.${target.format}`;
}

// Only parse the regular members of an already digest-verified upstream tar.
// Never extract archive paths, symlinks, or arbitrary files onto disk.
function tarMembers(archive: Uint8Array, names: ReadonlySet<string>): Map<string, Uint8Array> {
  const tar = gunzipSync(archive);
  const result = new Map<string, Uint8Array>();
  const field = (at: number, length: number) => tar.subarray(at, at + length).toString("utf8").split("\0", 1)[0]!;
  for (let at = 0; at + 512 <= tar.length;) {
    const name = field(at, 100);
    if (name === "") break;
    const encoded = field(at + 124, 12).trim();
    const size = /^[0-7]+$/.test(encoded) ? Number.parseInt(encoded, 8) : NaN;
    if (!Number.isSafeInteger(size) || at + 512 + size > tar.length) throw new Error("Malformed Manyan tar archive");
    if (names.has(name)) {
      if (result.has(name) || (tar[at + 156] !== 0 && tar[at + 156] !== 48)) throw new Error("Invalid Manyan archive member");
      result.set(name, tar.subarray(at + 512, at + 512 + size));
    }
    at += 512 + Math.ceil(size / 512) * 512;
  }
  return result;
}

async function extract(target: Target, bytes: Uint8Array): Promise<Map<string, Uint8Array>> {
  if (bytes.length !== target.size || sha(bytes) !== target.archiveHash) throw new Error("Manyan release checksum mismatch");
  const names = new Set(Object.keys(target.files).map(file => `${folder(target)}/${file}`));
  if (target.format === "exe") return new Map([[target.executable, bytes]]);
  const contents = tarMembers(bytes, names);
  const result = new Map<string, Uint8Array>();
  for (const [file, digest] of Object.entries(target.files)) {
    const member = contents.get(`${folder(target)}/${file}`);
    if (member === undefined || sha(member) !== digest) throw new Error(`Manyan member checksum mismatch: ${file}`);
    result.set(file, member);
  }
  return result;
}

async function download(target: Target, fetcher: typeof fetch, timeout: number): Promise<Uint8Array> {
  const response = await fetcher(assetURL(target), { signal: AbortSignal.timeout(timeout) });
  if (!response.ok || response.body === null) {
    await response.body?.cancel().catch(() => {});
    throw new Error(`Manyan download: HTTP ${response.status}`);
  }
  const reader = response.body.getReader();
  const bytes = new Uint8Array(target.size);
  let length = 0;
  try {
    for (;;) {
      const { value, done } = await reader.read();
      if (done) break;
      if (length + value.length > bytes.length) { await reader.cancel(); throw new Error("Manyan release exceeds expected size"); }
      bytes.set(value, length); length += value.length;
    }
  } finally { reader.releaseLock(); }
  if (length !== bytes.length) throw new Error("Incomplete Manyan release download");
  return bytes;
}

async function valid(target: Target, directory: string): Promise<boolean> {
  for (const [name, digest] of Object.entries(target.files)) {
    try { if (sha(await readFile(join(directory, name))) !== digest) return false; }
    catch { return false; }
  }
  return true;
}

// Staging and a directory-level rename ensure concurrent consumers never see
// an executable without its verified accompanying files.
export async function prepareNativeManyan(options: { target?: Target; cache?: string; fetcher?: typeof fetch; timeout?: number } = {}): Promise<string | undefined> {
  const target = options.target ?? nativeTarget();
  if (target === undefined) return undefined;
  // Windows compiler rebuilds change the bytes without changing the upstream version.
  // Keep old verified installations usable by the older Chisel package.
  const root = resolve(options.cache ?? nativeCache(), target.format === "exe" ? windowsManifest.releaseTag : manyanVersion);
  const directory = join(root, target.suffix);
  const binary = join(directory, target.executable);
  const windows = target.format === "exe";
  if (windows && notices.releaseTag !== windowsManifest.releaseTag) throw new Error("Update the Manyan notice pins for this release");
  const pins = windows ? reviewedNotices("Manyan Windows", notices.windows)
    : target.suffix.startsWith("linux-") ? [linuxRuntime] : undefined;
  if (await cachedInstallation("Manyan", directory, () => valid(target, directory))) {
    if (pins) await ensureNotices("Manyan", directory, pins);
    await ensureExecutableMode(binary);
    return binary;
  }
  const files = await extract(target, await download(target, options.fetcher ?? fetch, options.timeout ?? 10000));
  if (pins) {
    for (const [name, content] of await packagedNotices("Manyan", pins)) files.set(name, content);
  }
  await mkdir(root, { recursive: true, mode: 0o700 });
  const stage = await mkdtemp(join(root, ".stage-"));
  try {
    for (const [name, content] of files) await writeFile(join(stage, name), content, { mode: name === target.executable ? 0o755 : 0o644 });
    try { await rename(stage, directory); }
    catch (error) {
      // Another process may have published the complete directory. Never
      // overwrite or execute an invalid cache; removing it allows recovery.
      if (!await valid(target, directory)) throw new Error(`Invalid Manyan cache at ${directory}; remove it and retry`, { cause: error });
    }
    if (!await valid(target, directory)) throw new Error("Manyan cache failed verification after extraction");
    if (pins) await ensureNotices("Manyan", directory, pins);
    await ensureExecutableMode(binary);
    return binary;
  } finally { await rm(stage, { recursive: true, force: true }); }
}
