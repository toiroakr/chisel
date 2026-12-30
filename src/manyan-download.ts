import { createHash } from "node:crypto";
import { mkdir, mkdtemp, readFile, rename, rm, writeFile } from "node:fs/promises";
import { homedir } from "node:os";
import { join, resolve } from "node:path";
import { gunzipSync } from "node:zlib";
import { cachedInstallation, ensureExecutableMode } from "./native-notices.ts";
import { wheelMember, type WheelMember } from "./wheel.ts";

export const manyanVersion = "0.38.2";
const licenseHash = "f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68";
interface Target {
  readonly version: string;
  readonly suffix: string;
  readonly url: string;
  readonly archiveHash: string;
  readonly size: number;
  readonly files: Readonly<Record<string, string>>;
  readonly executable: string;
  /** Where a wheel keeps each file; an upstream tar keeps them in one folder. */
  readonly members?: Readonly<Record<string, WheelMember>>;
}
const unix = (suffix: string, archiveHash: string, size: number, binaryHash: string, noticesHash: string): Target => ({
  version: manyanVersion, suffix,
  url: `https://github.com/soasme/manyan/releases/download/v${manyanVersion}/manyan-${manyanVersion}-${suffix}.tar.gz`,
  archiveHash, size, executable: "manyan",
  // The author's notices cover everything built into the executable.
  files: { manyan: binaryHash, LICENSE: licenseHash, "THIRD-PARTY-NOTICES": noticesHash },
});
// The official build needs Cygwin's library, which the wheel holds beside it together with
// the licences of everything built in. Both wheels hold the same x64 files; Windows on ARM64
// runs them in its x64 emulation.
const windowsMembers: Readonly<Record<string, WheelMember>> = {
  "manyan.exe": { member: "manyan-0.38.2.data/scripts/manyan.exe", size: 10000037, hash: "9072d6152317e86a366a8d37dcc6ef1c3e9d647331de46bc3ceb3c01d72e5711" },
  "cygwin1.dll": { member: "manyan-0.38.2.data/scripts/cygwin1.dll", size: 3246645, hash: "ed9d5379061e5de79c3375cc62246c2142ea1c97d94f4d16bfbea6fb1b7fc889" },
  "LICENSE": { member: "manyan-0.38.2.dist-info/licenses/LICENSE", size: 1063, hash: "f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68" },
  "THIRD-PARTY-NOTICES": { member: "manyan-0.38.2.dist-info/licenses/THIRD-PARTY-NOTICES", size: 60241, hash: "9ec8d24c4e9fbe39d920474f1c77f682a7c8b18f0be8943861e4dcc78bdf8bb5" },
};
const windows = (arch: string, path: string, archiveHash: string, size: number): Target => ({
  version: manyanVersion, suffix: `windows-${arch}`, url: `https://files.pythonhosted.org/packages/${path}`, archiveHash, size,
  files: Object.fromEntries(Object.entries(windowsMembers).map(([name, member]) => [name, member.hash])),
  executable: "manyan.exe", members: windowsMembers,
});
const targets: Readonly<Record<string, Target>> = {
  "linux-arm64": unix("linux-arm64", "35fb21a382ee3d0e3a56208ba68ef9e2125907725656a26e473b39f1eb0ab2d5", 5194184, "a4ea7232566bf8d7d4b05611d0390cedcc002798e3890bdd871ef222bfab92ea", "306dbc564c12fcf8df2f26d27667a92b49cb801711705d9ed3ac26336257eadd"),
  "linux-x64": unix("linux-x86_64", "30e54ac42c44fd5e4d3de292137f65dba187cdc7968530dd16d70b3e7ca50a2a", 4779123, "d811968135194b9203b40b84a9a34b6a66ce3ce068913b7f1daa46b6bfc065ed", "1943e9f8e46fe74601e880eaee1db663c5920e3e64ae949dda6591fc7829770b"),
  "darwin-arm64": unix("macos-arm64", "d17db37c1e14301d8b6a4db8ef46798b11818a6fa82ab488ac0fe4401b290b74", 4058469, "c336b3235786b4a75138e80ebea968465646cfba7159e572f1b03bd4422e2d51", "2d23f70d96b895465bdc01f162ccbac6097efdc495ded21c9a03e130c38371c7"),
  "darwin-x64": unix("macos-x86_64", "808f08a8e6a2cb37d419b30b2d9cf7078a4d4b38ce953610694a8fa17d5d61f4", 3874621, "ce0e10e0521e210859514dc1f6efff0a1fd0736cd7c865c20bc817d05ec50f61", "2d23f70d96b895465bdc01f162ccbac6097efdc495ded21c9a03e130c38371c7"),
  "win32-x64": windows("x64", "0b/7b/a548628591633900a68acc31ae8ce83c78478567a570cb44ba589e1bd55e/manyan-0.38.2-py3-none-win_amd64.whl", "edbd5ebf753ce75246edee4ddb180cd5e8fba8cf4ed0273efc4079f5e0d357c9", 5183928),
  "win32-arm64": windows("arm64", "00/92/ae1905070498d4d4cf5daa20e32962877efdf59bee97bc791862044031b9/manyan-0.38.2-py3-none-win_arm64.whl", "63a25c0687e5aa0848aaffb6fd29182e9eb1bbd016ebf9928ff8e03db14b850a", 5183930),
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
function folder(target: Target): string { return `manyan-${target.version}-${target.suffix}`; }
export function assetURL(target: Target): string { return target.url; }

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
  if (target.members) {
    const archive = Buffer.from(bytes.buffer, bytes.byteOffset, bytes.length);
    return new Map(Object.entries(target.members).map(([name, member]) => [name, wheelMember(archive, member, "Manyan", name)] as const));
  }
  const names = new Set(Object.keys(target.files).map(file => `${folder(target)}/${file}`));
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
  const root = resolve(options.cache ?? nativeCache(), target.version);
  const directory = join(root, target.suffix);
  const binary = join(directory, target.executable);
  if (await cachedInstallation("Manyan", directory, () => valid(target, directory))) {
    await ensureExecutableMode(binary);
    return binary;
  }
  const files = await extract(target, await download(target, options.fetcher ?? fetch, options.timeout ?? 30000));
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
    await ensureExecutableMode(binary);
    return binary;
  } finally { await rm(stage, { recursive: true, force: true }); }
}
