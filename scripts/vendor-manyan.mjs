// Pin upstream release archives and extracted executables. No install hook or
// runtime network request is needed by consumers of the published package.
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { mkdir, mkdtemp, readFile, rm, writeFile, chmod } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

const version = '0.33.2';
const targets = {
  'linux-arm64': ['linux-arm64', '180da58b68b91313061467be95211468c0d2c5f07ed056a4ddf304913288a5ec', '5aaa6d32dd86c6916a26f0a9da71dd5a747cb8d8c372e97def925f1fcdfaf919'],
  'linux-x64': ['linux-x86_64', '52b306060818a04acf505bb1a74297f07b41c19c21767b0ad45bf1b6ca657c4b', '0310912a81fabd7b0dadae2e8b5ab1773b10a2cb00cd1f0cb5494cfc2bcc5362'],
  'darwin-arm64': ['macos-arm64', 'c65f11a0cebd9aff3bc556c6f15623d21158442d345c88f8092f0bc7ced8da40', '732dbefcdc1b0d577aa6556d4cff7c1490f8548e71cf37f46c9791229b6bbe55'],
  'darwin-x64': ['macos-x86_64', '1c0fcdc1c55c22abab393fcd5637c7956673fb589c1d53e09f874dbcf5eb3de4', '7206cdf10f74883725505f8c9292c0504fdf997039be003b0b09175834017ab0'],
};
const licenseHash = 'f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68';
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const destination = fileURLToPath(new URL('../dist/manyan-native/', import.meta.url));
const pkg = JSON.parse(await readFile(new URL('../package.json', import.meta.url), 'utf8'));
if (pkg.dependencies['@soasme/manyan'] !== version) throw new Error('Update the native Manyan manifest when changing the WASM version');
const selected = process.argv.includes('--all') ? Object.keys(targets) : [`${process.platform}-${process.arch}`].filter(key => Object.hasOwn(targets, key));
for (const key of selected) {
  const [suffix, archiveHash, binaryHash] = targets[key];
  const directory = join(destination, key);
  const binary = join(directory, 'manyan');
  const license = join(directory, 'LICENSE');
  const matches = async (path, expected) => hash(await readFile(path).catch(() => Buffer.alloc(0))) === expected;
  if (await matches(binary, binaryHash) && await matches(license, licenseHash)) { await chmod(binary, 0o755); continue; }
  const temp = await mkdtemp(join(tmpdir(), 'chisel-vendor-manyan-'));
  try {
    const name = `manyan-${version}-${suffix}`;
    const archive = join(temp, `${name}.tar.gz`);
    const response = await fetch(`https://github.com/soasme/manyan/releases/download/v${version}/${name}.tar.gz`, { signal: AbortSignal.timeout(120_000) });
    if (!response.ok) throw new Error(`Manyan release download: HTTP ${response.status}`);
    const bytes = Buffer.from(await response.arrayBuffer());
    if (hash(bytes) !== archiveHash) throw new Error(`Manyan archive checksum mismatch: ${name}`);
    await writeFile(archive, bytes);
    // Extract only the two pinned members, without writing archive paths.
    const extract = member => execFileSync('tar', ['-xOf', archive, `${name}/${member}`], { maxBuffer: 16 * 1024 * 1024 });
    const executable = extract('manyan');
    const notice = extract('LICENSE');
    if (hash(executable) !== binaryHash || hash(notice) !== licenseHash) throw new Error(`Manyan extracted file checksum mismatch: ${name}`);
    await mkdir(directory, { recursive: true });
    await writeFile(binary, executable, { mode: 0o755 });
    await chmod(binary, 0o755);
    await writeFile(license, notice);
    console.log(`Prepared Manyan ${version} (${key})`);
  } finally { await rm(temp, { recursive: true, force: true }); }
}
