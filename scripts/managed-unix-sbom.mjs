// Exact-byte observed SPDX for upstream managed Unix solvers. This does not
// claim original build provenance or completeness of static/inlined licenses.
import { createHash } from "node:crypto";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { isDeepStrictEqual } from "node:util";
import { assetURL, manyanVersion, nativeTarget, prepareNativeManyan } from "../src/manyan-download.ts";
import { prepareZ3, z3Target, z3Version } from "../src/z3-download.ts";

const hash = (bytes, algorithm = "sha256") => createHash(algorithm).update(bytes).digest("hex");
const platforms = ["linux", "darwin"];
const arches = ["x64", "arm64"];
const solvers = ["manyan", "z3"];
const scope = "Observed exact managed executable, verified upstream archive identity and declared dynamic loader imports. No original upstream build provenance, full static-link inventory, header attribution or redistribution clearance is asserted. OS libraries are external; their bytes are not included.";

function bounded(buf, offset, size) {
  if (!Number.isSafeInteger(offset) || !Number.isSafeInteger(size) || offset < 0 || size < 0 ||
      offset > buf.length || size > buf.length - offset) throw new Error("Truncated binary structure");
}
function U64(buf, offset) {
  bounded(buf, offset, 8);
  const result = Number(buf.readBigUInt64LE(offset));
  if (!Number.isSafeInteger(result)) throw new Error("Binary offset exceeds safe integer range");
  return result;
}
function cString(buf, offset, limit) {
  bounded(buf, offset, limit);
  const end = buf.indexOf(0, offset);
  if (end < offset || end >= offset + limit || end === offset) throw new Error("Invalid binary dependency name");
  const name = buf.subarray(offset, end).toString("ascii");
  if (!/^[ -~]+$/.test(name) || buf.subarray(offset, end).some(b => b > 0x7e)) throw new Error("Invalid binary dependency bytes");
  return name;
}
function sortedUnique(items) { return [...new Set(items)].sort(); }

function elfImports(buf, arch) {
  bounded(buf, 0, 64);
  if (!buf.subarray(0, 4).equals(Buffer.from([127, 69, 76, 70])) || buf[4] !== 2 || buf[5] !== 1 ||
      buf.readUInt16LE(18) !== ({ x64: 62, arm64: 183 })[arch] || ![2, 3].includes(buf.readUInt16LE(16))) {
    throw new Error("Unexpected ELF class, machine or executable type");
  }
  const start = U64(buf, 32), step = buf.readUInt16LE(54), count = buf.readUInt16LE(56);
  if (step !== 56 || !count || count === 0xffff) throw new Error("Unexpected ELF program header table");
  bounded(buf, start, step * count);
  const loads = [], dynamics = [], interpreters = [];
  for (let i = 0; i < count; i++) {
    const at = start + step * i, type = buf.readUInt32LE(at);
    // Only parse file-backed structures relevant to dynamic imports.
    if (![1, 2, 3].includes(type)) continue;
    const offset = U64(buf, at + 8), address = U64(buf, at + 16), size = U64(buf, at + 32);
    bounded(buf, offset, size);
    if (type === 1) loads.push({ offset, address, size });
    if (type === 2) dynamics.push({ offset, size });
    if (type === 3) interpreters.push(cString(buf, offset, size));
  }
  if (dynamics.length > 1 || interpreters.length > 1) throw new Error("Duplicate ELF dynamic/loader table");
  if (!dynamics.length) {
    if (interpreters.length) throw new Error("ELF interpreter without a dynamic segment");
    return { format: "ELF64", libraries: [], loaders: [] };
  }
  const { offset, size } = dynamics[0];
  if (size < 16 || size % 16 !== 0) throw new Error("Malformed ELF dynamic table");
  let stringTable, stringSize, ended = false;
  const needed = [];
  for (let at = offset; at < offset + size; at += 16) {
    const tag = buf.readBigInt64LE(at);
    if (tag === 0n) { ended = true; break; }
    if (tag === 1n) needed.push(U64(buf, at + 8));
    if (tag === 5n) {
      if (stringTable !== undefined) throw new Error("Duplicate ELF dynamic string table");
      stringTable = U64(buf, at + 8);
    }
    if (tag === 10n) {
      if (stringSize !== undefined) throw new Error("Duplicate ELF dynamic string table size");
      stringSize = U64(buf, at + 8);
    }
  }
  if (!ended) throw new Error("Unterminated ELF dynamic table");
  if (!needed.length) return { format: "ELF64", libraries: [], loaders: interpreters };
  if (stringTable === undefined || !stringSize) throw new Error("Missing ELF dynamic string table");
  const matching = loads.filter(p => stringTable >= p.address && stringTable - p.address <= p.size &&
    stringSize <= p.size - (stringTable - p.address));
  if (matching.length !== 1) throw new Error("Invalid or ambiguous ELF dynamic string table");
  const base = matching[0].offset + stringTable - matching[0].address;
  return { format: "ELF64", libraries: sortedUnique(needed.map(i => cString(buf, base + i, stringSize - i))), loaders: interpreters };
}

function machoImports(buf, arch) {
  bounded(buf, 0, 32);
  if (buf.readUInt32LE(0) !== 0xfeedfacf || buf.readUInt32LE(4) !== ({ x64: 0x01000007, arm64: 0x0100000c })[arch] ||
      buf.readUInt32LE(12) !== 2) throw new Error("Unexpected Mach-O architecture or executable type");
  const count = buf.readUInt32LE(16), size = buf.readUInt32LE(20);
  bounded(buf, 32, size);
  if (!count || count > size / 8) throw new Error("Invalid Mach-O load command count");
  const libraries = [], loaders = [];
  const dylib = new Set([0xc, 0x80000018, 0x8000001f, 0x20, 0x80000023]);
  let at = 32;
  for (let i = 0; i < count; i++) {
    if (at + 8 > 32 + size) throw new Error("Truncated Mach-O load command");
    const command = buf.readUInt32LE(at), length = buf.readUInt32LE(at + 4);
    if (length < 8 || length % 8 !== 0 || length > 32 + size - at) throw new Error("Invalid Mach-O load command size");
    if (dylib.has(command) || command === 0xe) {
      const minimum = command === 0xe ? 12 : 24;
      if (length < minimum) throw new Error("Truncated Mach-O library command");
      const name = buf.readUInt32LE(at + 8);
      if (name < minimum || name >= length) throw new Error("Invalid Mach-O library name offset");
      (command === 0xe ? loaders : libraries).push(cString(buf, at + name, length - name));
    }
    at += length;
  }
  if (at !== 32 + size || loaders.length > 1) throw new Error("Invalid Mach-O command table");
  return { format: "Mach-O64", libraries: sortedUnique(libraries), loaders };
}
export function imports(binary, platform, arch) {
  if (!platforms.includes(platform) || !arches.includes(arch)) throw new Error("Unsupported Unix target");
  return platform === "linux" ? elfImports(binary, arch) : machoImports(binary, arch);
}
function pkg(id, name, comment, checksum, version, url) {
  const result = { SPDXID: id, name, downloadLocation: url ?? "NOASSERTION", filesAnalyzed: false,
    licenseConcluded: "NOASSERTION", licenseDeclared: "NOASSERTION", copyrightText: "NOASSERTION", comment };
  if (checksum) result.checksums = [{ algorithm: "SHA256", checksumValue: checksum }];
  if (version) result.versionInfo = version;
  return result;
}
export function document(binary, info, commit, created) {
  const { solver, platform, arch, version, executable, archiveUrl, archiveSha256, archiveSize, binarySha256, binarySize, noticeSha256 } = info;
  if (!solvers.includes(solver) || !platforms.includes(platform) || !arches.includes(arch) ||
      !/^[a-f0-9]{40}$/.test(commit) || ![archiveSha256, binarySha256, noticeSha256].every(s => /^[a-f0-9]{64}$/.test(s)) ||
      !Number.isSafeInteger(archiveSize) || archiveSize < 1 || binary.length !== binarySize || hash(binary) !== binarySha256 ||
      executable !== solver || !archiveUrl.startsWith("https://")) throw new Error("Invalid or mismatched upstream observation");
  const observed = imports(binary, platform, arch);
  const root = pkg("SPDXRef-Solver", executable, scope, binarySha256, version);
  root.filesAnalyzed = true;
  root.packageVerificationCode = { packageVerificationCodeValue: hash(hash(binary, "sha1"), "sha1") };
  const archive = pkg("SPDXRef-Archive", new URL(archiveUrl).pathname.split("/").at(-1),
    "Checksum-pinned upstream archive verified by the Chisel downloader; archive is not redistributed by this workflow.", archiveSha256, version, archiveUrl);
  const packages = [root, archive];
  const relationships = [
    { spdxElementId: "SPDXRef-DOCUMENT", relationshipType: "DESCRIBES", relatedSpdxElement: root.SPDXID },
    { spdxElementId: root.SPDXID, relationshipType: "CONTAINS", relatedSpdxElement: "SPDXRef-Executable" },
    { spdxElementId: archive.SPDXID, relationshipType: "CONTAINS", relatedSpdxElement: root.SPDXID },
  ];
  for (const [kind, names] of [["library", observed.libraries], ["loader", observed.loaders]]) {
    for (const [index, name] of names.entries()) {
      const external = pkg(`SPDXRef-${kind}-${index}`, name, `External ${kind} named by the executable, not included as shipped bytes; exact installed version and license not asserted.`);
      packages.push(external);
      relationships.push({ spdxElementId: root.SPDXID, relationshipType: "DYNAMIC_LINK", relatedSpdxElement: external.SPDXID });
    }
  }
  return { spdxVersion: "SPDX-2.3", dataLicense: "CC0-1.0", SPDXID: "SPDXRef-DOCUMENT",
    name: `${solver} ${version} ${platform}-${arch} observed executable inventory`,
    documentNamespace: `https://github.com/toiroakr/chisel/spdx/upstream/${commit}/${solver}/${platform}-${arch}/${binarySha256}/${hash(created)}`,
    creationInfo: { created, creators: ["Tool: Chisel-managed-unix-sbom"] },
    documentDescribes: [root.SPDXID], packages, relationships,
    files: [{ SPDXID: "SPDXRef-Executable", fileName: "./" + executable,
      checksums: [{ algorithm: "SHA1", checksumValue: hash(binary, "sha1") }, { algorithm: "SHA256", checksumValue: binarySha256 }],
      licenseConcluded: "NOASSERTION", licenseInfoInFiles: ["NOASSERTION"], copyrightText: "NOASSERTION", fileTypes: ["BINARY"] }],
    comment: scope + " Observation: " + JSON.stringify({ ...info, ...observed }),
  };
}
// Invoke only on the JSON output of a successful policy-constrained gh
// attestation verify. Require the actual generated document, not just another
// signed statement for the same subject and predicate type.
export function verifyPredicate(results, expected, subjectSha) {
  if (!Array.isArray(results) || !/^[0-9a-f]{64}$/.test(subjectSha) || !results.some(item => {
    const statement = item?.verificationResult?.statement;
    return statement?.predicateType === "https://spdx.dev/Document/v2.3" &&
      Array.isArray(statement.subject) && statement.subject.some(subject => subject?.digest?.sha256 === subjectSha) &&
      isDeepStrictEqual(statement.predicate, expected);
  })) throw new Error("No verified statement contains the exact generated SPDX and subject SHA256");
}
async function main() {
  const [solver, platform, arch, commit, out, extra] = process.argv.slice(2);
  if (extra !== undefined || !solvers.includes(solver) || !platforms.includes(platform) || !arches.includes(arch) ||
      !/^[a-f0-9]{40}$/.test(commit ?? "") || !out) throw new Error("Usage: managed-unix-sbom.mjs manyan|z3 linux|darwin x64|arm64 commit output-directory");
  const cache = await mkdtemp(join(tmpdir(), "managed-unix-sbom-"));
  try {
    let path, notice, info;
    if (solver === "manyan") {
      if (manyanVersion !== "0.33.2") throw new Error("Review the new Manyan source/notice version first");
      const target = nativeTarget(platform, arch);
      if (!target || target.format !== "tar.gz" || target.executable !== "manyan") throw new Error("Expected pinned upstream Unix Manyan archive");
      path = await prepareNativeManyan({ target, cache, timeout: 120000 });
      notice = await readFile(join(dirname(path), "LICENSE"));
      if (hash(notice) !== target.files.LICENSE) throw new Error("Unexpected Manyan notice");
      info = { version: manyanVersion, executable: target.executable, archiveUrl: assetURL(target),
        archiveSha256: target.archiveHash, archiveSize: target.size, binarySha256: target.files.manyan };
    } else {
      if (z3Version !== "5.5.0") throw new Error("Review the new Z3 source/notice version first");
      const target = z3Target(platform, arch);
      if (!target || !target.member || target.executable !== "z3") throw new Error("Expected pinned upstream Unix Z3 wheel");
      path = await prepareZ3({ target, key: `${platform}-${arch}`, cache, signal: AbortSignal.timeout(120000) });
      notice = await readFile(new URL("../licenses/z3-windows-source.txt", import.meta.url));
      if (hash(notice) !== "2c90791d4397261e25658fb2ad0bc7c98b292606e55f2cc816f431f38b224d3b") throw new Error("Unexpected Z3 source notice");
      info = { version: z3Version, executable: target.executable, archiveUrl: target.url,
        archiveSha256: target.archiveHash, archiveSize: target.archiveSize, binarySha256: target.binaryHash, binarySize: target.binarySize };
    }
    if (!path) throw new Error("Managed executable missing");
    const binary = await readFile(path);
    const metadata = { solver, platform, arch, ...info, binarySize: info.binarySize ?? binary.length, noticeSha256: hash(notice) };
    const created = new Date().toISOString().replace(/\.\d{3}Z$/, "Z");
    const sbom = document(binary, metadata, commit, created);
    await mkdir(out, { recursive: false });
    await mkdir(join(out, "subject"));
    await writeFile(join(out, "subject", info.executable), binary, { flag: "wx", mode: 0o600 });
    await writeFile(join(out, "sbom.spdx.json"), JSON.stringify(sbom, null, 2) + "\n", { flag: "wx" });
    console.log(JSON.stringify({ ...metadata, imports: imports(binary, platform, arch) }));
  } finally { await rm(cache, { recursive: true, force: true }); }
}
if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) await main();
