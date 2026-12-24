import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { execFileSync } from "node:child_process";
import test from "node:test";
import { document, imports, verifyPredicate } from "./managed-unix-sbom.mjs";
const sha = bytes => createHash("sha256").update(bytes).digest("hex");
function macho(arch, names) {
  const commands = names.map(([type, name]) => {
    const payload = Buffer.from(name + "\0"), min = type === 0xe ? 12 : 24;
    const command = Buffer.alloc(Math.ceil((min + payload.length) / 8) * 8);
    command.writeUInt32LE(type, 0); command.writeUInt32LE(command.length, 4); command.writeUInt32LE(min, 8);
    payload.copy(command, min); return command;
  });
  const header = Buffer.alloc(32);
  header.writeUInt32LE(0xfeedfacf, 0); header.writeUInt32LE(arch === "x64" ? 0x01000007 : 0x0100000c, 4);
  header.writeUInt32LE(2, 12); header.writeUInt32LE(commands.length, 16);
  header.writeUInt32LE(commands.reduce((n, command) => n + command.length, 0), 20);
  return Buffer.concat([header, ...commands]);
}
test("real Linux executable import names match readelf; architecture/truncation rejected", async t => {
  if (process.platform !== "linux" || !["x64", "arm64"].includes(process.arch)) return t.skip("Linux host required");
  const binary = await readFile("/bin/true");
  const expected = [...execFileSync("readelf", ["-d", "/bin/true"], { encoding: "utf8" }).matchAll(/\(NEEDED\).*\[([^\]]+)\]/g)]
    .map(match => match[1]).sort();
  const headers = execFileSync("readelf", ["-lW", "/bin/true"], {
    encoding: "utf8", env: { ...process.env, LC_ALL: "C" },
  });
  const loaders = [...headers.matchAll(/\[Requesting program interpreter: ([^\]]+)\]/g)].map(m => m[1]);
  assert.equal(loaders.length, 1);
  assert.deepEqual(imports(binary, "linux", process.arch), { format: "ELF64", libraries: expected, loaders });
  assert.throws(() => imports(binary, "linux", process.arch === "x64" ? "arm64" : "x64"), /Unexpected ELF/);
  assert.throws(() => imports(binary.subarray(0, 100), "linux", process.arch), /Truncated/);
});
test("Mach-O x64 and ARM64 read normal, weak, reexport and loader names", () => {
  const names = [[0xc, "/usr/lib/libSystem.B.dylib"], [0x80000018, "/usr/lib/libc++.1.dylib"],
    [0x8000001f, "@rpath/example.dylib"], [0xe, "/usr/lib/dyld"]];
  for (const arch of ["x64", "arm64"]) {
    const binary = macho(arch, names);
    assert.deepEqual(imports(binary, "darwin", arch),
      { format: "Mach-O64", libraries: ["/usr/lib/libSystem.B.dylib", "/usr/lib/libc++.1.dylib", "@rpath/example.dylib"].sort(), loaders: ["/usr/lib/dyld"] });
    assert.throws(() => imports(binary.subarray(0, binary.length - 1), "darwin", arch), /Truncated/);
    const malformed = Buffer.from(binary); malformed.writeUInt32LE(4, 40);
    assert.throws(() => imports(malformed, "darwin", arch), /Invalid Mach-O library name/);
  }
});
test("SPDX links exact executable, archive identity and external OS dependencies without license claims", () => {
  const binary = macho("arm64", [[0xc, "/usr/lib/libSystem.B.dylib"], [0xe, "/usr/lib/dyld"]]);
  const info = { solver: "manyan", platform: "darwin", arch: "arm64", version: "0.33.2", executable: "manyan",
    archiveUrl: "https://example.invalid/upstream.tar.gz", archiveSha256: "a".repeat(64), archiveSize: 1000,
    binarySha256: sha(binary), binarySize: binary.length, noticeSha256: "b".repeat(64) };
  const result = document(binary, info, "c".repeat(40), "2026-12-24T00:00:00Z");
  assert.equal(result.spdxVersion, "SPDX-2.3");
  const observation = JSON.parse(result.comment.split(" Observation: ")[1]);
  assert.equal(observation.noticeSha256, info.noticeSha256);
  assert.equal(result.files.length, 1);
  assert.equal(result.files[0].licenseConcluded, "NOASSERTION");
  assert.deepEqual(result.files[0].licenseInfoInFiles, ["NOASSERTION"]);
  assert.equal(result.files[0].copyrightText, "NOASSERTION");
  assert.equal(result.files[0].checksums[1].checksumValue, sha(binary));
  assert.equal(result.packages.find(p => p.SPDXID === "SPDXRef-Archive").checksums[0].checksumValue, info.archiveSha256);
  assert.equal(result.packages.find(p => p.SPDXID === "SPDXRef-library-0").name, "/usr/lib/libSystem.B.dylib");
  assert.equal(result.packages.find(p => p.SPDXID === "SPDXRef-loader-0").name, "/usr/lib/dyld");
  assert.deepEqual(result.relationships.filter(r => r.relationshipType === "DYNAMIC_LINK"), [
    { spdxElementId: "SPDXRef-Solver", relationshipType: "DYNAMIC_LINK", relatedSpdxElement: "SPDXRef-library-0" },
    { spdxElementId: "SPDXRef-Solver", relationshipType: "DYNAMIC_LINK", relatedSpdxElement: "SPDXRef-loader-0" },
  ]);
  assert.ok(result.packages.every(p => p.licenseConcluded === "NOASSERTION"));
  assert.throws(() => document(binary, { ...info, binarySha256: "0".repeat(64) }, "c".repeat(40), "2026-12-24T00:00:00Z"), /mismatched/);
  const verification = [{ verificationResult: { statement: { predicateType: "https://spdx.dev/Document/v2.3", subject: [{ digest: { sha256: sha(binary) } }], predicate: result } } }];
  verifyPredicate(verification, result, sha(binary));
  const unversioned = structuredClone(verification);
  unversioned[0].verificationResult.statement.predicateType = "https://spdx.dev/Document";
  assert.throws(() => verifyPredicate(unversioned, result, sha(binary)), /exact generated SPDX/);
  assert.throws(() => verifyPredicate(verification, { ...result, comment: "changed" }, sha(binary)), /exact generated SPDX/);
  assert.throws(() => verifyPredicate(verification, result, "0".repeat(64)), /exact generated SPDX/);
});
