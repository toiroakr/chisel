import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdir, mkdtemp, readFile, rm, symlink, writeFile } from "node:fs/promises";
import { pathToFileURL } from "node:url";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { execFileSync } from "node:child_process";
import test from "node:test";
import { archiveComparison, document, elfRuntimeSymbols, imports, observationComment, observeNotices, readObservation, regenerateValidatedDocument, verifyPredicate } from "./managed-unix-sbom.mjs";
const sha = bytes => createHash("sha256").update(bytes).digest("hex");
const manyanNotices = {
  cachedNotice: "LICENSE",
  noticeSha256: "f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68",
  packagedNoticeSha256: { "licenses/manyan.txt": "f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68" },
};
const linuxManyanNotices = {
  ...manyanNotices,
  cachedRuntimeNotices: {
    "manyan-linux-runtime-946ca6a9b3bf.txt": "946ca6a9b3bf5bcd802d53df059385667d57baa5a0251091fc19cabf1f951902",
  },
  packagedNoticeSha256: {
    ...manyanNotices.packagedNoticeSha256,
    "licenses/manyan-linux-runtime.txt": "946ca6a9b3bf5bcd802d53df059385667d57baa5a0251091fc19cabf1f951902",
  },
};
test("each Unix solver checks real packaged and cached notice bytes against independent pins", async () => {
  for (const [solver, platform, expected, source, arch = "x64"] of [
    ["manyan", "darwin", manyanNotices, "manyan.txt"],
    ["manyan", "linux", linuxManyanNotices, "manyan.txt"],
    ["manyan", "linux", linuxManyanNotices, "manyan.txt", "arm64"],
  ]) {
    const dir = await mkdtemp(join(tmpdir(), "notice-fixture-"));
    try {
      const cache = join(dir, expected.cachedNotice);
      const original = await readFile(new URL("../licenses/" + source, import.meta.url));
      await writeFile(cache, original);
      const runtimeFiles = Object.keys(expected.cachedRuntimeNotices ?? {});
      for (const name of runtimeFiles) {
        await writeFile(join(dir, name), await readFile(new URL("../licenses/manyan-linux-runtime.txt", import.meta.url)));
      }
      assert.deepEqual(await observeNotices(solver, platform, arch, dir), expected);
      const base = pathToFileURL(dir + "/");
      await mkdir(join(dir, "licenses"));
      for (const name of Object.keys(expected.packagedNoticeSha256)) {
        await writeFile(join(dir, name), await readFile(new URL("../" + name, import.meta.url)));
      }
      for (const name of [expected.cachedNotice, ...runtimeFiles, ...Object.keys(expected.packagedNoticeSha256)]) {
        const path = join(dir, name), bytes = await readFile(path);
        const changed = Buffer.from(bytes);
        changed[0] ^= 1;
        await writeFile(path, changed);
        await assert.rejects(observeNotices(solver, platform, arch, dir, base), /cached or packaged notice/);
        await rm(path);
        await assert.rejects(observeNotices(solver, platform, arch, dir, base), { code: "ENOENT" });
        if (process.platform !== "win32") {
          await symlink(new URL("../licenses/" + source, import.meta.url), path);
          await assert.rejects(observeNotices(solver, platform, arch, dir, base), { code: "ELOOP" });
          await rm(path);
        }
        await writeFile(path, bytes);
      }
      // Coordinated cache + package replacement must still fail.
      await writeFile(cache, "same replacement");
      await writeFile(join(dir, "licenses", source), "same replacement");
      await assert.rejects(observeNotices(solver, platform, arch, dir, base), /cached or packaged notice/);
    } finally { await rm(dir, { recursive: true, force: true }); }
  }
});

function macho(arch, names, ordinal = 1) {
  const commands = names.map(([type, name]) => {
    const payload = Buffer.from(name + "\0"), min = type === 0xe ? 12 : 24;
    const command = Buffer.alloc(Math.ceil((min + payload.length) / 8) * 8);
    command.writeUInt32LE(type, 0); command.writeUInt32LE(command.length, 4); command.writeUInt32LE(min, 8);
    payload.copy(command, min); return command;
  });
  const symtab = Buffer.alloc(24), dysymtab = Buffer.alloc(80);
  commands.push(symtab, dysymtab);
  const header = Buffer.alloc(32);
  header.writeUInt32LE(0xfeedfacf, 0); header.writeUInt32LE(arch === "x64" ? 0x01000007 : 0x0100000c, 4);
  header.writeUInt32LE(2, 12); header.writeUInt32LE(commands.length, 16);
  header.writeUInt32LE(commands.reduce((n, command) => n + command.length, 0), 20);
  header.writeUInt32LE(0x80, 24);
  const offset = 32 + header.readUInt32LE(20);
  const strings = Buffer.from("\0___divti3\0");
  [2, 24, offset, 1, offset + 16, strings.length].forEach((value, i) => symtab.writeUInt32LE(value, i * 4));
  dysymtab.writeUInt32LE(0xb); dysymtab.writeUInt32LE(80, 4); dysymtab.writeUInt32LE(1, 28);
  const symbol = Buffer.alloc(16);
  symbol.writeUInt32LE(1); symbol[4] = 1; symbol[7] = ordinal;
  return Buffer.concat([header, ...commands, symbol, strings]);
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
      { format: "Mach-O64", libraries: ["/usr/lib/libSystem.B.dylib", "/usr/lib/libc++.1.dylib", "@rpath/example.dylib"].sort(),
        loaders: ["/usr/lib/dyld"], undefinedSymbols: [{ library: "/usr/lib/libSystem.B.dylib", name: "___divti3" }] });
    assert.throws(() => imports(binary.subarray(0, binary.length - 1), "darwin", arch), /Truncated/);
    const malformed = Buffer.from(binary); malformed.writeUInt32LE(4, 40);
    assert.throws(() => imports(malformed, "darwin", arch), /Invalid Mach-O library name/);
  }
});
test("Mach-O uses load order for two-level imports and rejects ambiguous or incomplete symbol evidence", () => {
  const names = [[0xc, "z.dylib"], [0xe, "/usr/lib/dyld"], [0xc, "a.dylib"]];
  const binary = macho("arm64", names, 2);
  const read = buf => imports(buf, "darwin", "arm64");
  assert.deepEqual(read(binary).undefinedSymbols, [{ library: "a.dylib", name: "___divti3" }]);
  const symbol = 32 + binary.readUInt32LE(20), symtab = symbol - 104, dysymtab = symbol - 80;
  for (const [offset, value] of [
    [24, 0], [24, 0x180], [symtab, 0], [dysymtab, 0], [symtab + 8, 4], [symtab + 16, symbol],
    [dysymtab + 24, 1], [dysymtab + 28, 0], [symbol, 100], [symbol + 4, 0x0200000f], [symbol + 8, 1],
  ]) {
    const altered = Buffer.from(binary);
    altered.writeUInt32LE(value, offset);
    assert.throws(() => read(altered));
  }
  for (const ordinal of [0, 3, 254, 255]) assert.throws(() => read(macho("arm64", names, ordinal)));
  const duplicate = Buffer.concat([binary.subarray(0, symbol + 16), binary.subarray(symbol)]);
  duplicate.writeUInt32LE(2, symtab + 12);
  duplicate.writeUInt32LE(symbol + 32, symtab + 16);
  duplicate.writeUInt32LE(2, dysymtab + 28);
  assert.throws(() => read(duplicate), /Duplicate Mach-O import/);
  duplicate.writeUInt32LE(1, dysymtab + 24);
  duplicate.writeUInt32LE(1, dysymtab + 28);
  assert.throws(() => read(duplicate), /outside declared range/);
});
function manyanMachO(arch = "arm64") {
  const base = macho(arch, [[0xc, "/usr/lib/libSystem.B.dylib"], [0xe, "/usr/lib/dyld"]]);
  const commands = base.subarray(32, 32 + base.readUInt32LE(20) - 104);
  const header = base.subarray(0, 32);
  const placeholder = Buffer.alloc(72);
  placeholder.writeUInt32LE(0x19);
  placeholder.writeUInt32LE(72, 4);
  const got = Buffer.alloc(152), lazy = Buffer.alloc(152), dyld = Buffer.alloc(48);
  const symtab = Buffer.alloc(24), dysymtab = Buffer.alloc(80);
  const end = 32 + commands.length + 2 * placeholder.length + got.length + lazy.length + 48 + 104;
  header.writeUInt32LE(9, 16);
  header.writeUInt32LE(end - 32, 20);
  function segment(buf, name, section, type, offset, first) {
    buf.writeUInt32LE(0x19); buf.writeUInt32LE(buf.length, 4);
    buf.write(name, 8);
    const address = 0x100000000 + offset;
    buf.writeBigUInt64LE(BigInt(address), 24); buf.writeUInt32LE(8, 32);
    buf.writeUInt32LE(offset, 40); buf.writeUInt32LE(8, 48);
    buf.writeUInt32LE(1, 64);
    buf.write(section, 72); buf.write(name, 88);
    buf.writeBigUInt64LE(BigInt(address), 104); buf.writeUInt32LE(8, 112);
    buf.writeUInt32LE(offset, 120); buf.writeUInt32LE(type, 136); buf.writeUInt32LE(first, 140);
  }
  segment(got, "__DATA_CONST", "__got", 6, end, 1);
  segment(lazy, "__DATA", "__la_symbol_ptr", 7, end + 8, 2);
  const bind = Buffer.from("\x11@_data\0\x51\x72\0\x90\0\0\0\0", "latin1");
  const delayed = Buffer.from("\x73\0\x11@___divti3\0\x90\0", "latin1");
  const data = end + 16, symbols = data + bind.length + delayed.length;
  dyld.writeUInt32LE(0x80000022); dyld.writeUInt32LE(48, 4);
  dyld.writeUInt32LE(data, 16); dyld.writeUInt32LE(bind.length, 20);
  dyld.writeUInt32LE(data + bind.length, 32); dyld.writeUInt32LE(delayed.length, 36);
  const strings = Buffer.from("\0___divti3\0_data\0");
  [2, 24, symbols, 2, symbols + 44, strings.length].forEach((v, i) => symtab.writeUInt32LE(v, i * 4));
  dysymtab.writeUInt32LE(0xb); dysymtab.writeUInt32LE(80, 4); dysymtab.writeUInt32LE(2, 28);
  dysymtab.writeUInt32LE(symbols + 32, 56); dysymtab.writeUInt32LE(3, 60);
  const entries = Buffer.alloc(44);
  entries.writeUInt32LE(1); entries.writeUInt32LE(11, 16);
  entries[4] = entries[7] = entries[20] = entries[23] = 1;
  entries.writeUInt32LE(1, 36);
  return Buffer.concat([header, commands, placeholder, placeholder, got, lazy, dyld, symtab, dysymtab,
    Buffer.alloc(16), bind, delayed, entries, strings]);
}

test("Manyan Mach-O binds both pointer sections to distinct undefined symbols", () => {
  for (const arch of ["arm64", "x64"]) {
    const binary = manyanMachO(arch);
    const end = binary.readUInt32LE(20) + 32;
    const row = (offset, name) => sha(Buffer.from(`0x${(0x100000000 + end + offset).toString(16)} ${name}\n`));
    assert.deepEqual(imports(binary, "darwin", arch).pointerBindings, {
      nonLazy: { count: 1, sha256: row(0, "_data") },
      lazy: { count: 1, sha256: row(8, "___divti3") },
    });
  }
});

test("Mach-O rejects disagreement between pointer slots, indirect symbols and dyld streams", () => {
  const original = manyanMachO();
  const data = 32 + original.readUInt32LE(20) + 16;
  const dyld = data - 16 - 104 - 48;
  const lazy = dyld - 152;
  const changes = {
    bindOffset: dyld + 16, weakBindings: dyld + 24, lazyLength: dyld + 36,
    sectionType: lazy + 136, firstIndirect: lazy + 140, address: lazy + 104,
    ordinal: data, symbol: data + 2, segment: data + 9, offset: data + 10, padding: data + 15,
    lazySegment: data + 16, lazyOffset: data + 17, lazyOrdinal: data + 18, lazySymbol: data + 20,
    lazyBind: data + 30, indirectIndex: data + 32 + 36,
  };
  for (const [field, at] of Object.entries(changes)) {
    const binary = Buffer.from(original);
    binary[at] ^= 1;
    assert.throws(() => imports(binary, "darwin", "arm64"), /Manyan/, field);
  }
});

test("SPDX links exact executable, archive identity and external OS dependencies without license claims", () => {
  const binary = manyanMachO();
  const info = { solver: "manyan", platform: "darwin", arch: "arm64", version: "0.33.2", executable: "manyan",
    archiveUrl: "https://example.invalid/upstream.tar.gz", archiveSha256: "a".repeat(64), archiveSize: 1000,
    binarySha256: sha(binary), binarySize: binary.length, ...manyanNotices };
  const result = document(binary, info, "c".repeat(40), "2026-12-24T00:00:00Z");
  assert.equal(result.spdxVersion, "SPDX-2.3");
  const observation = JSON.parse(result.comment.split(" Observation: ")[1]);
  assert.equal(observation.noticeSha256, info.noticeSha256);
  assert.deepEqual(observation.undefinedSymbols, [
    { library: "/usr/lib/libSystem.B.dylib", name: "___divti3" },
    { library: "/usr/lib/libSystem.B.dylib", name: "_data" },
  ]);
  assert.equal(observation.pointerBindings.lazy.count, 1);
  const bare = macho("arm64", [[0xc, "/usr/lib/libSystem.B.dylib"]]);
  assert.throws(() => document(bare, { ...info, binarySize: bare.length, binarySha256: sha(bare) },
    "c".repeat(40), "2026-12-24T00:00:00Z"), /Missing Manyan pointer/);
  const changed = { ...result, comment: result.comment.replace("___divti3", "___modti3") };
  assert.throws(() => regenerateValidatedDocument(binary, info, "c".repeat(40), changed), /differs/);
  assert.throws(() => document(binary, { ...info, ...linuxManyanNotices }, "c".repeat(40), "2026-12-24T00:00:00Z"), /cached or packaged notice/);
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
  assert.deepEqual(regenerateValidatedDocument(binary, info, "c".repeat(40), result), result);
  const altered = structuredClone(result);
  altered.packages[0].licenseConcluded = "MIT";
  assert.throws(() => regenerateValidatedDocument(binary, info, "c".repeat(40), altered), /differs/);
  const forged = structuredClone(result);
  forged.creationInfo.created = "2026-02-31T00:00:00Z";
  assert.throws(() => regenerateValidatedDocument(binary, info, "c".repeat(40), forged), /timestamp/);
  assert.throws(() => regenerateValidatedDocument(binary, info, "d".repeat(40), result), /differs/);
  assert.throws(() => regenerateValidatedDocument(binary, {...info, noticeSha256: "e".repeat(64)}, "c".repeat(40), result), /cached or packaged notice/);
  assert.throws(() => document(binary, { ...info, binarySha256: "0".repeat(64) }, "c".repeat(40), "2026-12-24T00:00:00Z"), /mismatched/);
  const verification = [{ verificationResult: { statement: {
    _type: "https://in-toto.io/Statement/v1", predicateType: "https://spdx.dev/Document/v2.3",
    subject: [{ name: "manyan", digest: { sha256: sha(binary) } }], predicate: result,
  } } }];
  verifyPredicate(verification, result, sha(binary), "manyan");
  assert.throws(() => verifyPredicate(verification, { ...result, comment: "changed" }, sha(binary), "manyan"), /exact generated SPDX/);
  assert.throws(() => verifyPredicate(verification, result, "0".repeat(64), "manyan"), /exact generated SPDX/);

});

test("each Unix SPDX attestation has exactly one correctly named subject", () => {
  // Independent literal statement fixtures, not values copied from the verifier.
  const digest = "0123456789abcdef".repeat(4);
  for (const solver of ["manyan"]) {
    const expected = { spdxVersion: "SPDX-2.3", name: solver + " observed executable inventory" };
    const statement = {
      _type: "https://in-toto.io/Statement/v1", predicateType: "https://spdx.dev/Document/v2.3",
      subject: [{ name: solver, digest: { sha256: digest } }], predicate: expected,
    };
    const result = [{ verificationResult: { statement } }];
    verifyPredicate(result, expected, digest, solver);
    for (const mutate of [
      s => s.subject.push({ name: "other", digest: { sha256: "f".repeat(64) } }),
      s => s.subject.push(structuredClone(s.subject[0])),
      s => s.subject[0].name = "other",
      s => delete s.subject[0].name,
      s => s.subject[0].name = "./" + solver,
      s => s.subject[0].digest.sha512 = "f".repeat(128),
      s => s.subject[0].digest.sha256 = "f".repeat(64),
      s => s.subject = [],
      s => s._type = "https://in-toto.io/Statement/v0.1",
      s => delete s._type,
      s => s.predicateType = "https://spdx.dev/Document",
      s => s.predicate = { ...s.predicate, name: "changed" },
    ]) {
      const altered = structuredClone(result);
      mutate(altered[0].verificationResult.statement);
      assert.throws(() => verifyPredicate(altered, expected, digest, solver), /exact generated SPDX/);
    }
    assert.throws(() => verifyPredicate(result, expected, digest), /exact generated SPDX/);
    assert.throws(() => verifyPredicate(result, expected, digest, "unrelated"), /exact generated SPDX/);
    const wrongVersion = { spdxVersion: "SPDX-2.2" };
    assert.throws(() => verifyPredicate([{ verificationResult: { statement: { ...statement, predicate: wrongVersion } } }], wrongVersion, digest, solver), /exact generated SPDX/);
  }
});

// Minimal ELF64 section table: null, section-name strings, code, compiler
// comment, symtab, symbol strings. The function occupies real file bytes in
// SHF_ALLOC|SHF_EXECINSTR section. This fixture is independent of the real
// hashes/size pins and checks the evidence parser, not just its output shape.
function staticElf(arch) {
  const b = Buffer.alloc(1024);
  Buffer.from([127, 69, 76, 70, 2, 1]).copy(b);
  b.writeUInt16LE(2, 16); b.writeUInt16LE(arch === "x64" ? 62 : 183, 18);
  b.writeBigUInt64LE(64n, 32); b.writeBigUInt64LE(512n, 40);
  b.writeUInt16LE(56, 54); b.writeUInt16LE(1, 56);
  b.writeUInt16LE(64, 58); b.writeUInt16LE(6, 60); b.writeUInt16LE(1, 62);
  const names = Buffer.from("\0.shstrtab\0.text\0.comment\0.symtab\0.strtab\0");
  const symbols = Buffer.from("\0__libc_malloc\0_Unwind_Resume\0");
  const compiler = Buffer.from("reviewed compiler\0");
  names.copy(b, 128); symbols.copy(b, 192); compiler.copy(b, 240);
  b.fill(0x90, 272, 288);
  // One load segment, no dynamic or interpreter segment.
  b.writeUInt32LE(1, 64); b.writeUInt32LE(5, 68); b.writeBigUInt64LE(272n, 72);
  b.writeBigUInt64LE(0x400000n, 80); b.writeBigUInt64LE(16n, 96); b.writeBigUInt64LE(16n, 104);
  function section(i, name, type, offset, size, flags = 0, address = 0, link = 0, entry = 0) {
    const at = 512 + i * 64;
    b.writeUInt32LE(names.indexOf(name), at); b.writeUInt32LE(type, at + 4);
    b.writeBigUInt64LE(BigInt(flags), at + 8); b.writeBigUInt64LE(BigInt(address), at + 16);
    b.writeBigUInt64LE(BigInt(offset), at + 24); b.writeBigUInt64LE(BigInt(size), at + 32);
    b.writeUInt32LE(link, at + 40); b.writeBigUInt64LE(BigInt(entry), at + 56);
  }
  section(1, ".shstrtab", 3, 128, names.length);
  section(2, ".text", 1, 272, 16, 6, 0x400000);
  section(3, ".comment", 1, 240, compiler.length);
  section(4, ".symtab", 2, 320, 72, 0, 0, 5, 24);
  section(5, ".strtab", 3, 192, symbols.length);
  function symbol(at, name, offset, size) {
    b.writeUInt32LE(symbols.indexOf(name), at); b[at + 4] = 0x12; b.writeUInt16LE(2, at + 6);
    b.writeBigUInt64LE(BigInt(0x400000 + offset), at + 8); b.writeBigUInt64LE(BigInt(size), at + 16);
  }
  symbol(344, "__libc_malloc", 0, 7); symbol(368, "_Unwind_Resume", 7, 9);
  return b;
}
test("Linux runtime functions require executable file bytes at the declared virtual address", () => {
  for (const arch of ["arm64", "x64"]) {
    const binary = staticElf(arch);
    const names = ["__libc_malloc", "_Unwind_Resume"];
    for (const mutate of [
      b => {
        b.copy(b, 400, 128, 172);
        b.writeBigUInt64LE(400n, 512 + 64 + 24);
        b.writeUInt16LE(2, 56);
        b.copy(b, 120, 64, 120);
        b.writeBigUInt64LE(0x400001n, 136);
        b.writeBigUInt64LE(1n, 152);
        b.writeBigUInt64LE(1n, 160);
      },
      b => b.writeUInt32LE(4, 68),
      b => b.writeBigUInt64LE(273n, 72),
      b => b.writeBigUInt64LE(15n, 96),
      b => b.writeBigUInt64LE(15n, 104),
      b => b.writeUInt16LE(0, 350),
      b => b.writeBigUInt64LE(0n, 360),
    ]) {
      const changed = Buffer.from(binary);
      mutate(changed);
      assert.throws(() => elfRuntimeSymbols(changed, arch, names), /Missing defined|load segment/);
    }
  }
});

test("static evidence requires defined nonempty functions inside file-backed executable sections", () => {
  const names = ["__libc_malloc", "_Unwind_Resume"];
  for (const arch of ["x64", "arm64"]) {
    const binary = staticElf(arch);
    assert.deepEqual(elfRuntimeSymbols(binary, arch, names), {
      compiler: "reviewed compiler", functions: [{ name: "__libc_malloc", size: 7 }, { name: "_Unwind_Resume", size: 9 }],
    });
    for (const mutate of [
      b => b.writeUInt16LE(0, 350), // undefined despite name in string table
      b => b.writeBigUInt64LE(0n, 360), // zero-size symbol
      b => b.writeBigUInt64LE(0x400010n, 352), // outside code
      b => b.writeBigUInt64LE(2n, 648), // allocated, not executable
      b => b[348] = 0x11, // object, not function
      b => b.writeUInt32LE(b.readUInt32LE(344), 368), // ambiguous symbol
    ]) {
      const changed = Buffer.from(binary); mutate(changed);
      assert.throws(() => elfRuntimeSymbols(changed, arch, names), /Missing defined|Ambiguous/);
    }
    assert.throws(() => elfRuntimeSymbols(binary.subarray(0, 800), arch, names), /Truncated/);
    const emptyDynamic = Buffer.from(binary);
    emptyDynamic.writeUInt32LE(2, 64);
    emptyDynamic.writeBigUInt64LE(288n, 72); // valid, empty DT_NULL table
    assert.throws(() => elfRuntimeSymbols(emptyDynamic, arch, names), /Expected static ELF/);
    // An otherwise self-consistent unreviewed new binary cannot acquire the
    // historical upstream static-source identification based on names alone.
    const info = { solver: "manyan", platform: "linux", arch, version: "0.33.2", executable: "manyan",
      archiveUrl: "https://example.invalid/upstream.tar.gz", archiveSha256: "a".repeat(64), archiveSize: 1000,
      binarySha256: sha(binary), binarySize: binary.length, ...linuxManyanNotices };
    assert.throws(() => document(binary, { ...info, ...manyanNotices }, "c".repeat(40), "2026-12-24T00:00:00Z"), /cached or packaged notice/);
    assert.throws(() => document(binary, info, "c".repeat(40), "2026-12-24T00:00:00Z"), /Review new Linux Manyan/);
  }
});

test("Linux Manyan archive comparisons are bound to both exact inputs and the full report", async () => {
  const bytes = await readFile(new URL("./manyan-linux-runtime-evidence.json", import.meta.url));
  const pins = JSON.parse(bytes);
  for (const [arch, key, count, objects, members] of [["x64", "amd64", 84, 117, 40], ["arm64", "arm64", 236, 128, 47]]) {
    const expected = pins[key];
    const info = { arch, binarySha256: expected.executableSha256, archiveSha256: expected.releaseSha256 };
    const evidence = archiveComparison(info, bytes);
    assert.deepEqual(evidence, expected);
    assert.equal(Object.values(evidence.matchingFunctions).reduce((a, b) => a + b), count);
    assert.equal(Object.values(evidence.matchingReadOnlyObjects).reduce((a, b) => a + b), objects);
    assert.equal(evidence.matchingDataMembers, members);
    const { relink } = evidence;
    assert.equal(relink.objectOnlySha256, info.binarySha256);
    assert.deepEqual([relink.selectedMembers, relink.textRanges, relink.dataRanges],
      arch === "x64" ? [786, 792, 47] : [687, 649, 46]);
    assert.deepEqual(Object.keys(relink.objects).sort(), ["manyan-std.c.o", "manyan.c.o"]);
    assert.notEqual(relink.runtimeProbe.modifiedExecutableSha256, info.binarySha256);
    for (const digest of [relink.reportSha256, ...Object.values(relink.objects),
      relink.runtimeProbe.modifiedArchiveSha256, relink.runtimeProbe.modifiedExecutableSha256]) {
      assert.match(digest, /^[a-f0-9]{64}$/);
      assert.throws(() => archiveComparison(info, bytes.toString().replace(digest, "0".repeat(64))), /archive comparison/);
    }
    const { recordsSha256, ...counts } = evidence.branchComparison;
    assert.deepEqual(counts, arch === "x64"
      ? { symbolMatches: 152, functionStarts: 136, branchSites: 572 }
      : { symbolMatches: 355, functionStarts: 253, branchSites: 497 });
    assert.match(recordsSha256, /^[a-f0-9]{64}$/);
    const { recordsSha256: tlsHash, ...tlsCounts } = evidence.tlsComparison;
    assert.deepEqual(tlsCounts, arch === "x64"
      ? { symbolMatches: 43, functionStarts: 32, relocationSites: 182 }
      : { symbolMatches: 225, functionStarts: 118, relocationSites: 426 });
    assert.match(tlsHash, /^[a-f0-9]{64}$/);
    assert.throws(() => archiveComparison(info, bytes.toString().replace(tlsHash, "0".repeat(64))), /archive comparison/);
    const changedBranches = bytes.toString().replace(recordsSha256, "0".repeat(64));
    assert.throws(() => archiveComparison(info, changedBranches), /archive comparison/);
    const comment = observationComment({ ubuntuArchiveComparison: evidence });
    const [scope, record] = comment.split(" Observation: ");
    assert.match(scope, /functions and read-only data objects/);
    assert.deepEqual(JSON.parse(record).ubuntuArchiveComparison, evidence);
    assert.doesNotMatch(observationComment({}), /Ubuntu archive comparison/);
    assert.match(evidence.reportSha256, /^[a-f0-9]{64}$/);
    for (const field of ["archiveSha256", "binarySha256"]) {
      assert.throws(() => archiveComparison({ ...info, [field]: "0".repeat(64) }, bytes), /archive comparison/);
    }
    const changed = bytes.toString().replace(expected.reportSha256, "0".repeat(64));
    assert.throws(() => archiveComparison(info, changed), /archive comparison/);
  }
});

test("signer reads only bounded regular observation JSON without following symlinks", async t => {
  if (process.platform === "win32") return t.skip("Unix signer uses O_NOFOLLOW");
  const dir = await mkdtemp(join(tmpdir(), "observation-fixture-"));
  try {
    const target = join(dir, "document.json"), alias = join(dir, "link.json");
    await writeFile(target, '{"data":"fixture"}');
    assert.deepEqual(await readObservation(target), { data: "fixture" });
    await symlink(target, alias);
    await assert.rejects(readObservation(alias), { code: "ELOOP" });
    await assert.rejects(readObservation(dir), /Invalid observation artifact size/);
    await writeFile(target, Buffer.alloc(1024 * 1024 + 1));
    await assert.rejects(readObservation(target), /Invalid observation artifact size/);
    await writeFile(target, "not JSON");
    await assert.rejects(readObservation(target), /Invalid observation artifact JSON/);
  } finally { await rm(dir, { recursive: true, force: true }); }
});
test("Changesets release diffs trigger Unix observations on PRs and signing on main", async () => {
  const workflow = await readFile(new URL("../.github/workflows/attest-managed-unix-sbom.yml", import.meta.url), "utf8");
  const [pr, push] = workflow.split("\njobs:\n")[0].split("\n  push:\n");
  assert.match(pr, /\n  pull_request:\n    paths:\n/);
  assert.match(push, /^    branches: \[main\]\n    paths:\n/);
  for (const event of [pr, push]) assert.ok(event.split("\n").includes('      - "CHANGELOG.md"'));
});

test("schema validation cannot run in the OIDC signing job", async () => {
  const workflow = await readFile(new URL("../.github/workflows/attest-managed-unix-sbom.yml", import.meta.url), "utf8");
  const [events, jobs] = workflow.split("\njobs:\n");
  const [pr, push] = events.split("\n  push:\n");
  for (const name of ["scripts/manyan-linux-runtime-evidence.json", "licenses/manyan.txt", "licenses/manyan-linux-runtime.txt", "src/manyan-notices.json"]) {
    for (const event of [pr, push]) assert.ok(event.split("\n").includes(`      - "${name}"`));
  }
  const [, observeAndSign] = jobs.split("\n  observe:\n");
  const [observe, sign] = observeAndSign.split("\n  attest:\n");
  assert.match(observe, /\n    permissions:\n      contents: read\n    strategy:/);
  assert.match(observe, /run: bash scripts\/spdx\/check\.sh out\/sbom\.spdx\.json/);
  assert.match(observe, /\n          path: out\/sbom\.spdx\.json\n/);
  assert.match(sign, /needs: observe/);
  assert.match(sign, /id-token: write\n      attestations: write/);
  assert.doesNotMatch(sign, /scripts\/spdx\/|\bnpm (?:ci|install|exec)|\bnpx\b/);
  assert.match(sign, /verifyPredicate\(verified, expected, subject, process\.env\.SOLVER\);/);
  assert.match(sign, /out validated\/sbom\.spdx\.json\n/);
  assert.match(sign, /name: observed-unix-sbom-\$\{\{ matrix\.solver \}\}-\$\{\{ matrix\.platform \}\}-\$\{\{ matrix\.arch \}\}/);
});
