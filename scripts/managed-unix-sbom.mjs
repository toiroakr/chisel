// Exact-byte observed SPDX for upstream managed Unix solvers. This does not
// claim original build provenance or completeness of static/inlined licenses.
import { createHash } from "node:crypto";
import { constants, readFileSync } from "node:fs";
import { mkdir, mkdtemp, open, readFile, rm, writeFile } from "node:fs/promises";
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
const scope = "Observed exact managed executable, verified upstream archive identity, cached and packaged notices, declared dynamic loader imports, and selected evidence of runtime code in reviewed Linux executables. No original upstream build provenance, full static-link inventory, header attribution or redistribution clearance is asserted. Libraries named by dynamic load commands are external; their bytes are not included.";

// Keep independent audit pins. The Unix Z3 cache uses the consolidated
// source notice, which includes the upstream license. Its separate MIT copy
// accompanies Chisel in the package, not in the upstream wheel extraction.
const noticePins = {
  manyan: {
    cachedNotice: "LICENSE",
    source: "licenses/manyan.txt",
    packagedNoticeSha256: {
      "licenses/manyan.txt": "f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68",
    },
  },
  z3: {
    cachedNotice: "Z3-SOURCE-NOTICES.txt",
    source: "licenses/z3-windows-source.txt",
    packagedNoticeSha256: {
      "licenses/z3-windows-source.txt": "2c90791d4397261e25658fb2ad0bc7c98b292606e55f2cc816f431f38b224d3b",
      "licenses/z3.txt": "59b1d689083906ea906f5e02b4a9cca54988760ee1c8836442d096ae0fdde567",
    },
  },
};

const manyanThirdParty = {
  "linux-x64": "1943e9f8e46fe74601e880eaee1db663c5920e3e64ae949dda6591fc7829770b",
  "linux-arm64": "306dbc564c12fcf8df2f26d27667a92b49cb801711705d9ed3ac26336257eadd",
  "darwin-x64": "2d23f70d96b895465bdc01f162ccbac6097efdc495ded21c9a03e130c38371c7",
  "darwin-arm64": "2d23f70d96b895465bdc01f162ccbac6097efdc495ded21c9a03e130c38371c7",
};

function expectedNotices(solver, platform, arch) {
  if (!solvers.includes(solver) || !platforms.includes(platform) || !arches.includes(arch)) throw new Error("Unexpected solver or target");
  const pins = noticePins[solver];
  if (platform === "darwin" && solver === "z3") {
    const runtimeHash = "539dd7aed86e8a4f12cbdd0e6c50c189c7d74847e4fecc64ce2c6ee3a01da38b";
    return {
      ...pins,
      cachedRuntimeNotices: { "z3-macos-libcxx-539dd7aed86e.txt": runtimeHash },
      packagedNoticeSha256: { ...pins.packagedNoticeSha256, "licenses/zig-libcxx.txt": runtimeHash },
    };
  }
  // The author's archive carries the notices of everything built into Manyan.
  if (solver === "manyan") return { ...pins, cachedRuntimeNotices: { "THIRD-PARTY-NOTICES": manyanThirdParty[`${platform}-${arch}`] } };
  const runtimeHash = arch === "x64"
    ? "f3030847f290356a5d485d67f6ae693fb2b839a26939e676d5a9c9e838001731"
    : "78e2af021af17b003d88dbf00ccb3ef6956989b2c9f55b92cfd0caa78dfdc158";
  return {
    ...pins,
    cachedRuntimeNotices: { [`z3-linux-${arch}-runtime-${runtimeHash.slice(0, 12)}.txt`]: runtimeHash },
    packagedNoticeSha256: { ...pins.packagedNoticeSha256, [`licenses/z3-linux-${arch}-runtime.txt`]: runtimeHash },
  };
}

function checkNotices(solver, platform, arch, { cachedNotice, noticeSha256, packagedNoticeSha256, cachedRuntimeNotices }) {
  const pins = expectedNotices(solver, platform, arch);
  if (cachedNotice !== pins.cachedNotice || noticeSha256 !== pins.packagedNoticeSha256[pins.source] ||
      !isDeepStrictEqual(cachedRuntimeNotices, pins.cachedRuntimeNotices) ||
      !isDeepStrictEqual(packagedNoticeSha256, pins.packagedNoticeSha256)) {
    throw new Error(`Unexpected ${solver} cached or packaged notice`);
  }
}

export async function observeNotices(solver, platform, arch, directory, root = new URL("../", import.meta.url)) {
  const { cachedNotice, packagedNoticeSha256, cachedRuntimeNotices } = expectedNotices(solver, platform, arch);
  const evidence = {
    cachedNotice,
    noticeSha256: hash(await readRegularBytes(join(directory, cachedNotice))),
    packagedNoticeSha256: {},
  };
  if (cachedRuntimeNotices) {
    evidence.cachedRuntimeNotices = {};
    for (const name of Object.keys(cachedRuntimeNotices)) {
      evidence.cachedRuntimeNotices[name] = hash(await readRegularBytes(join(directory, name)));
    }
  }
  for (const name of Object.keys(packagedNoticeSha256)) {
    evidence.packagedNoticeSha256[name] = hash(await readRegularBytes(new URL(name, root)));
  }
  checkNotices(solver, platform, arch, evidence);
  return evidence;
}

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

function functionIntervals(buf, segment, starts, commandEnd, fixups, symtab, addresses) {
  if (!segment || !starts) throw new Error("Missing Mach-O text or function starts");
  const section = segment + 72;
  const name = at => cString(buf, at, 16);
  const base = U64(buf, segment + 24), size = U64(buf, segment + 48);
  const text = buf.readUInt32LE(section + 48), end = text + U64(buf, section + 40);
  if (name(segment + 8) !== "__TEXT" || name(section) !== "__text" || name(section + 16) !== "__TEXT" ||
      buf.readUInt32LE(segment + 60) !== 5 || buf.readUInt32LE(section + 64) !== 0x80000400 ||
      U64(buf, segment + 40) !== 0 || size !== U64(buf, segment + 32) || size > fixups[0] ||
      text < commandEnd || end <= text || end > size || !Number.isSafeInteger(base + end) ||
      U64(buf, section + 32) !== base + text) throw new Error("Unexpected Mach-O executable section");
  const [offset, length] = starts;
  bounded(buf, offset, length);
  if (offset < fixups[0] + fixups[1] || offset + length > symtab) throw new Error("Invalid Mach-O function starts range");
  const data = buf.subarray(offset, offset + length);
  const digest = createHash("sha256");
  let count = 0, matched = 0, intervalBytes = 0, previous = 0, at = 0;
  function record(next) {
    const address = (base + previous).toString(16).padStart(16, "0");
    if (addresses.has(address)) {
      matched++;
      intervalBytes += next - previous;
      digest.update(`${address} ${next - previous} ${hash(buf.subarray(previous, next))}\n`);
    }
  }
  while (at < length && data[at] !== 0) {
    let delta = 0, factor = 1, byte;
    do {
      if (at >= length || factor > end) throw new Error("Invalid Mach-O function start delta");
      byte = data[at++];
      delta += (byte & 127) * factor;
      factor *= 128;
    } while (byte & 128);
    const next = previous + delta;
    if (!byte || next < text || next >= end) throw new Error("Invalid Mach-O function start");
    if (count) record(next);
    previous = next;
    count++;
  }
  if (!count || at === length || data.subarray(at).some(b => b !== 0)) throw new Error("Invalid Mach-O function starts terminator");
  record(end);
  if (matched !== addresses.size) throw new Error("Local std symbol is not a Mach-O function start");
  return { count, intervalBytes, sha256: digest.digest("hex") };
}

function machoSymbols(buf, libraries, symtab, dysymtab, commandEnd, fixups, segment, starts) {
  const flags = buf.readUInt32LE(24);
  if (!symtab || !dysymtab || (flags & 0x180) !== 0x80 || libraries.length > 253) {
    throw new Error("Expected two-level Mach-O symbol tables");
  }
  const start = buf.readUInt32LE(symtab + 8), count = buf.readUInt32LE(symtab + 12);
  const strings = buf.readUInt32LE(symtab + 16), size = buf.readUInt32LE(symtab + 20);
  const first = buf.readUInt32LE(dysymtab + 24), length = buf.readUInt32LE(dysymtab + 28);
  bounded(buf, start, count * 16);
  bounded(buf, strings, size);
  if (start < commandEnd || strings < start + count * 16 || !length || first + length !== count) {
    throw new Error("Invalid Mach-O symbol ranges");
  }
  const external = buf.readUInt32LE(dysymtab + 16), defined = buf.readUInt32LE(dysymtab + 20);
  if (fixups && external + defined !== first) throw new Error("Invalid Mach-O defined symbol range");
  if (fixups && (buf.readUInt32LE(dysymtab + 8) !== 0 || buf.readUInt32LE(dysymtab + 12) !== external)) {
    throw new Error("Invalid Mach-O local symbol range");
  }
  const records = [], addresses = new Set();
  const symbols = [], weakDefinitions = new Set(), seen = new Set();
  function readName(at) {
    const index = buf.readUInt32LE(at);
    if (!index || index >= size) throw new Error("Invalid Mach-O import name offset");
    return cString(buf, strings + index, size - index);
  }
  function symbolName(at) {
    const name = readName(at);
    if (seen.has(name)) throw new Error("Duplicate Mach-O import");
    seen.add(name);
    return name;
  }
  for (let i = 0; i < count; i++) {
    const at = start + i * 16, type = buf[at + 4];
    if (i < first) {
      if ((type & 0xef) === 1) throw new Error("Mach-O undefined symbol outside declared range");
      if (fixups && i < external && (type === 0xe || type === 0x1e) && buf[at + 5] === 1) {
        const name = readName(at);
        if (/^__ZNK?St3__1/.test(name)) {
          const address = buf.readBigUInt64LE(at + 8).toString(16).padStart(16, "0");
          addresses.add(address);
          records.push(name + " " + address + "\n");
        }
      }
      if (fixups && i >= external && type === 0xf && buf.readUInt16LE(at + 6) === 0x80) {
        if (!buf[at + 5]) throw new Error("Missing Mach-O weak definition section");
        weakDefinitions.add(symbolName(at));
      }
      continue;
    }
    const ordinal = buf[at + 7];
    if (type !== 1 || buf[at + 5] || buf[at + 6] || buf.readBigUInt64LE(at + 8) !== 0n ||
        !ordinal || ordinal > libraries.length) {
      throw new Error("Unsupported Mach-O import");
    }
    symbols.push({ library: libraries[ordinal - 1], name: symbolName(at) });
  }
  if (!fixups) return { undefinedSymbols: symbols };
  const [offset, lengthFixups] = fixups;
  bounded(buf, offset, lengthFixups);
  if (offset < commandEnd || lengthFixups < 28 || offset + lengthFixups > start) {
    throw new Error("Invalid Mach-O chained fixups range");
  }
  const data = buf.subarray(offset, offset + lengthFixups);
  const localStdSymbols = {
    ...(addresses.size ? { functionStarts: functionIntervals(buf, segment, starts, commandEnd, fixups, start, addresses) } : {}),
    count: records.length,
    distinctAddresses: addresses.size,
    taggedNe190102: records.filter(row => row.includes("B8ne190102")).length,
    sha256: hash(records.sort().join("")),
  };
  return { undefinedSymbols: symbols, chainedImports: chainedImports(data, libraries, symbols, weakDefinitions), localStdSymbols };
}

function chainedImports(data, libraries, symbols, weakDefinitions) {
  const starts = data.readUInt32LE(4), table = data.readUInt32LE(8), names = data.readUInt32LE(12);
  const count = data.readUInt32LE(16);
  if (data.readUInt32LE(0) !== 0 || data.readUInt32LE(20) !== 1 || data.readUInt32LE(24) !== 0 ||
      starts < 28 || starts >= table || table + 4 * count > names || names >= data.length ||
      count !== symbols.length + weakDefinitions.size) {
    throw new Error("Unsupported Mach-O chained imports");
  }
  const external = new Map(symbols.map(({ name, library }) => [name, library]));
  const result = [];
  for (let i = 0; i < count; i++) {
    const entry = data.readUInt32LE(table + 4 * i);
    const ordinal = entry & 0xff, at = names + (entry >>> 9);
    const name = cString(data, at, data.length - at);
    const library = external.get(name);
    if (entry & 0x100) throw new Error("Unsupported weak-import flag");
    if (ordinal === 0xfd) {
      if (!external.delete(name) && !weakDefinitions.delete(name)) throw new Error("Unknown Mach-O weak lookup");
      result.push({ name, weakLookup: library ? "undefined" : "weak-definition" });
    } else {
      if (!library || ordinal > 240 || libraries[ordinal - 1] !== library) {
        throw new Error("Inconsistent Mach-O chained library");
      }
      external.delete(name);
      result.push({ name, library });
    }
  }
  return result;
}

function pointerBindings(buf, dyld, segments, symtab, dysymtab, commandEnd, libraries, symbols) {
  const word = at => buf.readUInt32LE(at);
  const first = word(dysymtab + 24), indirect = word(dysymtab + 56), count = word(dysymtab + 60);
  const bind = word(dyld + 16), lazy = word(dyld + 32), end = lazy + word(dyld + 36);
  if (word(dyld + 24) || word(dyld + 28) || bind < commandEnd || lazy !== bind + word(dyld + 20) ||
      end > word(symtab + 8) || indirect < word(symtab + 8) + word(symtab + 12) * 16 ||
      indirect + count * 4 > word(symtab + 16)) throw new Error("Unexpected Manyan binding tables");

  const seen = new Set();
  function section(index, segmentName, sectionName, type) {
    const cmd = segments[index], at = cmd + 72;
    if (!cmd || !word(cmd + 64) || cString(buf, cmd + 8, 16) !== segmentName ||
        cString(buf, at, 16) !== sectionName || cString(buf, at + 16, 16) !== segmentName ||
        word(at + 64) !== type) throw new Error("Unexpected Manyan pointer section");
    const address = U64(buf, at + 32), size = U64(buf, at + 40), offset = word(at + 48);
    const start = word(at + 68);
    if (!size || size % 8 || address % 8 || address !== U64(buf, cmd + 24) ||
        !Number.isSafeInteger(address + size) || size > U64(buf, cmd + 32) ||
        offset !== U64(buf, cmd + 40) || size > U64(buf, cmd + 48) || offset < commandEnd ||
        offset + size > bind || start + size / 8 > count) throw new Error("Invalid Manyan pointer range");
    const rows = [], own = new Set();
    for (let i = 0; i < size / 8; i++) {
      const entry = word(indirect + (start + i) * 4), id = entry - first;
      // A slot marked local holds an address within the executable itself.
      if (entry === 0x80000000 && type === 6) { rows.push(undefined); continue; }
      // A function both called and passed as a value has a slot in each section.
      if (!symbols[id] || own.has(id)) throw new Error("Invalid Manyan indirect symbol");
      own.add(id);
      seen.add(id);
      rows.push(symbols[id].name);
    }
    return { address, offset, size, rows, start };
  }
  const got = section(2, "__DATA_CONST", "__got", 6);
  const pointers = section(3, "__DATA", "__la_symbol_ptr", 7);
  if (got.address + got.size > pointers.address || got.offset + got.size > pointers.offset ||
      got.start !== pointers.rows.length || pointers.start !== got.start + got.rows.length ||
      pointers.start + pointers.rows.length !== count) {
    throw new Error("Inconsistent Manyan pointer coverage");
  }

  // Read the bind opcodes a Manyan build uses and refuse every other one. Each
  // bound address must hold one symbol, from the library its symbol table names.
  function bindings(bytes, deferred) {
    const result = new Map();
    let at = 0, segment, offset, library, name, pointer, done = false;
    function byte() {
      if (at >= bytes.length) throw new Error("Truncated Manyan dyld binding stream");
      return bytes[at++];
    }
    function number() {
      let value = 0, factor = 1, next;
      do {
        next = byte();
        value += (next & 127) * factor;
        factor *= 128;
        if (!Number.isSafeInteger(value) || factor > 2 ** 56) throw new Error("Invalid Manyan dyld binding offset");
      } while (next & 128);
      return value;
    }
    while (at < bytes.length) {
      const opcode = byte(), low = opcode & 15;
      if (done && opcode) throw new Error("Unexpected data after Manyan dyld bindings");
      switch (opcode & 0xf0) {
        case 0x00:
          if (low) throw new Error("Unexpected Manyan dyld opcode");
          // A lazy entry stands alone: dyld starts reading at any of them.
          if (deferred) segment = offset = library = name = undefined;
          else done = true;
          break;
        case 0x10:
          library = low ? libraries[low - 1] : undefined;
          if (library === undefined) throw new Error("Unexpected Manyan dyld library");
          break;
        case 0x40: {
          if (low) throw new Error("Unexpected Manyan dyld symbol flags");
          name = cString(bytes, at, bytes.length - at);
          at += name.length + 1;
          break;
        }
        case 0x50:
          if (low !== 1 || deferred) throw new Error("Unexpected Manyan dyld pointer type");
          pointer = true;
          break;
        case 0x70:
          segment = segments[low];
          if (segment === undefined) throw new Error("Unexpected Manyan dyld segment");
          offset = number();
          break;
        case 0x80:
          if (offset === undefined) throw new Error("Missing Manyan dyld address");
          offset += number();
          break;
        case 0x90: {
          if (low || segment === undefined || library === undefined || name === undefined || !(pointer || deferred) ||
              offset % 8 || offset + 8 > U64(buf, segment + 48)) throw new Error("Invalid Manyan dyld binding");
          const address = U64(buf, segment + 24) + offset;
          if (result.has(address) || symbols.find(symbol => symbol.name === name)?.library !== library) {
            throw new Error("Inconsistent Manyan dyld binding");
          }
          result.set(address, name);
          offset += 8;
          break;
        }
        default: throw new Error("Unexpected Manyan dyld opcode");
      }
    }
    return result;
  }
  const digest = rows => ({ count: rows.length,
    sha256: hash(rows.map(([address, name]) => "0x" + address.toString(16) + " " + name + "\n").join("")) });
  // Take a pointer section's own slots out of the bindings, each naming the
  // symbol the indirect table gives it. What remains is bound elsewhere.
  function check({ address, rows }, bound) {
    const slots = rows.map((name, i) => {
      const slot = address + i * 8;
      if (bound.get(slot) !== name) throw new Error("Manyan dyld binding differs from its pointer slot");
      bound.delete(slot);
      return [slot, name];
    });
    const imported = slots.filter(([, name]) => name !== undefined);
    const local = slots.length - imported.length;
    return { ...digest(imported), ...(local ? { local } : {}) };
  }
  const eager = bindings(buf.subarray(bind, lazy), false), deferred = bindings(buf.subarray(lazy, end), true);
  const nonLazy = check(got, eager), later = check(pointers, deferred);
  if (deferred.size) throw new Error("Unexpected Manyan lazy binding outside its pointer section");
  for (const name of eager.values()) seen.add(symbols.findIndex(symbol => symbol.name === name));
  if (seen.size !== symbols.length) throw new Error("Inconsistent Manyan pointer coverage");
  const data = [...eager].sort(([a], [b]) => a - b);
  return { nonLazy, lazy: later, ...(data.length ? { data: digest(data) } : {}) };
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
  const segments = [];
  let symtab, dysymtab, fixups, segment, starts, dyld;
  let at = 32;
  for (let i = 0; i < count; i++) {
    if (at + 8 > 32 + size) throw new Error("Truncated Mach-O load command");
    const command = buf.readUInt32LE(at), length = buf.readUInt32LE(at + 4);
    if (length < 8 || length % 8 !== 0 || length > 32 + size - at) throw new Error("Invalid Mach-O load command size");
    if (command === 0x19) {
      if (length < 72 || length !== 72 + 80 * buf.readUInt32LE(at + 64)) throw new Error("Invalid Mach-O LC_SEGMENT_64");
      segments.push(at);
      if (!segment && length > 72) segment = at;
    } else if (command === 0x26) {
      if (starts || length !== 16) throw new Error("Invalid Mach-O LC_FUNCTION_STARTS");
      starts = [buf.readUInt32LE(at + 8), buf.readUInt32LE(at + 12)];
    } else if (command === 2) {
      if (symtab || length !== 24) throw new Error("Invalid Mach-O LC_SYMTAB");
      symtab = at;
    } else if (command === 0xb) {
      if (dysymtab || length !== 80) throw new Error("Invalid Mach-O LC_DYSYMTAB");
      dysymtab = at;
    } else if (command === 0x80000022 || command === 0x22) {
      if (dyld || command !== 0x80000022 || length !== 48) throw new Error("Invalid Mach-O LC_DYLD_INFO_ONLY");
      dyld = at;
    } else if (command === 0x80000034) {
      if (fixups || length !== 16) throw new Error("Invalid Mach-O LC_DYLD_CHAINED_FIXUPS");
      fixups = [buf.readUInt32LE(at + 8), buf.readUInt32LE(at + 12)];
    } else if (dylib.has(command) || command === 0xe) {
      const minimum = command === 0xe ? 12 : 24;
      if (length < minimum) throw new Error("Truncated Mach-O library command");
      const name = buf.readUInt32LE(at + 8);
      if (name < minimum || name >= length) throw new Error("Invalid Mach-O library name offset");
      (command === 0xe ? loaders : libraries).push(cString(buf, at + name, length - name));
    }
    at += length;
  }
  if (at !== 32 + size || loaders.length > 1) throw new Error("Invalid Mach-O command table");
  if (dyld && fixups) throw new Error("Conflicting Mach-O binding formats");
  const symbols = machoSymbols(buf, libraries, symtab, dysymtab, at, fixups, segment, starts);
  if (dyld) {
    symbols.pointerBindings = pointerBindings(buf, dyld, segments, symtab, dysymtab, at, libraries, symbols.undefinedSymbols);
  }
  return { format: "Mach-O64", libraries: sortedUnique(libraries), loaders, ...symbols };
}
export function imports(binary, platform, arch) {
  if (!platforms.includes(platform) || !arches.includes(arch)) throw new Error("Unsupported Unix target");
  return platform === "linux" ? elfImports(binary, arch) : machoImports(binary, arch);
}
// Positive observations from exact upstream Manyan 0.38.2 Linux archives.
// Their THIRD-PARTY-NOTICES names glibc and leaves libgcc to its runtime exception.
// The compiler .comment identifies GCC, not an exact libc/libgcc package
// version. No complete source/member or license inventory is implied.
const runtimeSymbols = {
  glibc: ["__libc_start_main", "__libc_malloc", "__libc_free", "__pthread_create"],
  "GCC runtime": ["_Unwind_Resume", "__gcc_personality_v0", "__divti3", "__unordtf2"],
};
const linuxManyan = {
  x64: {
    sha: "d811968135194b9203b40b84a9a34b6a66ce3ce068913b7f1daa46b6bfc065ed",
    archiveSha: "30e54ac42c44fd5e4d3de292137f65dba187cdc7968530dd16d70b3e7ca50a2a",
    compiler: "GCC: (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0",
    sizes: [689, 796, 269, 4064, 521, 720, 347, 443],
  },
  arm64: {
    sha: "a4ea7232566bf8d7d4b05611d0390cedcc002798e3890bdd871ef222bfab92ea",
    archiveSha: "35fb21a382ee3d0e3a56208ba68ef9e2125907725656a26e473b39f1eb0ab2d5",
    compiler: "GCC: (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0",
    sizes: [880, 1048, 340, 3416, 256, 756, 896, 220],
  },
};
// Only count defined, nonzero functions whose address/size are inside an
// executable, file-backed ELF section. String-table mentions and undefined
// imports are not positive observations of included code.
export function elfRuntimeSymbols(buf, arch, names) {
  const declared = imports(buf, "linux", arch);
  const ph = U64(buf, 32), phCount = buf.readUInt16LE(56);
  if (declared.libraries.length || declared.loaders.length ||
      Array.from({ length: phCount }, (_, i) => buf.readUInt32LE(ph + 56 * i)).some(type => type === 2 || type === 3)) {
    throw new Error("Expected static ELF");
  }
  const { comments, functions } = definedFunctions(buf, names);
  if (comments.length !== 1) throw new Error("Unexpected ELF compiler comment");
  return { compiler: comments[0], functions: functions.map(({ name, size }) => ({ name, size })) };
}

export function elfFunctionRanges(buf, arch, names) {
  imports(buf, "linux", arch);
  return definedFunctions(buf, names).functions;
}

function definedFunctions(buf, names) {
  const loads = [];
  const ph = U64(buf, 32), phCount = buf.readUInt16LE(56);
  for (let i = 0; i < phCount; ++i) {
    const at = ph + i * 56;
    if (buf.readUInt32LE(at) !== 1) continue;
    loads.push({ address: U64(buf, at + 16), offset: U64(buf, at + 8), size: U64(buf, at + 32),
      memory: U64(buf, at + 40), executable: (buf.readUInt32LE(at + 4) & 1) !== 0 });
  }
  const start = U64(buf, 40), stride = buf.readUInt16LE(58), count = buf.readUInt16LE(60), namesIndex = buf.readUInt16LE(62);
  if (stride !== 64 || !count || namesIndex === 0 || namesIndex >= count) throw new Error("Unexpected ELF section table");
  bounded(buf, start, stride * count);
  const sections = Array.from({ length: count }, (_, i) => {
    const at = start + stride * i;
    return { name: buf.readUInt32LE(at), type: buf.readUInt32LE(at + 4), flags: buf.readBigUInt64LE(at + 8),
      address: U64(buf, at + 16), offset: U64(buf, at + 24), size: U64(buf, at + 32),
      link: buf.readUInt32LE(at + 40), entry: U64(buf, at + 56) };
  });
  const nameSection = sections[namesIndex];
  if (nameSection.type !== 3) throw new Error("Invalid ELF section names");
  function stringAt(section, offset) {
    if (section.type !== 3 || !offset || offset >= section.size) throw new Error("Invalid ELF string-table reference");
    bounded(buf, section.offset, section.size);
    return cString(buf, section.offset + offset, section.size - offset);
  }
  const comments = sections.filter(s => s.name && stringAt(nameSection, s.name) === ".comment");
  const tables = sections.filter(s => s.type === 2);
  if (comments.length !== 1 || comments[0].type !== 1 || tables.length !== 1) throw new Error("Missing/duplicate ELF runtime evidence sections");
  const comment = comments[0];
  const compilers = [];
  bounded(buf, comment.offset, comment.size);
  for (let off = 0; off < comment.size;) {
    const text = cString(buf, comment.offset + off, comment.size - off);
    compilers.push(text);
    off += text.length + 1;
  }
  const table = tables[0];
  if (table.entry !== 24 || !table.size || table.size % table.entry || table.link >= count) throw new Error("Invalid ELF symbol table");
  bounded(buf, table.offset, table.size);
  const strings = sections[table.link];
  const found = new Map();
  for (let at = table.offset; at < table.offset + table.size; at += table.entry) {
    const nameOffset = buf.readUInt32LE(at);
    if (!nameOffset || (buf[at + 4] & 15) !== 2) continue;
    const name = stringAt(strings, nameOffset);
    if (!names.includes(name)) continue;
    const index = buf.readUInt16LE(at + 6), size = U64(buf, at + 16), address = U64(buf, at + 8);
    if (!index || index >= count || !size) continue;
    const section = sections[index];
    if (section.type !== 1 || (section.flags & 6n) !== 6n || address < section.address ||
        address - section.address > section.size || size > section.size - (address - section.address)) continue;
    bounded(buf, section.offset, section.size);
    if (found.has(name)) throw new Error("Ambiguous ELF runtime function " + name);
    const offset = section.offset + (address - section.address);
    const matching = loads.filter(l => l.memory && l.address - address < size && address - l.address < l.memory);
    const [load] = matching;
    if (matching.length !== 1 || !load.executable || address < load.address || load.size > load.memory ||
        offset - load.offset !== address - load.address || address - load.address > load.size - size) {
      throw new Error("Unexpected ELF load segment for " + name);
    }
    found.set(name, { name, address, offset, size, sha256: hash(buf.subarray(offset, offset + size)) });
  }
  if (names.some(n => !found.has(n))) throw new Error("Missing defined ELF runtime functions");
  return { comments: compilers, functions: names.map(name => found.get(name)) };
}

const linuxZ3 = {
  x64: {
    binary: "da6ff4e0768c4deb4fff02b9feb77d7f0a300fcef85dccb96dff896330e874fa",
    archive: "fd14a8733748c4e5a6f8aa458ab592753436c97ee0900a17bcfd6f618bc7d060",
    ranges: "5ad58950c06f9c743bb998f27f64aac9b00e7b6da4e85d103b775899a3de83f8",
  },
  arm64: {
    binary: "61a9fdcb995c7d0a8f63d9afed24bf60415362458c24a6ba19b9d4678aadb59a",
    archive: "c5b8e9128dc835a341ab603541e8439af2c8643ee90900f77dc37e8edd6442f4",
    ranges: "bd7a87b6141912aea48579fa0d5709858a907901208b53741c9e4f7430781c1f",
  },
};
const glibcSources = {
  _start: "sysdeps/aarch64/start.S",
  _dl_relocate_static_pie: "csu/static-reloc.c",
  __pthread_atfork: "sysdeps/pthread/pthread_atfork.c",
};
const libgccSources = {
  init_have_lse_atomics: "libgcc/config/aarch64/lse-init.c",
  __aarch64_ldadd4_rel: "libgcc/config/aarch64/lse.S",
  __aarch64_swp1_acq_rel: "libgcc/config/aarch64/lse.S",
  __aarch64_ldadd4_acq_rel: "libgcc/config/aarch64/lse.S",
};

export function z3ObjectComparison(info, bytes) {
  if (hash(bytes) !== "42ea6cf035bfc7baeadef4c6cfc9277abf923762ad755cd5081cf098b56d308f") {
    throw new Error("Review changed Linux Z3 object comparison");
  }
  const report = JSON.parse(bytes)[info.arch];
  if (!report || report.binarySha256 !== info.binarySha256 || report.wheelSha256 !== info.archiveSha256 ||
      report.noticeSha256 !== info.packagedNoticeSha256[`licenses/z3-linux-${info.arch}-runtime.txt`]) {
    throw new Error("Linux Z3 object comparison has different inputs");
  }
  return report;
}

export function verifyZ3Ranges(binary, functions, comparison) {
  for (const { offset, size, sha256 } of comparison.ranges) {
    bounded(binary, offset, size);
    if (hash(binary.subarray(offset, offset + size)) !== sha256) throw new Error("Unexpected Z3 comparison bytes");
  }
  const named = comparison.ranges.filter(r => r.function);
  if (named.length !== functions.length || !functions.every(f => named.some(r =>
    r.function === f.name && r.address === f.address && r.offset === f.offset && r.size === f.size && r.sha256 === f.sha256))) {
    throw new Error("Linux Z3 comparison differs from ELF functions");
  }
  return comparison;
}

function z3Evidence(binary, info) {
  const pin = linuxZ3[info.arch];
  if (info.version !== "5.5.0" || info.binarySha256 !== pin.binary || info.archiveSha256 !== pin.archive) {
    throw new Error("Review new Linux Z3 runtime evidence");
  }
  const helpers = info.arch === "arm64"
    ? Object.keys(libgccSources) : ["__libc_csu_init", "__libc_csu_fini", "__cxa_call_terminate"];
  const names = [...Object.keys(glibcSources), ...helpers];
  const functions = elfFunctionRanges(binary, info.arch, names);
  if (hash(JSON.stringify(functions)) !== pin.ranges) throw new Error("Unexpected Linux Z3 runtime ranges");
  if (info.arch === "x64") return { staticRuntime: [], unattributedFunctions: functions };
  // Only the pinned ARM64 executable has the reviewed DWARF compilation-unit ranges.
  const staticRuntime = Object.entries({ glibc: glibcSources, libgcc: libgccSources }).map(([name, sources]) => ({
    name, functions: functions.filter(f => Object.hasOwn(sources, f.name)).map(f => ({ ...f, source: sources[f.name] })),
  }));
  return { staticRuntime };
}

function selectedStaticRuntime(binary, info) {
  if (info.solver !== "manyan" || info.platform !== "linux") return [];
  const pin = linuxManyan[info.arch];
  if (info.version !== "0.38.2" || info.binarySha256 !== pin.sha || info.archiveSha256 !== pin.archiveSha ||
      info.noticeSha256 !== "f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68") {
    throw new Error("Review new Linux Manyan static-runtime evidence");
  }
  const names = Object.values(runtimeSymbols).flat();
  const observed = elfRuntimeSymbols(binary, info.arch, names);
  if (observed.compiler !== pin.compiler || !isDeepStrictEqual(observed.functions.map(f => f.size), pin.sizes)) {
    throw new Error("Unexpected Linux Manyan static-runtime evidence");
  }
  return Object.entries(runtimeSymbols).map(([name, symbols]) => ({
    name, compiler: observed.compiler, functions: observed.functions.filter(f => symbols.includes(f.name)),
  }));
}
function pkg(id, name, comment, checksum, version, url) {
  const result = { SPDXID: id, name, downloadLocation: url ?? "NOASSERTION", filesAnalyzed: false,
    licenseConcluded: "NOASSERTION", licenseDeclared: "NOASSERTION", copyrightText: "NOASSERTION", comment };
  if (checksum) result.checksums = [{ algorithm: "SHA256", checksumValue: checksum }];
  if (version) result.versionInfo = version;
  return result;
}
export function observationComment(observation) {
  const z3 = observation.z3ObjectComparison
    ? " Linux Z3 object comparison records matching relocated bytes. Historical build inputs are unknown."
    : "";
  return scope + z3 + " Observation: " + JSON.stringify(observation);
}

export function document(binary, info, commit, created) {
  const { solver, platform, arch, version, executable, archiveUrl, archiveSha256, archiveSize, binarySha256, binarySize, noticeSha256 } = info;
  if (!solvers.includes(solver) || !platforms.includes(platform) || !arches.includes(arch) ||
      !/^[a-f0-9]{40}$/.test(commit) || ![archiveSha256, binarySha256, noticeSha256].every(s => /^[a-f0-9]{64}$/.test(s)) ||
      !Number.isSafeInteger(archiveSize) || archiveSize < 1 || binary.length !== binarySize || hash(binary) !== binarySha256 ||
      executable !== solver || !archiveUrl.startsWith("https://")) throw new Error("Invalid or mismatched upstream observation");
  checkNotices(solver, platform, arch, info);
  const observed = imports(binary, platform, arch);
  if (platform === "darwin" && solver === "z3" && !observed.chainedImports) {
    throw new Error("Missing Z3 chained import evidence");
  }
  if (platform === "darwin" && solver === "manyan" && !observed.pointerBindings) {
    throw new Error("Missing Manyan pointer binding evidence");
  }
  const { staticRuntime, unattributedFunctions } = solver === "z3" && platform === "linux"
    ? z3Evidence(binary, info) : { staticRuntime: selectedStaticRuntime(binary, info) };
  let z3Comparison;
  if (solver === "z3" && platform === "linux") {
    const bytes = readFileSync(new URL("./z3-linux-runtime-evidence.json", import.meta.url));
    const functions = unattributedFunctions ?? staticRuntime.flatMap(group => group.functions);
    z3Comparison = verifyZ3Ranges(binary, functions, z3ObjectComparison(info, bytes));
  }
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
  for (const [index, evidence] of staticRuntime.entries()) {
    const basis = solver === "z3" ? "reviewed DWARF compilation-unit ranges" : "the static executable's symbol table";
    const runtime = pkg(`SPDXRef-static-runtime-${index}`, evidence.name,
      `Selected defined executable function evidence and ${basis}; not exhaustive or exact source/package/license attribution. ` + JSON.stringify(evidence));
    packages.push(runtime);
    relationships.push({ spdxElementId: root.SPDXID, relationshipType: "STATIC_LINK", relatedSpdxElement: runtime.SPDXID });
  }
  return { spdxVersion: "SPDX-2.3", dataLicense: "CC0-1.0", SPDXID: "SPDXRef-DOCUMENT",
    name: `${solver} ${version} ${platform}-${arch} observed executable inventory`,
    documentNamespace: `https://github.com/toiroakr/chisel/spdx/upstream/${commit}/${solver}/${platform}-${arch}/${binarySha256}/${hash(created)}`,
    creationInfo: { created, creators: ["Tool: Chisel-managed-unix-sbom"] },
    documentDescribes: [root.SPDXID], packages, relationships,
    files: [{ SPDXID: "SPDXRef-Executable", fileName: "./" + executable,
      checksums: [{ algorithm: "SHA1", checksumValue: hash(binary, "sha1") }, { algorithm: "SHA256", checksumValue: binarySha256 }],
      licenseConcluded: "NOASSERTION", licenseInfoInFiles: ["NOASSERTION"], copyrightText: "NOASSERTION", fileTypes: ["BINARY"] }],
    comment: observationComment({ ...info, ...observed, staticRuntime, unattributedFunctions, z3ObjectComparison: z3Comparison }),
  };
}
// Invoke only on the JSON output of a successful policy-constrained gh
// attestation verify. Require the actual generated document, not just another
// signed statement for the same subject and predicate type. The exact
// managed executable must be the sole named subject of the statement.
export function verifyPredicate(results, expected, subjectSha, subjectName) {
  if (!Array.isArray(results) || typeof subjectSha !== "string" || !/^[0-9a-f]{64}$/.test(subjectSha) ||
      !solvers.includes(subjectName) || expected?.spdxVersion !== "SPDX-2.3" || !results.some(item => {
    const statement = item?.verificationResult?.statement;
    return statement?._type === "https://in-toto.io/Statement/v1" &&
      statement.predicateType === "https://spdx.dev/Document/v2.3" &&
      isDeepStrictEqual(statement.subject, [{ name: subjectName, digest: { sha256: subjectSha } }]) &&
      isDeepStrictEqual(statement.predicate, expected);
  })) throw new Error("No verified statement contains the exact generated SPDX and sole named subject SHA256");
}
// The unprivileged schema validation job is not trusted to choose the
// predicate to sign. In the signing job, reacquire the exact executable and
// regenerate the entire document with the observation creation timestamp.
// Compare every field to the validated artifact without executing its data.
export function regenerateValidatedDocument(binary, info, commit, expected) {
  const created = expected?.creationInfo?.created;
  if (typeof created !== "string" || !/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$/.test(created) ||
      !Number.isFinite(Date.parse(created)) || new Date(created).toISOString().replace(/\.000Z$/, "Z") !== created) {
    throw new Error("Invalid observation creation timestamp");
  }
  const regenerated = document(binary, info, commit, created);
  if (!isDeepStrictEqual(regenerated, expected)) throw new Error("Validated observation differs from independently regenerated SPDX");
  return regenerated;
}
async function readRegularBytes(path) {
  // The signing job is Linux. Reject final-path symlinks and avoid blocking
  // on a nonregular path before the descriptor type/size gate.
  const file = await open(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    const info = await file.stat();
    if (!info.isFile() || info.size < 1 || info.size > 1024 * 1024) throw new Error("Invalid observation artifact size");
    const bytes = Buffer.alloc(info.size + 1);
    let at = 0;
    while (at < bytes.length) {
      const { bytesRead } = await file.read(bytes, at, bytes.length - at, at);
      if (!bytesRead) break;
      at += bytesRead;
    }
    if (at !== info.size) throw new Error("Observation artifact size changed");
    return bytes.subarray(0, at);
  } finally { await file.close(); }
}
export async function readObservation(path) {
  const bytes = await readRegularBytes(path);
  try { return JSON.parse(bytes.toString("utf8")); }
  catch { throw new Error("Invalid observation artifact JSON"); }
}
async function main() {
  const [solver, platform, arch, commit, out, expectedPath, extra] = process.argv.slice(2);
  if (extra !== undefined || !solvers.includes(solver) || !platforms.includes(platform) || !arches.includes(arch) ||
      !/^[a-f0-9]{40}$/.test(commit ?? "") || !out) throw new Error("Usage: managed-unix-sbom.mjs manyan|z3 linux|darwin x64|arm64 commit output-directory [validated-observation]");
  const cache = await mkdtemp(join(tmpdir(), "managed-unix-sbom-"));
  try {
    let path, info;
    if (solver === "manyan") {
      if (manyanVersion !== "0.38.2") throw new Error("Review the new Manyan source/notice version first");
      const target = nativeTarget(platform, arch);
      if (!target || target.members || target.executable !== "manyan") throw new Error("Expected pinned upstream Unix Manyan archive");
      path = await prepareNativeManyan({ target, cache, timeout: 120000 });
      if (target.files["THIRD-PARTY-NOTICES"] !== manyanThirdParty[`${platform}-${arch}`]) throw new Error("Unexpected Manyan third-party notice pin");
      if (target.files.LICENSE !== noticePins.manyan.packagedNoticeSha256["licenses/manyan.txt"]) throw new Error("Unexpected Manyan notice pin");
      info = { version: manyanVersion, executable: target.executable, archiveUrl: assetURL(target),
        archiveSha256: target.archiveHash, archiveSize: target.size, binarySha256: target.files.manyan };
    } else {
      if (z3Version !== "5.5.0") throw new Error("Review the new Z3 source/notice version first");
      const target = z3Target(platform, arch);
      if (!target || !target.member || target.executable !== "z3") throw new Error("Expected pinned upstream Unix Z3 wheel");
      path = await prepareZ3({ target, key: `${platform}-${arch}`, cache, signal: AbortSignal.timeout(120000) });
      info = { version: z3Version, executable: target.executable, archiveUrl: target.url,
        archiveSha256: target.archiveHash, archiveSize: target.archiveSize, binarySha256: target.binaryHash, binarySize: target.binarySize };
    }
    if (!path) throw new Error("Managed executable missing");
    const binary = await readFile(path);
    const metadata = { solver, platform, arch, ...info, binarySize: info.binarySize ?? binary.length,
      ...await observeNotices(solver, platform, arch, dirname(path)) };
    const created = new Date().toISOString().replace(/\.\d{3}Z$/, "Z");
    const observed = imports(binary, platform, arch);
    if (platform === "darwin" && solver === "z3") {
      const expected = {
        arm64: { count: 5992, distinctAddresses: 5628, taggedNe190102: 1662,
          functionStarts: { count: 61120, intervalBytes: 1437792,
            sha256: "272abce5c4f6d656a41f38428a8d48ac45c416ed473e4c8cdfaed27d61cfdd76" },
          sha256: "2241ab4a8c1fc5d92882ad71b672da8cb9ca4f772cfc9da4248522101c2604ec" },
        x64: { count: 5988, distinctAddresses: 5745, taggedNe190102: 1662,
          functionStarts: { count: 61890, intervalBytes: 1544240,
            sha256: "ba43280ae4f2aa0968e0589e21ca63af742112db742ec7f6f8d652c0a29a4b1f" },
          sha256: "0f0b0216f6be15b23d806a2e1d7497979596a56505d2dd8ca093b04a709fb644" },
      };
      if (!isDeepStrictEqual(observed.localStdSymbols, expected[arch])) throw new Error("Unexpected Z3 local std symbols");
    }
    if (platform === "darwin" && solver === "manyan") {
      const expected = {
        arm64: {
          nonLazy: { count: 20, sha256: "e97a2ab77b9a76463334c848bab21d7d58f823cb6741a629f706769cefb5561d" },
          lazy: { count: 322, sha256: "535324fa9854f943bbe383ee24421ba44ce6f59abf08e5f18c4e67cfb502a6ca" },
          data: { count: 5, sha256: "1b17ebc8234f6e3d55c22ff05558d614a66952df751a649fb6fa582fdcbed0ec" },
        },
        x64: {
          nonLazy: { count: 19, sha256: "99ca6fd434a011dc6feaff0b362fc8c0f49d07e16dfde1774c0a05cd9efa133d", local: 19 },
          lazy: { count: 323, sha256: "071ba324100e59c4598482a6aeba5dcefe38411a6623683cfcae88715cf89044" },
          data: { count: 5, sha256: "75eddc3ffc3d2f1f6c826b6e8eb5067da8f9a9ad3f09b19d39743683396adace" },
        },
      };
      if (!isDeepStrictEqual(observed.pointerBindings, expected[arch])) throw new Error("Unexpected Manyan pointer bindings");
    }
    const sbom = expectedPath
      ? regenerateValidatedDocument(binary, metadata, commit, await readObservation(expectedPath))
      : document(binary, metadata, commit, created);
    await mkdir(out, { recursive: false });
    await mkdir(join(out, "subject"));
    await writeFile(join(out, "subject", info.executable), binary, { flag: "wx", mode: 0o600 });
    await writeFile(join(out, "sbom.spdx.json"), JSON.stringify(sbom, null, 2) + "\n", { flag: "wx" });
    console.log(JSON.stringify({ ...metadata, imports: observed }));
  } finally { await rm(cache, { recursive: true, force: true }); }
}
if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) await main();
