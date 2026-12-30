import { createHash } from "node:crypto";
import { inflateRawSync } from "node:zlib";

const sha = (bytes: Uint8Array) => createHash("sha256").update(bytes).digest("hex");
/** One file of a wheel, pinned by size and SHA-256. */
export interface WheelMember {
  readonly member: string;
  readonly size: number;
  readonly hash: string;
}

// Read exactly one member of a digest-verified wheel, without extracting archive paths.
export function wheelMember(archive: Buffer, wanted: WheelMember, solver: string, what: string): Buffer {
  // The pinned wheels use the ordinary ZIP format with no archive comment.
  const end = archive.length - 22;
  if (end < 0 || archive.readUInt32LE(end) !== 0x06054b50 ||
      archive.readUInt16LE(end + 4) !== 0 || archive.readUInt16LE(end + 6) !== 0 ||
      archive.readUInt16LE(end + 8) !== archive.readUInt16LE(end + 10) ||
      archive.readUInt16LE(end + 20) !== 0) throw new Error(`Invalid ${solver} ZIP directory`);
  const start = archive.readUInt32LE(end + 16);
  if (start + archive.readUInt32LE(end + 12) !== end) throw new Error(`Invalid ${solver} ZIP directory size`);
  let answer: Buffer | undefined;
  let at = start;
  for (let i = 0; i < archive.readUInt16LE(end + 10); i++) {
    if (at + 46 > end || archive.readUInt32LE(at) !== 0x02014b50) throw new Error(`Invalid ${solver} ZIP entry`);
    const nameLength = archive.readUInt16LE(at + 28);
    const next = at + 46 + nameLength + archive.readUInt16LE(at + 30) + archive.readUInt16LE(at + 32);
    if (next > end) throw new Error(`Invalid ${solver} ZIP entry size`);
    const name = archive.toString("utf8", at + 46, at + 46 + nameLength);
    if (name === wanted.member) {
      const method = archive.readUInt16LE(at + 10);
      const compressed = archive.readUInt32LE(at + 20);
      const size = archive.readUInt32LE(at + 24);
      const offset = archive.readUInt32LE(at + 42);
      if (answer !== undefined || archive.readUInt16LE(at + 8) & 1 || size !== wanted.size ||
          offset + 30 > start || archive.readUInt32LE(offset) !== 0x04034b50 ||
          archive.readUInt16LE(offset + 8) !== method) throw new Error(`Invalid ${solver} binary entry`);
      const localName = archive.readUInt16LE(offset + 26);
      const data = offset + 30 + localName + archive.readUInt16LE(offset + 28);
      if (data + compressed > start || archive.toString("utf8", offset + 30, offset + 30 + localName) !== name) throw new Error(`Invalid ${solver} ZIP data`);
      const bytes = archive.subarray(data, data + compressed);
      answer = method === 0 ? bytes : method === 8 ? inflateRawSync(bytes, { maxOutputLength: wanted.size }) : undefined;
      if (answer === undefined || answer.length !== wanted.size || sha(answer) !== wanted.hash) throw new Error(`${solver} ${what} checksum mismatch`);
    }
    at = next;
  }
  if (at !== end || answer === undefined) throw new Error(`Missing ${solver} ${what}`);
  return answer;
}
