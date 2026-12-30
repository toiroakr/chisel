import { deflateRawSync } from "node:zlib";

/** A ZIP file holding the given members, laid out as the wheels on PyPI are. */
export function wheel(members: Readonly<Record<string, Buffer>>): Buffer {
  const locals: Buffer[] = [], centrals: Buffer[] = [];
  let at = 0;
  for (const [member, bytes] of Object.entries(members)) {
    const name = Buffer.from(member), compressed = deflateRawSync(bytes);
    const local = Buffer.alloc(30);
    local.writeUInt32LE(0x04034b50); local.writeUInt16LE(8, 8); local.writeUInt16LE(name.length, 26);
    const central = Buffer.alloc(46);
    central.writeUInt32LE(0x02014b50); central.writeUInt16LE(8, 10); central.writeUInt32LE(compressed.length, 20);
    central.writeUInt32LE(bytes.length, 24); central.writeUInt16LE(name.length, 28); central.writeUInt32LE(at, 42);
    locals.push(local, name, compressed); centrals.push(central, name);
    at += local.length + name.length + compressed.length;
  }
  const directory = Buffer.concat(centrals), end = Buffer.alloc(22), count = Object.keys(members).length;
  end.writeUInt32LE(0x06054b50); end.writeUInt16LE(count, 8); end.writeUInt16LE(count, 10);
  end.writeUInt32LE(directory.length, 12); end.writeUInt32LE(at, 16);
  return Buffer.concat([...locals, directory, end]);
}
