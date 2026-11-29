// Whether a change to package-lock.json reaches what the published package installs: an entry
// npm does not mark `dev` (the package itself, its dependencies and theirs) added, removed or
// moved to another version. Usage: node runtime-lock-changed.mjs <before> <after>; prints
// `true` or `false`.
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

export function runtimeEntries(lock) {
  const entries = new Map();
  for (const [path, entry] of Object.entries(lock.packages ?? {})) {
    if (entry.dev === true) continue;
    entries.set(path, path === "" ? JSON.stringify([entry.dependencies ?? {}, entry.optionalDependencies ?? {}]) : `${entry.version}|${entry.resolved ?? ""}|${entry.integrity ?? ""}`);
  }
  return entries;
}

export function runtimeChanged(before, after) {
  const [a, b] = [runtimeEntries(before), runtimeEntries(after)];
  if (a.size !== b.size) return true;
  for (const [path, value] of a) if (b.get(path) !== value) return true;
  return false;
}

if (process.argv[1] !== undefined && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [before, after] = process.argv.slice(2).map(file => JSON.parse(readFileSync(file, "utf8")));
  console.log(String(runtimeChanged(before, after)));
}
