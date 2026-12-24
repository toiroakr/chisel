import { readFileSync } from "node:fs";

// Intentionally require the reviewed, exact [tools] node string. A missing,
// ambiguous or unsupported pin must not silently accept setup-node's fallback.
const lines = readFileSync("mise.toml", "utf8").split(/\r?\n/);
const pins = [];
let section = "";
for (const line of lines) {
  const heading = /^\s*\[([^\]]+)\]\s*(?:#.*)?$/.exec(line);
  if (heading) {
    section = heading[1];
    continue;
  }
  if (section === "tools" && /^\s*node\s*=/.test(line)) {
    const exact = /^\s*node\s*=\s*"(\d+\.\d+\.\d+)"\s*(?:#.*)?$/.exec(line);
    if (!exact) throw new Error("Expected exact three-part mise Node pin");
    pins.push(exact[1]);
  }
}
if (pins.length !== 1 || process.version !== `v${pins[0]}`) {
  throw new Error(`Node runtime ${process.version} does not match one exact mise Node pin`);
}
console.log(`Verified mise Node runtime ${process.version}`);
