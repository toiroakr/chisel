// Run: node --import tsx bench/expiry-pruning.ts
// Timings are observations on this host, not performance acceptance thresholds.
import { readFileSync } from "node:fs";
import * as c from "../src/index.js";
import { baselineImplementation } from "../examples/expiry-pruning/baseline.js";
import { expiryImplementation } from "../examples/expiry-pruning/decision.js";
import { deletionPlan } from "../examples/expiry-pruning/deletion.js";

const measurements = [
  ["baseline", baselineImplementation, "baseline.ts"],
  ["compact", expiryImplementation, "decision.ts"],
  ["conditional plan", deletionPlan, "deletion.ts"],
] as const;
const lines = (path: string) => readFileSync(new URL(`../examples/expiry-pruning/${path}`, import.meta.url), "utf8")
  .split("\n").filter(line => line.trim() && !line.trim().startsWith("//")).length;
for (const [name, implementation, path] of measurements) {
  c.verify(implementation); // warmup
  const times = [];
  let report: ReturnType<typeof c.verify> | undefined;
  for (let i = 0; i < 30; i++) {
    const start = performance.now();
    report = c.verify(implementation);
    times.push(performance.now() - start);
  }
  times.sort((a, b) => a - b);
  console.log(JSON.stringify({
    name, codeLines: lines(path), sharedCodecLines: lines("expiry.ts"),
    status: report?.status, decisions: report?.decisions,
    runs: times.length, medianMs: (times[14]! + times[15]!) / 2,
    minMs: times[0], maxMs: times.at(-1), node: process.version, platform: process.platform, arch: process.arch,
  }));
  if (report?.status !== "verified") process.exitCode = 1;
}
