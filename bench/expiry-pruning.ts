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
// Prewarm every implementation equally, then rotate execution order so
// each has the same number of measurements in each position.
for (const [, implementation] of measurements) {
  for (let i = 0; i < 5; i++) c.verify(implementation);
}
const samples = measurements.map(() => ({ times: [] as number[], report: undefined as ReturnType<typeof c.verify> | undefined }));
for (let round = 0; round < 30; round++) {
  for (let offset = 0; offset < measurements.length; offset++) {
    const index = (round + offset) % measurements.length;
    const implementation = measurements[index]![1];
    const sample = samples[index]!;
    const start = performance.now();
    sample.report = c.verify(implementation);
    sample.times.push(performance.now() - start);
  }
}
for (const [index, [name, , path]] of measurements.entries()) {
  const { times, report } = samples[index]!;
  times.sort((a, b) => a - b);
  console.log(JSON.stringify({
    name, codeLines: lines(path), sharedCodecLines: lines("expiry.ts"),
    status: report?.status, decisions: report?.decisions,
    runs: times.length, medianMs: (times[14]! + times[15]!) / 2,
    minMs: times[0], maxMs: times.at(-1), node: process.version, platform: process.platform, arch: process.arch,
  }));
  if (report?.status !== "verified") process.exitCode = 1;
}
