// Fail closed: the only PRs that omit the native matrix are those whose entire
// diff is known to be unrelated to native execution. Unknown paths, toolchain
// changes, tests, source, build logic and CI policy changes all run the matrix.
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const metadataOnly = new Set([
  "README.md", "CHANGELOG.md",
  "docs/agent-entry.md", "docs/array-index.md", "docs/lean-benchmark.md",
  "docs/lean-core.md", "docs/lean-unbounded.md", "docs/proof-backends.md",
  "docs/verification-audit.md", "docs/souther-comparison.html",
  ".github/workflows/release.yml",
  ".github/workflows/publish-manyan-windows.yml",
  ".github/workflows/publish-z3-windows.yml",
  ".github/workflows/actions.lock",
  "scripts/publish-ci.sh", "scripts/publish-manyan-windows.sh",
  "scripts/prepare-manyan-attestation.sh", "scripts/publish-z3-windows.py",
  "scripts/package-release-state.py", "scripts/test_manyan_publication.py",
  "scripts/test_publish_z3_windows.py",
]);
const packageFiles = new Set(["package.json", "package-lock.json"]);

// Deep equality independent of JSON key order; preserve array order and all
// dependency metadata (including dev dependencies and integrity).
function canonical(value) {
  if (Array.isArray(value)) return value.map(canonical);
  if (value !== null && typeof value === "object") {
    return Object.fromEntries(Object.keys(value).sort().map(key => [key, canonical(value[key])]));
  }
  return value;
}
function withoutVersion(input, lock) {
  const result = structuredClone(input);
  delete result.version;
  if (lock && result.packages?.[""]) delete result.packages[""].version;
  return JSON.stringify(canonical(result));
}

export function versionOnly(before, after) {
  const [a, b, al, bl] = [before.pkg, after.pkg, before.lock, after.lock];
  if (![a, b, al, bl].every(x => x && typeof x === "object")) return false;
  if (![a, b].every(x => typeof x.version === "string")) return false;
  if (a.version !== al.version || a.version !== al.packages?.[""]?.version ||
      b.version !== bl.version || b.version !== bl.packages?.[""]?.version) return false;
  return withoutVersion(a, false) === withoutVersion(b, false) &&
    withoutVersion(al, true) === withoutVersion(bl, true);
}

export function classifyNative(paths, packagePair) {
  // An empty/ambiguous comparison is not evidence that native testing is safe to omit.
  if (!paths.length) return { native: true, reason: "empty diff" };
  for (const path of paths) {
    if (packageFiles.has(path)) {
      if (!packagePair || !versionOnly(packagePair.before, packagePair.after))
        return { native: true, reason: "package/dependency change" };
      continue;
    }
    if (metadataOnly.has(path) || /^\.changeset\/[^/]+\.md$/.test(path) ||
        /^licenses\/[^/]+\.txt$/.test(path) || path === "licenses/README.md") continue;
    return { native: true, reason: "runtime, test, build, CI policy, or unclassified path" };
  }
  return { native: false, reason: "only reviewed metadata, notice, or publication paths changed" };
}
const git = (...args) => execFileSync("git", args, { encoding: "utf8", maxBuffer: 32 * 1024 * 1024 });
export function planNative({ event, base, head = "HEAD" }, run = git) {
  if (event !== "pull_request") return { native: true, reason: "full main/manual run" };
  if (!/^[a-f0-9]{40}$/.test(base ?? "")) return { native: true, reason: "missing base SHA" };
  try {
    run("merge-base", "--is-ancestor", base, head);
    // Disable rename detection so a move from runtime to docs cannot hide a deletion.
    const output = run("diff", "--name-only", "--no-renames", "-z", base, head, "--");
    if (output && !output.endsWith("\0")) return { native: true, reason: "invalid diff" };
    const paths = output.split("\0").filter(Boolean);
    let packagePair;
    if (paths.some(p => packageFiles.has(p))) {
      const read = ref => ({
        pkg: JSON.parse(run("show", ref + ":package.json")),
        lock: JSON.parse(run("show", ref + ":package-lock.json")),
      });
      packagePair = { before: read(base), after: read(head) };
    }
    return classifyNative(paths, packagePair);
  } catch {
    return { native: true, reason: "diff or metadata unavailable" };
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const { native, reason } = planNative({ event: process.env.EVENT, base: process.env.BASE });
  console.log("native=" + native);
  console.log("reason=" + reason);
}
