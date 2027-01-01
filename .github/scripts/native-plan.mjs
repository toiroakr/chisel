// Fail closed: the only PRs that omit the native matrix are those whose entire
// diff is known to be unrelated to native execution. Unknown paths, toolchain
// changes, tests, source, build logic and CI policy changes all run the matrix.
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const metadataOnly = new Set([
  "README.md", "CHANGELOG.md",
  "docs/agent-entry.md", "docs/array-index.md", "docs/lean-benchmark.md",
  "docs/lean-core.md", "docs/lean-unbounded.md", "docs/proof-backends.md",
  "docs/verification-audit.md", "docs/development.md",
  ...["analysis", "behaviors", "commands", "entry-points", "explaining", "lean-proofs", "machine-proofs", "machines", "real-code", "searching"]
    .map(name => `docs/guide/${name}.md`),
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
  return { native: false, reason: "only reviewed document, notice, or version metadata paths changed" };
}
const git = (...args) => execFileSync("git", args, { encoding: "utf8", maxBuffer: 32 * 1024 * 1024 });
export function planNative({ event, base, head = "HEAD" }, run = git) {
  if (event !== "pull_request") return { native: true, reason: "full main/manual run" };
  if (!/^[a-f0-9]{40}$/.test(base ?? "")) return { native: true, reason: "missing base SHA" };
  try {
    run("merge-base", "--is-ancestor", base, head);
    // Inspect modes as well as paths; a metadata-looking executable, symlink,
    // submodule or a newly created fixed allowlist path is not reviewed data.
    // Disable rename detection so a move from runtime to docs exposes deletion.
    const output = run("diff", "--raw", "--no-abbrev", "--no-renames", "-z", base, head, "--");
    if (output && !output.endsWith("\0")) return { native: true, reason: "invalid diff" };
    const entries = output ? output.slice(0, -1).split("\0") : [];
    if (entries.length % 2) return { native: true, reason: "invalid diff" };
    const paths = [];
    for (let i = 0; i < entries.length; i += 2) {
      const record = /^:(100644|000000) (100644|000000) [0-9a-f]{40} [0-9a-f]{40} ([AMD])$/.exec(entries[i]);
      const path = entries[i + 1];
      if (!record || !path) return { native: true, reason: "non-regular file or invalid diff" };
      const [, before, after, status] = record;
      if ((status === "M" && (before !== "100644" || after !== "100644")) ||
          (status === "A" && (before !== "000000" || after !== "100644")) ||
          (status === "D" && (before !== "100644" || after !== "000000")))
        return { native: true, reason: "invalid file mode transition" };
      if (status !== "M" && (metadataOnly.has(path) || packageFiles.has(path) || path === "licenses/README.md"))
        return { native: true, reason: "fixed reviewed path added or removed" };
      paths.push(path);
    }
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
