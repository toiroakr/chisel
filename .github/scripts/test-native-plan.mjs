import test from "node:test";
import assert from "node:assert/strict";
import { classifyNative, planNative, versionOnly } from "./native-plan.mjs";

const pkg = version => ({version, dependencies: {a: "1"}, scripts: {test: "vitest"}});
const lock = version => ({version, packages: {"": {version, dependencies: {a: "1"}}, "node_modules/a": {version: "1", integrity: "abc"}}});
const pair = () => ({before: {pkg: pkg("1"), lock: lock("1")}, after: {pkg: pkg("2"), lock: lock("2")}});
test("only reviewed non-runtime changes omit the native matrix", () => {
  assert.equal(classifyNative(["README.md", ".changeset/a.md", "licenses/zig-z3.txt"]).native, false);
  for (const path of [".github/workflows/release.yml", ".github/workflows/publish-manyan-windows.yml",
    ".github/workflows/publish-z3-windows.yml", ".github/workflows/actions.lock", "scripts/publish-ci.sh",
    "scripts/publish-manyan-windows.sh", "scripts/publish-manyan-windows.py",
    "scripts/prepare-manyan-attestation.sh", "scripts/publish-z3-windows.py", "scripts/package-release-state.py",
    "scripts/test_manyan_publication.py", "scripts/test_publish_manyan_windows.py", "scripts/test_publish_z3_windows.py", "docs/souther-comparison.html"])
    assert.equal(classifyNative([path]).native, true, path);
  for (const path of ["src/z3-download.ts", "src/manyan-windows.json", "src/rule.ts", "test/native-z3.test.ts", "test/support/x.ts", "scripts/zig-requirements.txt", "scripts/build-manyan-windows.py", "scripts/verify-z3-windows-guid-exclusion.py", "tsconfig.json", ".github/workflows/check.yml", ".github/scripts/native-plan.mjs", "docs/new.ts", "unknown"]) {
    assert.equal(classifyNative(["README.md", path]).native, true, path);
  }
  assert.equal(classifyNative([]).native, true);
});
test("version-only release metadata is not a runtime dependency change", () => {
  assert.equal(classifyNative(["package.json", "package-lock.json", "CHANGELOG.md"], pair()).native, false);
  for (const mutate of [
    p => {p.after.pkg.dependencies.a = "2"},
    p => {p.after.lock.packages["node_modules/a"].integrity = "changed"},
    p => {p.after.pkg.scripts.test = "changed"},
    p => {p.after.lock.packages[""].version = "3"},
    p => {p.after.lock.packages["node_modules/dev"] = {version:"1",dev:true}},
  ]) { const p = pair(); mutate(p); assert.equal(versionOnly(p.before, p.after), false); }
  assert.equal(classifyNative(["package.json"]).native, true);
});
test("main/manual/missing base/diff error all require native", () => {
  const bad = () => {throw Error("unexpected")};
  for (const event of ["push", "workflow_dispatch", "unknown"]) assert.equal(planNative({event}, bad).native, true);
  assert.equal(planNative({event:"pull_request",base:"bad"}, bad).native, true);
  assert.equal(planNative({event:"pull_request",base:"a".repeat(40)}, bad).native, true);
});
const base = "a".repeat(40);
const raw = (path, before = "100644", after = "100644", status = "M") =>
  `:${before} ${after} ${"b".repeat(40)} ${"c".repeat(40)} ${status}\0${path}\0`;
const diffRun = output => (...args) => {
  if (args[0] === "merge-base") return "";
  assert.deepEqual(args, ["diff", "--raw", "--no-abbrev", "--no-renames", "-z", base, "HEAD", "--"]);
  return output;
};
const planned = output => planNative({event:"pull_request",base}, diffRun(output)).native;
test("delete/rename source is visible and malformed diff fails closed", () => {
  assert.equal(planned(raw("src/rule.ts", "100644", "000000", "D") + raw("README.md")), true);
  assert.equal(planned(raw("README.md").slice(0,-1)), true);
  assert.equal(planned(raw("README.md")), false);
});
test("new fixed paths, symlinks and executable modes fail closed", () => {
  assert.equal(planned(raw("README.md", "000000", "100644", "A")), true);
  assert.equal(planned(raw("README.md", "100644", "000000", "D")), true);
  assert.equal(planned(raw("README.md", "100644", "100755", "M")), true);
  assert.equal(planned(raw("licenses/new.txt", "000000", "120000", "A")), true);
  assert.equal(planned(raw(".changeset/new.md", "000000", "100644", "A")), false);
  assert.equal(planned(raw("licenses/new.txt", "000000", "100644", "A")), false);
  assert.equal(planned(raw("docs/new.md", "000000", "100644", "A")), true);
});
