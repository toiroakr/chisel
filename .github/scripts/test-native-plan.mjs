import test from "node:test";
import assert from "node:assert/strict";
import { classifyNative, planNative, versionOnly } from "./native-plan.mjs";

const pkg = version => ({version, dependencies: {a: "1"}, scripts: {test: "vitest"}});
const lock = version => ({version, packages: {"": {version, dependencies: {a: "1"}}, "node_modules/a": {version: "1", integrity: "abc"}}});
const pair = () => ({before: {pkg: pkg("1"), lock: lock("1")}, after: {pkg: pkg("2"), lock: lock("2")}});
test("only reviewed non-runtime changes omit the native matrix", () => {
  assert.equal(classifyNative(["README.md", ".changeset/a.md", "licenses/zig-z3.txt", ".github/workflows/release.yml"]).native, false);
  assert.equal(classifyNative([".github/workflows/publish-z3-windows.yml", "scripts/publish-z3-windows.py", ".github/workflows/actions.lock"]).native, false);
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
test("delete/rename source is visible and malformed diff fails closed", () => {
  const base = "a".repeat(40);
  const run = (...args) => {
    if (args[0] === "merge-base") return "";
    assert.deepEqual(args, ["diff","--name-only","--no-renames","-z",base,"HEAD","--"]);
    return "src/rule.ts\0README.md\0";
  };
  assert.equal(planNative({event:"pull_request",base},run).native,true);
  assert.equal(planNative({event:"pull_request",base},(...args)=>args[0]==="merge-base"?"":"README.md").native,true);
  assert.equal(planNative({event:"pull_request",base},(...args)=>args[0]==="merge-base"?"":"README.md\0").native,false);
});
