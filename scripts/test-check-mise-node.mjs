import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

const checker = fileURLToPath(new URL("./check-mise-node.mjs", import.meta.url));
const actual = process.version.slice(1);

function run(t, config) {
  const cwd = mkdtempSync(join(tmpdir(), "mise-node-pin-"));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  writeFileSync(join(cwd, "mise.toml"), config);
  return spawnSync(process.execPath, [checker], { cwd, encoding: "utf8" });
}

test("checks the actual Node runtime against the exact mise tools pin", t => {
  const result = run(t, `[tools]\r\nnode = "${actual}" # exact pin\r\n`);
  assert.equal(result.status, 0, result.stderr);
  assert.match(result.stdout, /Verified mise Node runtime/);
});

test("rejects a fallback runtime even if setup-node succeeds", t => {
  assert.notEqual(run(t, '[tools]\nnode = "0.0.0"\n').status, 0);
});

test("rejects missing, nonexact, duplicate or wrong-section pins", t => {
  for (const config of [
    "[tools]\n",
    '[tools]\nnode = "26"\n',
    `[tools]\nnode = "${actual}"\nnode = "${actual}"\n`,
    `[env]\nnode = "${actual}"\n`,
  ]) assert.notEqual(run(t, config).status, 0, config);
});
