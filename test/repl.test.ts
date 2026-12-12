import { readFileSync, readdirSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { resolve } from "node:path";
import { runCommand } from "@politty/zod";
import { describe, expect, it } from "vitest";
import { cli } from "../src/cli.js";
import { runRepl } from "../src/repl.js";
import { orderMachine } from "../examples/order-machine.js";
import { replOrder } from "./fixtures/repl-order.spec.js";

const root = fileURLToPath(new URL("..", import.meta.url));

async function session(lines: readonly string[], specification = true) {
  const out: string[] = [];
  const err: string[] = [];
  async function* input() { yield* lines; }
  const failures = await runRepl({ machine: orderMachine, ...(specification ? { specification: replOrder } : {}) }, input(), text => out.push(text), text => err.push(text));
  return { out, err, failures };
}

describe("chisel repl", () => {
  it("prints the states run-machine prints for the same commands, and back returns to the one before", async () => {
    const submit = '{"type":"submit"}';
    const byHand = await runCommand(cli, ["run-machine", resolve(root, "examples/order-machine.ts"), "--state", '{"phase":"draft","ordered":2,"received":0}', "--command", submit], { captureLogs: true });
    const expected = byHand.logs.entries.map(entry => entry.message).join("\n");
    const { out, failures } = await session(["init", `step ${submit}`, "state", "back", "state"]);
    expect(failures).toBe(0);
    expect(out[0]).toBe(JSON.stringify({ phase: "draft", ordered: 2, received: 0 }, undefined, 2));
    expect(out[1]).toBe(expected);
    expect(JSON.parse(out[2]!)).toStrictEqual({ phase: "issued", ordered: 2, received: 0 });
    expect(out[3]).toBe(out[0]);
    expect(out[4]).toBe(out[0]);
  });

  it("lists each command with what its precondition says in the current state", async () => {
    const { out } = await session(["init", "commands", 'step {"type":"submit"}', "commands"]);
    expect(out.filter(line => line.includes("  "))).toContain('{"type":"allocate"}  refused');
    expect(out.slice(-4)).toStrictEqual(['{"type":"submit"}  no precondition', '{"type":"allocate"}  refused', '{"type":"receive","units":1}  accepted', '{"type":"receive","units":2}  accepted']);
  });

  it("says which invariants hold now", async () => {
    const { out } = await session(["init", "invariants", `init {"phase":"draft","ordered":1,"received":2}`, "invariants"]);
    expect(out.filter(line => line.startsWith("cannot receive"))).toStrictEqual(["cannot receive more than ordered: holds", "cannot receive more than ordered: fails"]);
  });

  it("finds the shortest commands from the current state to a reach goal", async () => {
    const { out } = await session(["init", "reach fully received", 'step {"type":"submit"}', "reach fully received", "reach never"]);
    expect(out.filter(line => line.startsWith("fully received") || line.startsWith("never"))).toStrictEqual([
      'fully received: reached after {"type":"submit"} {"type":"receive","units":2}',
      'fully received: reached after {"type":"receive","units":2}',
      "never: unreached",
    ]);
  });

  it("applies the effects a step is told to fail", async () => {
    const out: string[] = [];
    async function* input() { yield* ["init", "step deploy --fail runScript"]; }
    const { deploy } = await import("./fixtures/effects-machine.js");
    await runRepl({ machine: deploy as never }, input(), text => out.push(text), () => undefined);
    expect(JSON.parse(out[1]!).steps[0].performed).toStrictEqual([{ name: "writeLabel", outcome: "succeeded" }, { name: "runScript", outcome: "failed" }]);
  });

  it("reports a mistake, keeps the session and counts it", async () => {
    const { out, err, failures } = await session(["state", "init", "back", "step nonsense", "reach", "bogus", "# a comment", "", "state"]);
    expect(failures).toBe(5);
    expect(err[0]).toContain("No state yet");
    expect(err).toContain("error: Nothing to go back to");
    expect(err.at(-1)).toContain("Unknown command bogus");
    expect(JSON.parse(out.at(-1)!)).toStrictEqual({ phase: "draft", ordered: 2, received: 0 });
  });

  it("keeps running without a specification and says what it lacks", async () => {
    const { out, err } = await session(["init", "invariants", "reach x"], false);
    expect(out.at(-1)).toBe("No invariants declared");
    expect(err[0]).toContain("No reach goals declared");
  });

  it("reads a scripted session from stdin through the executable", () => {
    const result = spawnSync(process.execPath, ["--import", "tsx", "src/cli.ts", "repl", "test/fixtures/repl-order.spec.ts"], { cwd: root, encoding: "utf8", input: 'init\nstep {"type":"submit"}\nback\nquit\nstate\n' });
    expect(result.status).toBe(0);
    expect(result.stdout.match(/"phase": "draft"/g)).toHaveLength(3);
    expect(result.stdout).toContain('"phase": "issued"');
  }, 30_000);

  it("exits 1 when a command of the session failed", () => {
    const result = spawnSync(process.execPath, ["--import", "tsx", "src/cli.ts", "repl", "test/fixtures/repl-order.spec.ts"], { cwd: root, encoding: "utf8", input: "state\n" });
    expect(result.status).toBe(1);
    expect(result.stderr).toContain("No state yet");
  }, 30_000);

  it("is imported by the CLI alone, so no library entry bundles it", () => {
    const importers = readdirSync(resolve(root, "src"), { recursive: true, withFileTypes: true })
      .filter(entry => entry.isFile() && entry.name.endsWith(".ts"))
      .map(entry => resolve(entry.parentPath, entry.name))
      .filter(file => /from "\.\/repl\.js"/.test(readFileSync(file, "utf8")));
    expect(importers.map(file => file.slice(root.length))).toStrictEqual(["src/cli.ts"]);
  });
});

describe("chisel repl, the way a line is read", () => {
  it("undoes an init, reads #<index> as an initial state, and keeps --fail inside a command text", async () => {
    const { out, err } = await session(["init", 'init {"phase":"issued","ordered":2,"received":1}', "back", "init #5", "toString", "constructor"]);
    expect(JSON.parse(out[2]!).phase).toBe("draft");
    expect(err).toStrictEqual(["error: No initial state #5; there are 1", "error: Unknown command toString. Type help", "error: Unknown command constructor. Type help"]);
  });

  it("reads options from the end of a step only", async () => {
    const { err } = await session(["init", 'step {"type":"x --fail a"}']);
    expect(err[0]).not.toContain("--fail");
  });
});
