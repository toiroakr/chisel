import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as verification from "../src/verification.js";

const root = resolve(import.meta.dirname, "..");
const skill = readFileSync(resolve(root, "skills/chisel/SKILL.md"), "utf8");
const readme = readFileSync(resolve(root, "README.md"), "utf8");

describe("the agent skill", () => {
  it("is published with the package and has the front matter an agent reads", () => {
    expect(JSON.parse(readFileSync(resolve(root, "package.json"), "utf8")).files).toContain("skills");
    expect(skill).toMatch(/^---\nname: chisel\ndescription: .+\n---\n/);
  });

  it("answers which function declares an invariant, with a function that exists", () => {
    expect(skill).toContain("`invariant(name, state => condition)`");
    expect(typeof verification.invariant).toBe("function");
    expect(skill).toContain('invariant<number>("at most two"');
  });

  it("names every verification function it tells an agent to call", () => {
    const section = skill.match(/`@toiroakr\/chisel\/verification`: (.+)\./)![1]!;
    for (const [, name] of section.matchAll(/`(\w+)`/g)) expect(Object.keys(verification), name).toContain(name);
  });

  const workflow = c.machine("two steps", {
    state: c.int().min(0).max(2), command: c.enum(["go", "finish"] as const), initial: [0],
    update: (state, command) => ({
      state: c.choose(state.$lt(2), state.$plus(1), state),
      commands: c.choose(command.$eq("go"), ["finish" as const], [] as const),
    }),
  });
  const specified = (limit: number) => verification.specifyMachine(workflow, { invariants: [verification.invariant<number>("below", state => state.$lte(limit))] });

  it("explains each verdict checkMachine answers, with the status the code returns for it", () => {
    const answered = {
      held: verification.checkMachine(specified(2)).status,
      broken: verification.checkMachine(specified(1)).status,
      undetermined: verification.checkMachine(specified(2), { maxStates: 1 }).status,
    };
    for (const [status, got] of Object.entries(answered)) {
      expect(got).toBe(status);
      expect(skill).toContain(`- \`${status}\``);
    }
    expect(skill).toContain("- `mismatch`");
    expect(skill).toMatch(/`undetermined`[^\n]*never means `held`/);
  });

  it("says how to run a replay with the statuses replayMachine returns", async () => {
    let at = 0;
    const subject = (step: (state: number, command: unknown) => number) => ({
      reset: (state: number) => { at = state; },
      run: (command: unknown) => { at = step(at, command); },
      read: () => at,
    });
    const correct = subject((state, command) => c.runMachine(workflow, state, command as never).state as number);
    const results = {
      passed: (await verification.replayMachine(workflow, correct as never)).status,
      failed: (await verification.replayMachine(workflow, subject(state => state) as never)).status,
      undetermined: (await verification.replayMachine(workflow, correct as never, { maxReplays: 1 })).status,
    };
    for (const [status, got] of Object.entries(results)) {
      expect(got).toBe(status);
      expect(skill).toContain(`\`${status}\``);
    }
    expect(skill).toContain("replayMachine(machine, subject)");
    for (const part of ["reset", "run", "read"]) expect(skill).toContain(`\`${part}(`);
  });

  it("is linked from the README", () => {
    expect(readme).toContain("skills/chisel/SKILL.md");
  });
});
