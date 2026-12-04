import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { describe, expect, it } from "vitest";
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

  it("explains each verdict model-check can print, as the code names them", () => {
    for (const status of ["held", "broken", "undetermined", "mismatch"]) expect(skill).toContain(`- \`${status}\``);
    expect(skill).toMatch(/`undetermined`[^\n]*never means `held`/);
  });

  it("says how to run a replay with the statuses replayMachine returns", () => {
    expect(skill).toContain("replayMachine(machine, subject)");
    for (const status of ["passed", "failed", "undetermined"]) expect(skill).toContain(`\`${status}\``);
    for (const part of ["reset", "run", "read"]) expect(skill).toContain(`\`${part}(`);
  });

  it("is linked from the README", () => {
    expect(readme).toContain("skills/chisel/SKILL.md");
  });
});
