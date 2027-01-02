import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { describe, expect, it } from "vitest";
import { builtin } from "../src/builtin.js";
import * as c from "../src/index.js";
import { leanInternals } from "../src/lean-prove.js";
import { terms } from "../src/lift.js";
import { machine, specify } from "../src/plain.js";
import { attach } from "../src/source.js";
import { proveMachine, selfTerm } from "../src/verification.js";

const lean = process.env.CHISEL_LEAN ?? "lean";
const withLean = spawnSync(lean, ["--version"]).status === 0 ? it : it.skip;

// What the source asks of JavaScript's own functions, in Lean: a whole number left of a division is worked out there, and what a text is asked is a function nothing is known of.
const State = c.object({ name: c.string(), n: c.int().min(-60).max(60), on: c.boolean() });
const Command = c.variants("type", { put: c.object({ text: c.string(), q: c.int().min(-60).max(60) }) });
const read = (body: string, laws: Readonly<Record<string, string>>) => {
  const made = (text: string) => new Function(`${attach(text, "written.js")}return written;`)() as never;
  const written = machine("written", { state: State, command: Command, initial: [{ name: "a", n: 0, on: false }], update: made(`const written = (s, command) => { ${body} };\n`) });
  return terms(specify(written, { invariants: made(`const written = { ${Object.entries(laws).map(([name, law]) => `${JSON.stringify(name)}: ${law}`).join(", ")} };\n`) })).specification;
};
const proving = (body: string, law: string, timeoutMs = 60_000) => proveMachine(read(body, { law }), { backend: "lean", lean, search: false, timeoutMs });

describe("what JavaScript's own functions answer, in Lean", () => {
  withLean.each([
    ["a remainder", "return { state: { ...s, n: command.q % 7 } };", "s => s.n > -7 && s.n < 7"],
    ["an even number kept even", "return { state: { ...s, n: command.q % 2 === 0 ? command.q : 0 } };", "s => s.n % 2 === 0"],
    ["a quotient rounded down", "return { state: { ...s, n: Math.floor(command.q / 10) } };", "s => s.n <= 6 && s.n >= -6"],
    ["a quotient rounded up, and cut off", "return { state: { ...s, n: Math.ceil(command.q / 10) - Math.trunc(command.q / 10) } };", "s => s.n === 0 || s.n === 1"],
    ["what is whole", "return { state: { ...s, n: Number.isInteger(command.q / 3) ? command.q : 0 } };", "s => s.n % 3 === 0"],
    ["the length of a text", "if (command.text.length > 20 || command.text.trim() === '') return { refused: 'no name' }; return { state: { ...s, name: command.text } };", "s => s.name.length <= 20"],
    ["a length written down", "return { state: { ...s, n: Math.min(command.text.length, 9) } };", "s => s.n >= 0 || s.n < -60"],
    ["a regular expression", "return /^[a-z]+$/.test(command.text) ? { state: { ...s, name: command.text } } : { refused: 'no name' };", "s => /^[a-z]+$/.test(s.name)"],
    ["a text in lower case", "const name = command.text.toLowerCase(); return { state: { ...s, on: name === 'x' ? true : s.on && name !== 'y' } };", "s => s.on || !s.on"],
  ])("proves %s", async (_, body, law) => {
    const proof = await proving(body, law);
    expect(proof.status, "reason" in proof ? proof.reason : "").toBe("proved");
  }, 120_000);

  withLean.each([
    ["a remainder of less than nought", "return { state: { ...s, n: command.q % 7 } };", "s => s.n >= 0"],
    ["a quotient rounded down", "return { state: { ...s, n: Math.floor(command.q / 10) * 10 - command.q } };", "s => s.n >= -8"],
    ["another regular expression", "return /^[a-z]+$/.test(command.text) ? { state: { ...s, name: command.text } } : { refused: 'no name' };", "s => /^[a-z]$/.test(s.name) || s.name === 'a'"],
    ["the length of another text", "return { state: { ...s, n: command.text.length === 3 ? 1 : 0, on: command.text.trim().length === 3 } };", "s => s.on === (s.n === 1)"],
  ])("does not prove what is not so: %s", async (_, body, law) => {
    expect((await proving(body, law, 15_000)).status).not.toBe("proved");
  }, 120_000);

  withLean("works a division out as JavaScript does", () => {
    const numbers = [-9007199254740991, -1000, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 999, 9007199254740991], by = [-7, -4, -3, -2, -1, 1, 2, 3, 4, 7, 1000];
    const asked = numbers.flatMap(a => by.flatMap(b => [["%", a % b] as const, ...(["floor", "ceil", "trunc"] as const).map(way => [`Math.${way}`, Math[way](a / b)] as const)].flatMap(([name, answer]) => [false, true].map(hidden => {
      // A divisor written as a number, and one a place holds.
      const scope = leanInternals.newScope(c.object({ by: c.int() }) as never), divisor = hidden ? selfTerm<{ by: number }>().by : b;
      const asks = name === "%" ? builtin("%", [a, divisor]) : builtin(name, [builtin("/", [a, divisor])]);
      return { asks: `(let «v_by» : Int := ${b < 0 ? `(${b})` : b}; ${leanInternals.expression(asks, scope)})`, answer: answer + 0 };
    }))));
    const dir = mkdtempSync(join(tmpdir(), "chisel-lean-"));
    try {
      const file = join(dir, "Divisions.lean");
      writeFileSync(file, "set_option linter.unusedVariables false\n" + asked.map(({ asks }) => `#eval (${asks} : Int)\n`).join(""));
      const answer = spawnSync(lean, [file], { encoding: "utf8", timeout: 100_000 });
      expect(`${answer.stdout}${answer.stderr}`.trim().split("\n").map(Number)).toStrictEqual(asked.map(({ answer }) => answer));
    } finally { rmSync(dir, { recursive: true }); }
  }, 120_000);

  withLean("is refused of what Lean has no text for", async () => {
    const proof = await proveMachine(read("return { state: { ...s, name: command.text.slice(0, 1) } };", { law: "s => s.name !== 'b' || s.on || !s.on" }), { backend: "lean", lean, search: false });
    expect(proof.status === "undetermined" && proof.reason).toContain("slice of a text, which JavaScript alone works out");
  }, 60_000);

  it("is refused of a function that throws of what is written beside what it is asked", () => {
    const scope = leanInternals.newScope(c.object({ n: c.int(), name: c.string() }) as never), held = selfTerm<{ n: number; name: string }>();
    expect(leanInternals.mayThrow(builtin("toFixed", [held.n, 101], ""), c.string() as never, scope)).toBe("JavaScript throws of what it is asked");
    expect(leanInternals.mayThrow(builtin("toFixed", [held.n, 100], ""), c.string() as never, scope)).toBeUndefined();
    expect(leanInternals.mayThrow(builtin("text localeCompare", [held.name, "a", "bad_tag"], 0), c.int() as never, scope)).toBe("JavaScript throws of what it is asked");
    expect(() => read("return { state: s };", { law: "s => s.name.localeCompare('a', 'bad_tag') >= -1" })).toThrow();
  });
});
