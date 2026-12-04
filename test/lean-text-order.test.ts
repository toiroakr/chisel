import { spawnSync } from "node:child_process";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { compareText } from "../src/text.js";

const lean = process.env.CHISEL_LEAN ?? "lean";
const hasLean = spawnSync(lean, ["--version"]).status === 0;
const withLean = (name: string, body: () => Promise<void>) => (hasLean ? it : it.skip)(name, body, 180_000);

// Strings that tell UTF-16 order from code point order (astral against U+FF5E), NFC from NFD, and a prefix from a longer text.
const SAMPLES = ["", "a", "ab", "z", "é", "é", "éz", "～", "\u{1f600}", "퟿", "", "\u{10ffff}", "Ba", "B"];

const escape = (text: string) => `s [${[...text.normalize("NFC")].map(char => `0x${char.codePointAt(0)!.toString(16)}`).join(", ")}]`;

describe("Lean's order of text is chisel's compareText", () => {
  withLean("agrees on every pair of strings with astral characters, combining marks and prefixes", async () => {
    const pairs = SAMPLES.flatMap(left => SAMPLES.map(right => [left, right] as const));
    const source = [
      "def s (l : List Nat) : String := String.ofList (l.map Char.ofNat)",
      ...pairs.map(([left, right]) => `#eval (if ${escape(left)} < ${escape(right)} then "<" else if ${escape(left)} = ${escape(right)} then "=" else ">")`),
    ].join("\n");
    const run = spawnSync(lean, ["--stdin"], { input: source, encoding: "utf8" });
    expect(run.status).toBe(0);
    const answers = run.stdout.trim().split("\n").map(line => line.replaceAll('"', ""));
    const expected = pairs.map(([left, right]) => ({ "-1": "<", "0": "=", "1": ">" })[String(compareText(left, right))]);
    expect(answers).toStrictEqual(expected);
    // JavaScript's own `<` is a different order on these: the pair that made the refusal necessary.
    expect("\u{1f600}" < "～").toBe(true);
    expect(compareText("\u{1f600}", "～")).toBe(1);
  });
});

const Pair = c.object({ a: c.string(), b: c.string() });
type Pair = c.Infer<typeof Pair>;
const ordered = (update: (state: c.TermOf<Pair>) => unknown, initial: Pair = { a: "a", b: "b" }) => v.specifyMachine(c.machine("ordered", {
  state: Pair, command: c.boolean(), initial: [initial], update,
} as never), { invariants: [c.invariant<Pair>("a before b", state => state.a.$lt(state.b))] });

describe("the Lean backend reads the order of strings", () => {
  withLean("proves an invariant a < b that every command keeps", async () => {
    const proof = await v.proveMachine(ordered(state => ({ state: { a: state.a, b: state.b } })), { backend: "lean", lean, search: false });
    expect(proof.obligations.find(item => item.name === "a before b")).toMatchObject({ status: "proved" });
  });

  withLean("breaks it with a trace where a command writes the strings the other way round", async () => {
    const proof = await v.proveMachine(ordered(() => ({ state: { a: "b", b: "a" } })), { backend: "lean", lean });
    expect(proof.status).toBe("broken");
    expect(JSON.stringify(proof)).toMatch(/"a":"b"/);
  });

  withLean("reads an enum and a literal, and the other three operators", async () => {
    const Levels = c.object({ level: c.enum(["low", "mid", "high"]), floor: c.literal("a") });
    const declaration = c.machine("levels", {
      state: Levels, command: c.boolean(), initial: [{ level: "mid", floor: "a" }], update: (state: c.TermOf<c.Infer<typeof Levels>>) => ({ state: { level: state.level, floor: state.floor } }),
    } as never);
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants: [
      c.invariant<c.Infer<typeof Levels>>("not above", state => state.level.$lte("mid").$or(state.level.$gt("mid")).$and(state.floor.$gte("a").$or(state.floor.$lt("a")))),
    ] }), { backend: "lean", lean, search: false });
    expect(proof.obligations.find(item => item.name === "not above")).toMatchObject({ status: "proved" });
  });

  it("still refuses a rawString, with the reason, before asking Lean", async () => {
    const Raw = c.object({ a: c.rawString(), b: c.rawString() });
    const declaration = c.machine("raw", {
      state: Raw, command: c.boolean(), initial: [{ a: "a", b: "b" }], update: (state: c.TermOf<c.Infer<typeof Raw>>) => ({ state }),
    } as never);
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants: [c.invariant<c.Infer<typeof Raw>>("raw order", state => state.a.$lt(state.b))] }), { backend: "lean", lean: "/nonexistent/lean", search: false });
    const item = proof.obligations.find(entry => entry.name === "raw order")!;
    expect(item.status).toBe("undetermined");
    expect(item.reason).toMatch(/rawString/);
  });
});
