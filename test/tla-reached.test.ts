import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { machine, specify } from "../src/plain.js";
import { terms } from "../src/lift.js";
import { attach } from "../src/source.js";
import { sharedValues } from "../src/tla-shared.js";
import { validateTranslation } from "../src/tla-validate.js";
import * as v from "../src/verification.js";

// A machine whose state has no bound of its own, so that the states TLC is given are those it reaches.
const Line = c.object({ of: c.enum(["a", "b"]), paid: c.int() });
const State = c.object({ open: c.object({ lines: c.array(Line), note: Line.optional() }).optional(), log: c.array(c.object({ what: c.enum(["opened", "added", "taken"]), line: Line.optional() })) });
const Command = c.variants("type", { open: c.object({}), add: c.object({ line: c.object({ of: c.enum(["a", "b"]), paid: c.int().min(1).max(2) }) }), take: c.object({ of: c.enum(["a", "b"]) }) });

const source = (limit: number) => `const update = (state, command) => {
  const open = state.open;
  if (command.type === "open") return open ? { state } : { state: { ...state, open: { lines: [] }, log: [{ what: "opened" }] } };
  if (!open) return { state };
  const next = (lines, what, line) => ({ state: { ...state, open: { ...open, lines, note: line }, log: [...state.log, { what, line }] } });
  switch (command.type) {
    case "add": return open.lines.length < 2 && state.log.length < ${limit} ? next([...open.lines, command.line], "added", command.line) : { state };
    case "take": {
      const at = open.lines.findIndex(line => line.of === command.of);
      return at < 0 || state.log.length >= 3 ? { state } : next(open.lines.filter((_, index) => index !== at), "taken");
    }
  }
};
const sum = lines => lines.reduce((total, line) => total + line.paid, 0);
const full = state => !!state.open && sum(state.open.lines) >= 4;
const few = state => state.log.length <= 3;
const pairs = state => { const all = state.open ? state.open.lines.map(line => ({ what: "added", line })) : []; return all.length <= 2; };
const taken = state => state.log.some(item => item.what === "taken" && item.line === undefined);
`;
function spec(limit = 3) {
  const read = new Function(`${attach(source(limit), "written.js")}return { update, few, full, pairs, taken };`)() as Record<string, never>;
  return terms(specify(machine("open lines", { state: State, command: Command, initial: [{ log: [] }], update: read.update! }),
    { invariants: { few: read.few!, pairs: read.pairs! }, reaches: { full: read.full!, taken: read.taken! } })).specification;
}

describe("a state with no bound, in TLA+", { timeout: 60_000 }, () => {
  it("is checked over the states the machine reaches, which are those checkMachine finds", async () => {
    const mine = v.checkMachine(spec()), theirs = await v.checkMachineTla(spec());
    expect(mine.status).toBe("held");
    expect(theirs, theirs.reason).toMatchObject({ status: "held", validation: { status: "validated" }, module: { states: mine.states } });
    expect(theirs.reached?.map(goal => goal.status)).toStrictEqual(mine.reached?.map(goal => goal.status));
  });

  it("finds the law a mistake breaks", async () => {
    expect(v.checkMachine(spec(4)).status).toBe("broken");
    expect(await v.checkMachineTla(spec(4))).toMatchObject({ status: "broken", reason: "few" });
  });

  it("is a step TypeScript does not take where TLC leaves the states that are reached", async () => {
    const good = spec(), module = v.toTla(good);
    const wrong = { ...module, source: module.source.replace("Len(s.log) < 3", "Len(s.log) < 4") };
    expect(wrong.source).not.toBe(module.source);
    expect(await validateTranslation(good, wrong)).toMatchObject({ kind: "mismatch" });
  });
});

describe("values named once for the checker", () => {
  const record = '[a |-> <<1, (-2)>>, b |-> "]{\\"<<1, 2>>"]';
  const filler = Array.from({ length: 4000 }, (_, index) => `<<${index}, ${record}>>`).join(", ");
  const source = ["---- MODULE M ----", "EXTENDS Integers, Sequences", "CONSTANT Null", "VARIABLE s", `All == {${filler}}`,
    "F(x, y) == [i \\in {1} |-> <<x, y>>]", "G == [p \\in {1, 2} \\X {3, 4} |-> p[1]][1, 3] + F(1, 3)[1][2] + [p \\in {1, 2} \\X {3, 4} |-> p[1]][1, 3]", "===="].join("\n");

  it("says the same when the names are written out", () => {
    const shared = sharedValues(source);
    expect(shared.length).toBeLessThan(source.length / 2);
    const names = [...shared.matchAll(/^(Shared\d+) == (.*)\n/gm)];
    let whole = shared.replace(/^Shared\d+ == .*\n/gm, "");
    for (const [, name, text] of names.reverse()) whole = whole.replace(new RegExp(`\\b${name}\\b`, "g"), () => text!);
    expect(whole).toBe(source);
    // Only whole values are named: neither where a function is read nor what holds a variable.
    expect(shared).toContain("<<x, y>>");
    expect(shared).toContain("[1, 3]");
  });
  it("takes a group of any length", () => {
    const long = ["CONSTANT Null", `A == <<${Array.from({ length: 200_000 }, (_, index) => `x${index}`).join(", ")}>>`, `B == [${"p, ".repeat(200_000)}p]`].join("\n");
    expect(sharedValues(long)).toContain("x199999>>");
  });
  it("leaves a short module, and one with names like its own, as they are", () => {
    expect(sharedValues("CONSTANT Null\nA == <<1, 2>>")).toBe("CONSTANT Null\nA == <<1, 2>>");
    const taken = source.replace("F(x", "Shared0(x");
    expect(sharedValues(taken)).toBe(taken);
  });
});
