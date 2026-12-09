import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import * as lean from "../src/lean/index.js";

// Two cases of the input: `expired` is decided by a model that chooses, `pending` by a model that does not,
// `gone` has no case written at all, and `legacy` is decided by code the table cannot read.
const Input = c.variants("kind", {
  expired: c.object({ big: c.boolean() }),
  pending: c.object({}).describe("the expiry is still ahead"),
  gone: c.object({}),
  legacy: c.object({}),
});
const decide = c.behavior("decide", {
  input: Input,
  result: c.enum(["delete", "keep"] as const),
  effects: c.variants("kind", {}),
});
const complete = c.implement(decide, {
  cases: {
    expired: c.model("expired", input => ({ result: c.choose(input.big.$eq(true), "delete" as const, "keep" as const), effects: [] })),
    pending: c.model("pending", () => ({ result: "keep" as const, effects: [] })),
    gone: c.todo("not decided"),
    legacy: c.action("legacy", { run: () => ({ result: "keep" as const, effects: [] }) }),
  },
});
// `implement` insists on every case, so a case that is not written is removed afterwards.
const { gone: _gone, ...written } = complete.cases;
const implementation = { ...complete, cases: written } as typeof complete;
const examples = c.examples(decide, {
  bigOne: { given: { kind: "expired", big: true }, expect: { result: "delete", effects: [] } },
  waiting: { given: { kind: "pending" }, expect: { result: "keep", effects: [] } },
  old: { given: { kind: "legacy" }, expect: { result: "keep", effects: [] } },
});
const specification = c.spec("decide", { implementation, examples });

describe("decisionTable", () => {
  it("writes one row per way of a model, with its condition and result", () => {
    const table = v.decisionTable(specification);
    const expired = table.rows.filter(row => row.inputCase === "expired");
    expect(expired.map(row => row.condition)).toStrictEqual(["$.big == true holds", "$.big == true fails"]);
    expect(expired.map(row => row.result)).toStrictEqual(['"delete"', '"keep"']);
    expect(table.rows.find(row => row.inputCase === "pending")?.condition).toBe("the expiry is still ahead");
    expect(table.rows.find(row => row.inputCase === "pending")?.result).toBe('"keep"');
  });

  it("shows the description a case of the lean root carries as its condition", () => {
    const only = lean.behavior("leanOnly", { input: lean.variants("kind", { plain: lean.describe(lean.object({}), "the expiry is still ahead") }), result: lean.enum(["keep"] as const), effects: lean.variants("kind", {}) });
    const table = v.decisionTable(c.spec("leanOnly", { implementation: c.implement(only as never, { cases: { plain: c.model("plain", () => ({ result: "keep" as const, effects: [] })) } } as never), examples: c.examples(only as never, {}) }) as never);
    expect(table.rows[0]?.condition).toBe("the expiry is still ahead");
  });

  it("keeps the placeholder for a case nothing describes", () => {
    const only = c.behavior("only", { input: c.variants("kind", { plain: c.object({}) }), result: c.enum(["keep"] as const), effects: c.variants("kind", {}) });
    const table = v.decisionTable(c.spec("only", { implementation: c.implement(only, { cases: { plain: c.model("plain", () => ({ result: "keep" as const, effects: [] })) } }), examples: c.examples(only, {}) }));
    expect(table.rows[0]?.condition).toBe("any input of this case");
  });

  it("writes an object result as field = value and shows effects only when there are some", () => {
    const rich = c.behavior("rich", { input: c.variants("kind", { go: c.object({}) }), result: c.object({ verdict: c.enum(["keep"] as const) }), effects: c.variants("kind", { note: c.object({}) }) });
    const table = v.decisionTable(c.spec("rich", { implementation: c.implement(rich, { cases: { go: c.model("go", () => ({ result: { verdict: "keep" as const }, effects: [] })) }, controls: { note: c.todo("later") } }), examples: c.examples(rich, {}) }));
    expect(table.rows[0]?.result).toBe('verdict="keep"');
    const noted = v.decisionTable(c.spec("rich", { implementation: c.implement(rich, { cases: { go: c.model("go", () => ({ result: { verdict: "keep" as const }, effects: [{ kind: "note" as const }] })) }, controls: { note: c.todo("later") } }), examples: c.examples(rich, {}) }));
    expect(noted.rows[0]?.result).toContain("effects=[");
    expect(noted.rows[0]?.result).toContain("note");
  });

  it("writes the same value when the model binds the answer first", () => {
    const flag = c.behavior("flag", { input: c.variants("kind", { go: c.object({ n: c.int() }) }), result: c.int(), effects: c.variants("kind", {}) });
    const bound = c.implement(flag, { cases: { go: c.model("go", input => c.bind(c.object({ n: c.int() }), { n: input.n }, record => ({ result: record.n, effects: [] })) as never) } });
    const table = v.decisionTable(c.spec("flag", { implementation: bound, examples: c.examples(flag, {}) }));
    expect(table.rows[0]?.result).toBe("$.n");
  });

  it("names an input case no implementation case takes", () => {
    const row = v.decisionTable(specification).rows.find(item => item.inputCase === "gone");
    expect(row).toMatchObject({ condition: "no case is written for this input", result: "none" });
  });

  it("names a case that is still a todo", () => {
    const row = v.decisionTable(c.spec("todo", { implementation: complete, examples })).rows.find(item => item.inputCase === "gone");
    expect(row).toMatchObject({ condition: "not decided yet (todo)", result: "none" });
  });

  it("says when the condition is outside the model, and counts the rows of that case", () => {
    const row = v.decisionTable(specification).rows.find(item => item.inputCase === "legacy");
    expect(row?.condition).toContain("not written as a model");
    expect(row?.examples).toBe("1 row");
  });

  it("tells, from what check reports, which ways an example row takes", async () => {
    const report = await c.check(specification);
    if (report.measures.rules.status === "unavailable") throw new Error("expected the ways measured");
    const table = v.decisionTable(specification, { coverage: report.measures.rules.rules });
    const expired = table.rows.filter(row => row.inputCase === "expired");
    expect(expired.map(row => row.examples)).toStrictEqual(["a row takes it", "no row takes it"]);
  });

  it("renders a Markdown table with the cells escaped", () => {
    const table = v.decisionTable(specification);
    const lines = table.text.trimEnd().split("\n");
    expect(lines[0]).toBe("| Input case | Condition | Result | Example rows |");
    expect(lines[1]).toBe("| --- | --- | --- | --- |");
    expect(lines).toHaveLength(2 + table.rows.length);
    expect(v.decisionTable(specification).text).not.toMatch(/[^\\]\|\|/);
  });

  it("escapes a pipe and a backslash in a cell, so a value cannot split the row", () => {
    const Piped = c.variants("kind", { only: c.object({}) });
    const piped = c.behavior("piped", { input: Piped, result: c.enum(["a|b", "c\\|d"] as const), effects: c.variants("kind", {}) });
    const model = c.implement(piped, { cases: { only: c.model("only", () => ({ result: "a|b" as const, effects: [] })) } });
    const table = v.decisionTable(c.spec("piped", { implementation: model, examples: c.examples(piped, {}) }));
    expect(table.text).toContain('"a\\|b"');
    expect(v.decisionTable(c.spec("piped", { implementation: c.implement(piped, { cases: { only: c.model("only", () => ({ result: "c\\|d" as const, effects: [] })) } }), examples: c.examples(piped, {}) })).text).toContain(`"c${"\\".repeat(5)}|d"`);
  });

  it("marks a way check did not measure instead of counting rows for it", async () => {
    const report = await c.check(specification);
    if (report.measures.rules.status === "unavailable") throw new Error("expected the ways measured");
    const [, ...rest] = report.measures.rules.rules;
    const table = v.decisionTable(specification, { coverage: rest });
    expect(table.rows.filter(row => row.inputCase === "expired").map(row => row.examples)).toStrictEqual(["not measured", "no row takes it"]);
  });

  it("says an external implementation has no conditions to read, instead of listing every case as missing", () => {
    const table = v.decisionTable(c.spec("external", { implementation: c.external(decide, "runs in a service"), examples }));
    expect(table.rows).toHaveLength(1);
    expect(table.rows[0]).toMatchObject({ inputCase: "all", result: "not readable" });
    expect(table.rows[0]?.condition).toContain("runs in a service");
  });

  it("refuses a specification with no implementation", () => {
    expect(() => v.decisionTable(c.spec("none", { examples }))).toThrow("no implementation");
  });
});
