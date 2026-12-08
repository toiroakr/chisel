import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const Input = c.variants("kind", {
  order: c.object({ customer: c.string(), quantity: c.int(), coupon: c.string().optional(), currency: c.string() }),
  cancel: c.object({ reason: c.string() }),
});
const behavior = c.behavior("handle", {
  input: Input,
  result: c.variants("kind", { accepted: c.object({ total: c.int() }), refused: c.object({ because: c.string() }) }),
  effects: c.variants("kind", { notify: c.object({ to: c.string() }) }),
});
const table = c.examples(behavior, {
  small: { given: { kind: "order", customer: "ann", quantity: 1, currency: "JPY" }, expect: { result: { kind: "accepted", total: 100 }, effects: [] } },
  large: { given: { kind: "order", customer: "ann", quantity: 5, currency: "JPY" }, expect: { result: { kind: "accepted", total: 500 }, effects: [] } },
  coupon: { given: { kind: "order", customer: "bob", quantity: 5, coupon: "A|B", currency: "JPY" }, expect: { result: { kind: "accepted", total: 450 }, effects: [{ kind: "notify", to: "bob" }] } },
  stop: { given: { kind: "cancel", reason: "late" }, expect: c.todo("decide") },
});

describe("exampleTable", () => {
  it("makes one table for each input case, with only the fields that change as columns", () => {
    const result = v.exampleTable(table);
    expect(result.sections.map(section => section.inputCase)).toStrictEqual(["order", "cancel"]);
    const order = result.sections[0]!;
    expect(order.columns).toStrictEqual(["given.customer", "given.quantity", "given.coupon", "expect.result.total", "expect.effects"]);
    expect(order.constants).toStrictEqual({ "given.currency": '"JPY"', "expect.result.kind": '"accepted"' });
    expect(order.rows.map(row => row[0])).toStrictEqual(["small", "large", "coupon"]);
  });

  it("writes a field a row leaves out as a dash, and an answer not yet written as todo", () => {
    const result = v.exampleTable(table);
    expect(result.sections[0]!.rows[0]).toStrictEqual(["small", '"ann"', "1", "—", "100", "[]"]);
    const cancel = result.sections[1]!;
    // One row has nothing to compare with, so its fields are all columns.
    expect(cancel.columns).toStrictEqual(["given.reason"]);
    expect(cancel.constants).toStrictEqual({});
    expect(cancel.rows).toStrictEqual([["stop", '"late"']]);
    expect(cancel.owed).toStrictEqual([{ row: "stop", reason: "decide" }]);
  });

  it("renders Markdown with the constants above each table and the pipes in a value escaped", () => {
    const { text } = v.exampleTable(table);
    expect(text).toContain("### order");
    expect(text).toContain("Same in every row: given.currency = \"JPY\", expect.result.kind = \"accepted\"");
    expect(text).toContain("| row | given.customer | given.quantity | given.coupon | expect.result.total | expect.effects |");
    expect(text).toContain('"A\\|B"');
  });

  it("names the rows whose answer is not written yet under the table", () => {
    expect(v.exampleTable(table).text).toContain("Answer not written: stop (decide)");
  });

  it("says when there are no rows", () => {
    expect(v.exampleTable(c.examples(behavior, {})).text).toContain("no example rows");
  });

  it("keeps the spaces and brackets inside a string value as written", () => {
    const spaced = c.examples(behavior, {
      a: { given: { kind: "cancel", reason: "a  b" }, expect: { result: { kind: "refused", because: "x, ]" }, effects: [] } },
      b: { given: { kind: "cancel", reason: "c" }, expect: { result: { kind: "refused", because: "x, ]" }, effects: [] } },
    });
    const { text } = v.exampleTable(spaced);
    expect(text).toContain('"a  b"');
    expect(text).toContain('expect.result.because = "x, ]"');
  });

  it("keeps a column when a todo row leaves the answer out, instead of calling it the same in every row", () => {
    const mixed = c.examples(behavior, {
      a: { given: { kind: "cancel", reason: "x" }, expect: { result: { kind: "refused", because: "late" }, effects: [] } },
      b: { given: { kind: "cancel", reason: "y" }, expect: c.todo("decide") },
    });
    const section = v.exampleTable(mixed).sections[0]!;
    expect(section.constants).toStrictEqual({});
    expect(section.columns).toContain("expect.result.because");
    expect(section.rows[1]).toStrictEqual(["b", '"y"', "—", "—", "—"]);
  });

  it("tells a key holding a dot from a nested record", () => {
    const dotted = c.behavior("dotted", {
      input: c.variants("kind", { go: c.object({ "a.b": c.string(), a: c.object({ b: c.string() }) }) }),
      result: c.variants("kind", { done: c.object({}) }),
      effects: c.variants("kind", { none: c.object({}) }),
    });
    const rows = c.examples(dotted, {
      one: { given: { kind: "go", "a.b": "outer1", a: { b: "inner1" } }, expect: { result: { kind: "done" }, effects: [] } },
      two: { given: { kind: "go", "a.b": "outer2", a: { b: "inner2" } }, expect: { result: { kind: "done" }, effects: [] } },
    });
    expect(v.exampleTable(rows).sections[0]!.columns).toStrictEqual(['given["a.b"]', "given.a.b"]);
  });

  it("writes a line break in a row name as <br> and keeps the name in the section", () => {
    const named = c.examples(behavior, { "first\nsecond": { given: { kind: "cancel", reason: "x" }, expect: c.todo("decide") } });
    const result = v.exampleTable(named);
    expect(result.sections[0]!.rows[0]![0]).toBe("first\nsecond");
    expect(result.text).toContain("| first<br>second |");
  });

  it("refuses more rows than maxRows", () => {
    expect(() => v.exampleTable(table, { maxRows: 2 })).toThrow(/maxRows \(--max-nodes\)/);
    expect(v.exampleTable(table, { maxRows: 4 }).sections).toHaveLength(2);
  });

  it("leaves the discriminant out even when its name is not an identifier", () => {
    const odd = c.behavior("odd", {
      input: c.variants("a.b", { go: c.object({ n: c.int() }) }),
      result: c.variants("kind", { done: c.object({}) }),
      effects: c.variants("kind", { none: c.object({}) }),
    });
    const rows = c.examples(odd, {
      one: { given: { "a.b": "go", n: 1 }, expect: { result: { kind: "done" }, effects: [] } },
      two: { given: { "a.b": "go", n: 2 }, expect: { result: { kind: "done" }, effects: [] } },
    });
    expect(v.exampleTable(rows).sections[0]!.columns).toStrictEqual(["given.n"]);
  });
});
