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
});
