import { expect, expectTypeOf, it } from "vitest";
import * as c from "../src/index.js";
import * as runtime from "../src/runtime.js";

const classify = c.decision("classify", {
  input: c.object({ owner: c.enum(["workspace", "application"]), managed: c.boolean() }),
  result: c.enum(["own", "conflict", "unmanaged"]),
  ensures: clause => [clause.never("no takeover", c.is({ managed: false }), "own")],
  model: input => c.table(input, [
    [{ managed: false }, "unmanaged"],
    [{ owner: "workspace" }, "own"],
    [{ owner: "workspace", managed: true }, "conflict"],
    [c.otherwise, "conflict"],
  ]),
});

it("keeps first match order and reports a shadowed row and the fallback", () => {
  const input = { owner: "workspace", managed: false } as const;
  expectTypeOf(c.decide(classify, input)).toEqualTypeOf<"own" | "conflict" | "unmanaged">();
  expect(runtime.decide(classify, input)).toBe("unmanaged");
  expect(c.performSync(classify, { ...input, managed: true })).toBe("own");
  const report = c.verify(classify);
  expect(report.status).toBe("verified");
  expect(report.tables?.[0]?.rows.slice(2)).toStrictEqual([
    { row: 3, status: "unreachable" },
    { row: "otherwise", status: "reached", input: { owner: "application", managed: true } },
  ]);
  expect(c.verify(classify, { candidates: 1 }).tables?.[0]?.rows[2]?.status).toBe("undetermined");
});

it("distinguishes bad input from invalid answers", () => {
  expect(() => c.decide(classify, { owner: "unknown", managed: true } as never)).toThrow(c.InvalidInputError);
  expect(() => c.decide(classify, { owner: "unknown", managed: true } as never)).toThrow(/owner.*unknown/);
  const extra = { owner: "workspace", managed: true, password: "unexpected-secret" } as const;
  expect(() => c.decide(classify, extra)).toThrow(c.InvalidInputError);
  expect(() => c.decide(classify, extra)).not.toThrow(/unexpected-secret/);
  const invalid = c.decision("bad", { input: c.object({}), result: c.boolean(), model: () => "x" as never });
  expect(() => c.decide(invalid, {})).toThrow(/Invalid result/);
  expect(() => c.decide(invalid, {})).not.toThrow(c.InvalidInputError);
});

it("accepts enum inputs and object results with no caller wrappers", async () => {
  const enabled = c.decision("enabled", {
    input: c.enum(["yes", "no"]),
    result: c.object({ enabled: c.boolean() }),
    ensures: clause => [clause.always("enabled iff yes", (input, answer) => c.iff(input.$eq("yes"), answer.enabled.$eq(true)))],
    model: input => ({ enabled: c.choose(input.$eq("yes"), true, false) }),
  });
  expect(c.decide(enabled, "yes")).toStrictEqual({ enabled: true });
  expect(c.performSync(enabled, "no")).toStrictEqual({ enabled: false });
  expect(await c.perform(enabled, "yes")).toStrictEqual({ enabled: true });
  expect(c.verify(enabled).status).toBe("verified");
});

it("keeps a constant case inspectable", () => {
  const b = c.behavior("read", {
    input: c.variants("kind", { failed: c.object({}) }),
    result: c.object({ verdict: c.enum(["keep", "delete"]) }),
  });
  const read = c.implement(b, { cases: { failed: c.always({ verdict: "keep" }) } });
  expect(c.decide(read, { kind: "failed" })).toStrictEqual({ verdict: "keep" });
  expect(c.verify(read).status).toBe("verified");
});

it("checks the fields of a table and requires a final fallback", () => {
  expect(() => c.decision("bad", {
    input: c.object({ enabled: c.boolean() }), result: c.boolean(),
    // @ts-expect-error the final row must be otherwise
    model: input => c.table(input, [[{ enabled: true }, true]]),
  })).toThrow(/otherwise/);
  const invalid = () => c.decision("typo", {
    input: c.object({ enabled: c.boolean() }), result: c.boolean(),
    // @ts-expect-error misspelled field
    model: input => c.table(input, [[{ enabld: true }, true], [c.otherwise, false]]),
  });
  expect(invalid).toThrow();
});

it("credits each constant case separately", async () => {
  const b = c.behavior("read", {
    input: c.variants("kind", { failed: c.object({}), ok: c.object({}) }),
    result: c.enum(["keep", "delete"]),
  });
  const implementation = c.implement(b, { cases: { failed: c.always("keep"), ok: c.always("delete") } });
  const examples = c.examples(b, { test: { given: { kind: "ok" }, expect: "delete" } });
  const report = await c.check(c.spec("read", { examples, implementation }));
  expect(report.measures.rules).toMatchObject({ rules: [{ status: "gap" }, { status: "met" }] });
});

it("accepts terms inside an object result in a table row", () => {
  const pick = c.decision("pick", {
    input: c.object({ n: c.int() }), result: c.object({ n: c.int() }),
    model: input => c.table(input, [[{ n: 0 }, { n: input.n }], [c.otherwise, { n: 1 }]]),
  });
  expect(c.decide(pick, { n: 0 })).toStrictEqual({ n: 0 });
});
