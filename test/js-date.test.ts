import { afterEach, beforeEach, describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { formatTypeScriptValue } from "../src/codegen.js";
import { positionsOf } from "../src/partition.js";

const noon = new Date("2026-09-07T12:00:00Z");
const holder = globalThis as { Temporal?: unknown };

describe("jsDate", () => {
  it("carries a JS Date and keeps its own copy", () => {
    const source = new Date(noon);

    const result = c.jsDate().parse(source);
    source.setTime(0);

    expect(result).toStrictEqual({ success: true, value: noon });
  });

  it.for([
    ["a string", "2026-09-07T12:00:00Z"],
    ["a number", 1788782400000],
    ["an invalid Date", new Date(Number.NaN)],
  ])("refuses %s", ([, value]) => {
    expect(c.jsDate().parse(value)).toStrictEqual({
      success: false,
      issues: [{ path: "$", message: "Expected a valid Date" }],
    });
  });

  it("stands in with the start of 2000 in UTC", () => {
    expect(c.jsDate().placeholder()).toStrictEqual(new Date("2000-01-01T00:00:00Z"));
  });

  it("orders by the time it holds", () => {
    const since = c.jsDate().min(noon);

    expect(since.parse(new Date(noon)).success).toBe(true);
    expect(since.parse(new Date(noon.getTime() - 1)).success).toBe(false);
  });
});

describe("a bound on a jsDate", () => {
  function pointsOf(schema: Parameters<typeof c.object>[0][string]) {
    const [position] = positionsOf(c.variants("state", { given: c.object({ at: schema }) }));
    return position!.borders.map(border => border.points.map(({ role, relation, status }) => ({ role, relation, status })));
  }

  it("steps by a millisecond, the finest time a Date holds", () => {
    expect(pointsOf(c.jsDate().gt(noon))[0]![0]).toStrictEqual({
      role: "ON",
      relation: "= 2026-09-07T12:00:00.001Z",
      status: "owed",
    });
  });

  it("owes ON and IN at a closed lower bound and excludes OFF and OUT", () => {
    expect(pointsOf(c.jsDate().min(noon))[0]).toStrictEqual([
      { role: "ON", relation: "= 2026-09-07T12:00:00.000Z", status: "owed" },
      { role: "OFF", relation: "= 2026-09-07T11:59:59.999Z", status: "excluded" },
      { role: "IN", relation: "> 2026-09-07T12:00:00.000Z", status: "owed" },
      { role: "OUT", relation: "< 2026-09-07T11:59:59.999Z", status: "excluded" },
    ]);
  });
});

describe("two jsDate fields compared in a guard", () => {
  it("reads their difference in milliseconds", async () => {
    const compare = c.behavior("compare", {
      input: c.variants("state", { given: c.object({ start: c.jsDate(), end: c.jsDate() }) }),
      result: c.object({}),
      effects: c.variants("type", {}),
    });
    const implementation = c.implement(compare, {
      cases: {
        given: c.action("order", {
          guards: input => [input.start.$lt(input.end).$else(() => ({ result: {}, effects: [] }))],
          run: () => ({ result: {}, effects: [] }),
        }),
      },
    });

    const report = await c.check(c.spec("order", { examples: c.examples(compare, {}), implementation }));

    expect(report.borders[0]!.points.map(point => point.relation)).toStrictEqual(["= -1", "= 0", "< -1", "> 0"]);
  });
});

describe("the JSON boundary", () => {
  it("writes an ISO string and reads it back as a Date", () => {
    const schema = c.object({ at: c.jsDate() });

    const encoded = c.encode(schema, { at: noon });
    expect(encoded).toStrictEqual({ success: true, value: { at: "2026-09-07T12:00:00.000Z" } });
    expect(c.decode(schema, { at: "2026-09-07T12:00:00.000Z" })).toStrictEqual({ success: true, value: { at: noon } });
  });

  it("refuses a string that is no date", () => {
    expect(c.decode(c.object({ at: c.jsDate() }), { at: "yesterday" })).toMatchObject({
      success: false,
      issues: [{ path: "$.at" }],
    });
  });
});

describe("a recorded answer holding a Date", () => {
  const stamp = c.behavior("stamp", {
    input: c.variants("kind", { input: c.object({}) }),
    result: c.object({ at: c.jsDate() }),
    effects: c.variants("kind", {}),
  });
  const rows = c.examples(stamp, { noon: { given: { kind: "input" }, expect: { result: { at: noon }, effects: [] } } });

  it("matches a Date holding the same time", async () => {
    expect((await c.test(rows, () => ({ result: { at: new Date(noon) }, effects: [] }))).failures).toStrictEqual([]);
  });

  it("fails a Date holding another time", async () => {
    expect((await c.test(rows, () => ({ result: { at: new Date(noon.getTime() + 1) }, effects: [] }))).failures).toHaveLength(1);
  });
});

describe("generated code", () => {
  it("writes a Date as the expression that builds it", () => {
    expect(formatTypeScriptValue({ at: noon })).toBe('{\n  at: new Date("2026-09-07T12:00:00.000Z"),\n}');
  });
});

describe("a model passing a Date through", () => {
  const stamp = c.behavior("stamp", {
    input: c.variants("kind", { input: c.object({ at: c.jsDate() }) }),
    result: c.object({ at: c.jsDate() }),
    effects: c.variants("kind", {}),
  });
  const implementation = c.implement(stamp, {
    cases: { input: c.model("pass", input => ({ result: { at: input.at }, effects: [] })) },
  });

  it("answers a Date holding the same time", async () => {
    const answer = await c.perform(implementation, { kind: "input", at: noon });

    expect(answer).toStrictEqual({ result: { at: noon }, effects: [] });
  });
});

describe("without a Temporal global", () => {
  let saved: unknown;
  beforeEach(() => {
    saved = holder.Temporal;
    delete holder.Temporal;
  });
  afterEach(() => {
    holder.Temporal = saved;
  });

  it("parses, bounds, encodes and decodes a Date", () => {
    const schema = c.jsDate().min(noon);

    expect(holder.Temporal).toBeUndefined();
    expect(schema.parse(new Date(noon)).success).toBe(true);
    expect(schema.parse(new Date(noon.getTime() - 1)).success).toBe(false);
    expect(c.decode(schema, "2026-09-07T12:00:00.000Z")).toStrictEqual({ success: true, value: noon });
    expect(c.encode(schema, noon)).toStrictEqual({ success: true, value: "2026-09-07T12:00:00.000Z" });
  });
});

describe("a guard comparing a jsDate with a constant", () => {
  const cutoff = new Date("2026-09-07T12:00:00Z");
  const deadline = c.behavior("deadline", {
    input: c.variants("state", { given: c.object({ at: c.jsDate() }) }),
    result: c.variants("outcome", { open: c.object({}), closed: c.object({}) }),
    effects: c.variants("type", {}),
  });
  const implementation = c.implement(deadline, {
    cases: {
      given: c.action("decide", {
        guards: input => [input.at.$lt(cutoff).$else(() => ({ result: { outcome: "closed" as const }, effects: [] }))],
        run: () => ({ result: { outcome: "open" as const }, effects: [] }),
      }),
    },
  });

  it("owes a row on each side of the cutoff and at it", async () => {
    const report = await c.check(c.spec("decide", { examples: c.examples(deadline, {}), implementation }));

    expect(report.borders[0]!.points.map(point => point.relation)).toStrictEqual([
      "= 2026-09-07T11:59:59.999Z",
      "= 2026-09-07T12:00:00.000Z",
      "< 2026-09-07T11:59:59.999Z",
      "> 2026-09-07T12:00:00.000Z",
    ]);
  });

  it("generates rows holding a Date written as the expression that builds it", () => {
    const generated = c.generate(c.examples(deadline, {}), implementation);

    const rows = generated.rows.map(row => formatTypeScriptValue(row.given));
    expect(rows).toContain('{\n  state: "given",\n  at: new Date("2026-09-07T11:59:59.999Z"),\n}');
  });
});
