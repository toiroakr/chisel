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

  it.for(["yesterday", "1", "2026", "Sep 7 2026", "2026-09-07", "2026-09-07T12:00:00", "2026-09-07T12:00:00Z", "2026-09-07T21:00:00.000+09:00"])(
    "refuses %s, which toISOString never writes",
    ([text]) => {
      expect(c.decode(c.object({ at: c.jsDate() }), { at: text })).toMatchObject({
        success: false,
        issues: [{ path: "$.at" }],
      });
    },
  );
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

  const window = c.behavior("window", {
    input: c.variants("state", { given: c.object({ start: c.jsDate(), end: c.jsDate(), at: c.jsDate().min(noon) }) }),
    result: c.variants("outcome", { inside: c.object({}), outside: c.object({}) }),
    effects: c.variants("type", {}),
  });
  const implementation = c.implement(window, {
    cases: {
      given: c.action("inside", {
        guards: input => [
          input.start.$lt(input.end).$else(() => ({ result: { outcome: "outside" as const }, effects: [] })),
          input.at.$lt(new Date("2026-12-31T00:00:00Z")).$else(() => ({ result: { outcome: "outside" as const }, effects: [] })),
        ],
        run: () => ({ result: { outcome: "inside" as const }, effects: [] }),
      }),
    },
  });
  const given = { state: "given" as const, start: new Date(0), end: new Date(1), at: noon };

  it("parses, bounds, encodes and decodes a Date", () => {
    const schema = c.jsDate().min(noon);

    expect(holder.Temporal).toBeUndefined();
    expect(schema.parse(new Date(noon)).success).toBe(true);
    expect(schema.parse(new Date(noon.getTime() - 1)).success).toBe(false);
    expect(c.decode(schema, "2026-09-07T12:00:00.000Z")).toStrictEqual({ success: true, value: noon });
    expect(c.encode(schema, noon)).toStrictEqual({ success: true, value: "2026-09-07T12:00:00.000Z" });
  });

  it("performs, checks, generates and tests a behavior holding only Dates", async () => {
    expect(await c.perform(implementation, given)).toStrictEqual({ result: { outcome: "inside" }, effects: [] });

    const rows = c.examples(window, { inside: { given, expect: { result: { outcome: "inside" }, effects: [] } } });
    const report = await c.check(c.spec("window", { examples: rows, implementation }));
    expect(report.failures).toStrictEqual([]);
    expect(report.borders.length).toBeGreaterThan(0);

    expect(c.generate(rows, implementation).rows.length).toBeGreaterThan(0);
    expect((await c.test(rows, () => ({ result: { outcome: "inside" as const }, effects: [] }))).failures).toStrictEqual([]);
  });
});

describe("a Date written in a rule", () => {
  const holder = process.env as { TZ?: string };
  let saved: string | undefined;
  beforeEach(() => {
    saved = holder.TZ;
  });
  afterEach(() => {
    if (saved === undefined) delete holder.TZ;
    else holder.TZ = saved;
  });

  it("reads the same in every time zone", () => {
    const messages = ["UTC", "Asia/Tokyo"].map(zone => {
      holder.TZ = zone;
      const result = c.jsDate().refine(v => v.$lt(new Date(10))).parse(new Date(20));
      return result.success ? "" : result.issues[0]!.message;
    });

    expect(messages).toStrictEqual([
      "Invariant violated: $ < 1970-01-01T00:00:00.010Z",
      "Invariant violated: $ < 1970-01-01T00:00:00.010Z",
    ]);
  });

  it("keeps the bound it was given when the caller changes the Date later", () => {
    const bound = new Date(5);
    const since = c.jsDate().min(bound);

    bound.setTime(1e12);

    expect(since.parse(new Date(6)).success).toBe(true);
  });
});

describe("a model holding a Date constant", () => {
  const stamp = c.behavior("stamp", {
    input: c.variants("kind", { input: c.object({ at: c.jsDate() }) }),
    result: c.object({ at: c.jsDate() }),
    effects: c.variants("kind", {}),
  });

  it("answers it and a choice between it and the input", async () => {
    const floor = new Date("2026-01-01T00:00:00Z");
    const implementation = c.implement(stamp, {
      cases: { input: c.model("floor", input => ({ result: { at: c.choose(input.at.$lt(floor), floor, input.at) }, effects: [] })) },
    });

    expect(await c.perform(implementation, { kind: "input", at: new Date("2025-06-01T00:00:00Z") })).toStrictEqual({ result: { at: floor }, effects: [] });
    expect(await c.perform(implementation, { kind: "input", at: noon })).toStrictEqual({ result: { at: noon }, effects: [] });
  });
});
