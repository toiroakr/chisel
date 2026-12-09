import { describe, expect, it } from "vitest";
import { action, behavior, check, dependency, examples, generate, implement, int, object, spec, todo, variants } from "../src/index.js";

// Souther's fixture for E1938: three guards, each of whose borders every row
// stands at the points of, and none of which a row tells from a line beside it.
const 判定する = behavior("判定する", {
  input: variants("状態", { 入力済み: object({ x: int(), y: int() }) }),
  result: variants("結果", { 真: object({}), 偽: object({}) }),
  effects: variants("種類", {}),
});
const 偽 = () => ({ result: { 結果: "偽" as const }, effects: [] });
const 三つの線 = implement(判定する, {
  cases: {
    入力済み: action("三つの線", {
      guards: 入力 => [
        入力.y.$lte(入力.x.$plus(入力.x)).$else(偽),
        入力.y.$gte(入力.x).$else(偽),
        入力.x.$plus(入力.y).$plus(入力.y).$lt(60).$else(偽),
      ],
      run: () => ({ result: { 結果: "真" }, effects: [] }),
    }),
  },
});
const row = (x: number, y: number, answer: "真" | "偽") => ({
  given: { 状態: "入力済み" as const, x, y },
  expect: { result: { 結果: answer }, effects: [] },
});
const southersRows = {
  "(0, 29)": row(0, 29, "偽"),
  "(15, 29)": row(15, 29, "偽"),
  "(15, 30)": row(15, 30, "偽"),
  "(16, 31)": row(16, 31, "偽"),
  "(0, 0)": row(0, 0, "真"),
  "(0, 1)": row(0, 1, "偽"),
  "(0, -1)": row(0, -1, "偽"),
  "(0, -2)": row(0, -2, "偽"),
  "(13, 23)": row(13, 23, "真"),
  "(12, 24)": row(12, 24, "偽"),
};

describe("telling a border from the lines beside it", () => {
  it("names a line beside each border that every row reaching it falls on the same side of, as Souther does", async () => {
    const report = await check(
      spec("三つの線", { examples: examples(判定する, southersRows), implementation: 三つの線 }),
    );

    expect(report.borders.map(border => [border.rule, border.beside?.status, border.beside?.status === "not told" ? border.beside.another : undefined])).toStrictEqual([
      ["guard $.y <= 2 * $.x", "not told", "-3 * @入力済み.x + @入力済み.y = 0"],
      ["guard $.y >= $.x", "not told", "@入力済み.y = 0"],
      ["guard $.x + 2 * $.y < 60", "not told", "@入力済み.y = 23"],
    ]);
  });

  it("tells a border from a line beside it by a row the two lines put on different sides", async () => {
    const report = await check(
      spec("三つの線", {
        examples: examples(判定する, {
          ...southersRows,
          "(1, 3)": row(1, 3, "偽"),
          "(1, 0)": row(1, 0, "偽"),
          "(20, 20)": row(20, 20, "偽"),
        }),
        implementation: 三つの線,
      }),
    );

    expect(
      report.borders.map(border => [
        border.rule,
        border.beside?.status,
        border.beside?.status === "not told" ? border.beside.another : undefined,
      ]),
    ).toStrictEqual([
      ["guard $.y <= 2 * $.x", "told", undefined],
      ["guard $.y >= $.x", "not told", "-@入力済み.x + 2 * @入力済み.y = 0"],
      ["guard $.x + 2 * $.y < 60", "told", undefined],
    ]);
  });

  it("does not ask for a line beside a border until a row stands at every point it owes", async () => {
    const { "(0, 1)": _, ...withoutAnOffPoint } = southersRows;
    const report = await check(
      spec("三つの線", { examples: examples(判定する, withoutAnOffPoint), implementation: 三つの線 }),
    );

    expect(report.borders.find(border => border.rule === "guard $.y <= 2 * $.x")?.beside).toBeUndefined();
  });

  it("leaves the specification inadequate while a line beside a border is not told from it", async () => {
    const report = await check(
      spec("三つの線", { examples: examples(判定する, southersRows), implementation: 三つの線 }),
    );

    expect({ adequate: report.adequate, verdict: report.verdict }).toStrictEqual({
      adequate: false,
      verdict: "not_satisfied",
    });
  });

  it("suggests an input the two lines answer differently at, one step along the border from a row, as Souther's hint does", async () => {
    const report = await check(
      spec("三つの線", { examples: examples(判定する, southersRows), implementation: 三つの線 }),
    );

    expect(
      report.borders.map(border => (border.beside?.status === "not told" ? border.beside.input : undefined)),
    ).toStrictEqual([
      "@入力済み.x = 1, @入力済み.y = 3",
      "@入力済み.x = 1, @入力済み.y = 0",
      "@入力済み.x = 14, @入力済み.y = 23",
    ]);
  });

  it("offers a row at the input that tells each border from the line beside it", () => {
    const { rows } = generate(examples(判定する, southersRows), 三つの線);

    expect(rows.filter(offered => offered.name.includes("line beside")).map(offered => offered.given)).toStrictEqual([
      { 状態: "入力済み", x: 1, y: 3 },
      { 状態: "入力済み", x: 1, y: 0 },
      { 状態: "入力済み", x: 14, y: 23 },
    ]);
  });

  const 上限つき = behavior("上限つき", {
    input: variants("状態", { 入力済み: object({ x: int(), y: int() }) }),
    result: variants("結果", { 真: object({}), 偽: object({}) }),
    effects: variants("種類", {}),
    dependencies: { 上限: dependency(int()) },
  });
  const 上限までの線 = implement(上限つき, {
    cases: {
      入力済み: action("上限までの線", {
        guards: (入力, deps) => [
          入力.x.$lte(deps.上限).$else(偽),
          入力.y.$lte(入力.x.$plus(入力.x)).$else(偽),
        ],
        run: () => ({ result: { 結果: "真" }, effects: [] }),
      }),
    },
  });
  it("writes the stand-ins of the row it stepped from on the row it offers, so the row still reaches the border", () => {
    const at = (x: number, y: number, answer: "真" | "偽") => ({ ...row(x, y, answer), with: { 上限: 100 } });
    const { rows } = generate(
      examples(上限つき, {
        "(10, 20)": at(10, 20, "真"),
        "(10, 21)": at(10, 21, "偽"),
        "(10, 19)": at(10, 19, "真"),
        "(10, 23)": at(10, 23, "偽"),
      }),
      上限までの線,
    );

    expect(rows.filter(offered => offered.name.includes("line beside")).map(offered => offered.with)).toStrictEqual([
      { 上限: 100 },
    ]);
  });

  it("writes the stand-ins of a row whose answer is still owed when it steps from that row", () => {
    const owed = (x: number, y: number) => ({ given: { 状態: "入力済み" as const, x, y }, with: { 上限: 100 }, expect: todo() });
    const { rows } = generate(
      examples(上限つき, { "(10, 20)": owed(10, 20), "(10, 21)": owed(10, 21), "(10, 19)": owed(10, 19), "(10, 23)": owed(10, 23) }),
      上限までの線,
    );

    expect(rows.filter(offered => offered.name.includes("line beside")).map(offered => offered.with)).toStrictEqual([
      { 上限: 100 },
    ]);
  });
});

describe("a computation cut at several places owes its weights once", () => {
  const 二つの閾値 = implement(判定する, {
    cases: {
      入力済み: action("二つの閾値", {
        guards: v => [
          v.x.$plus(v.y).$plus(v.y).$lt(60).$else(偽),
          v.x.$plus(v.y).$plus(v.y).$gte(-10).$else(偽),
        ],
        run: () => ({ result: { 結果: "真" }, effects: [] }),
      }),
    },
  });
  // Rows at the upper threshold split x + 2y three ways; those at the lower one only one way.
  const rows: Record<string, ReturnType<typeof row>> = {};
  const points: [number, number][] = [];
  for (const v of [57, 58, 59, 60, 61, 62]) for (const y of [0, 5, -3]) points.push([v - 2 * y, y]);
  for (const v of [-12, -11, -10, -9, -8]) points.push([v, 0]);
  for (const [x, y] of points) rows[`(${x}, ${y})`] = row(x, y, x + 2 * y < 60 && x + 2 * y >= -10 ? "真" : "偽");

  it("tells a border through another border of the same computation the rows tell", async () => {
    const report = await check(spec("二つの閾値", { examples: examples(判定する, rows), implementation: 二つの閾値 }));

    expect(report.borders.map(border => [border.rule, border.beside])).toStrictEqual([
      ["guard $.x + 2 * $.y < 60", { status: "told" }],
      ["guard $.x + 2 * $.y >= -10", { status: "told", through: "guard $.x + 2 * $.y < 60" }],
    ]);
  });

  it("offers no row beside a border whose computation is told at another", () => {
    const { rows: generated } = generate(examples(判定する, rows), 二つの閾値);

    expect(generated.filter(row => row.name.includes("line beside"))).toStrictEqual([]);
  });
});

describe("a computation is told by its positions, not by how they render", () => {
  it("keeps the key \"a.b\" apart from the path a.b", async () => {
    const { guardBordersOf } = await import("../src/guard-borders.js");
    const { computationOf } = await import("../src/beside.js");
    const 点 = behavior("点", {
      input: variants("状態", { 入力済み: object({ "a.b": int(), a: object({ b: int() }), y: int() }) }),
      result: variants("結果", { 真: object({}), 偽: object({}) }),
      effects: variants("種類", {}),
    });
    const 二つ = implement(点, {
      cases: {
        入力済み: action("二つ", {
          guards: v => [
            v["a.b"].$plus(v.y).$plus(v.y).$lt(10).$else(偽),
            v.a.b.$plus(v.y).$plus(v.y).$lt(20).$else(偽),
          ],
          run: () => ({ result: { 結果: "真" }, effects: [] }),
        }),
      },
    });
    const keys = guardBordersOf(二つ).map(drawn => computationOf(drawn.origin?.tag, drawn.form!.parts));
    expect(keys.length).toBe(2);
    expect(keys[0]).not.toBe(keys[1]);
  });
  it("tells the borders of the two apart when the rows tell one", async () => {
    const 点 = behavior("点", {
      input: variants("状態", { 入力済み: object({ "a.b": int(), a: object({ b: int() }), y: int() }) }),
      result: variants("結果", { 真: object({}), 偽: object({}) }),
      effects: variants("種類", {}),
    });
    const 二つ = implement(点, {
      cases: {
        入力済み: action("二つ", {
          guards: v => [
            v["a.b"].$plus(v.y).$plus(v.y).$lt(60).$else(偽),
            v.a.b.$plus(v.y).$plus(v.y).$gte(-10).$else(偽),
          ],
          run: () => ({ result: { 結果: "真" }, effects: [] }),
        }),
      },
    });
    // Rows at the first guard's cut split its weights three ways; those at the second guard's cut only one way.
    const rows: Record<string, { given: { 状態: "入力済み"; "a.b": number; a: { b: number }; y: number }; expect: { result: { 結果: "真" | "偽" }; effects: [] } }> = {};
    const add = (key: number, nested: number, y: number) => {
      rows[`(${key}, ${nested}, ${y})`] = { given: { 状態: "入力済み", "a.b": key, a: { b: nested }, y }, expect: { result: { 結果: key + 2 * y < 60 && nested + 2 * y >= -10 ? "真" : "偽" }, effects: [] } };
    };
    for (const v of [57, 58, 59, 60, 61, 62]) for (const y of [0, 5, -3]) add(v - 2 * y, 0, y);
    for (const v of [-12, -11, -10, -9, -8]) add(0, v, 0);
    const report = await check(spec("点", { examples: examples(点, rows), implementation: 二つ }));

    expect(report.borders.map(border => [border.rule, border.beside?.status, border.beside?.status === "told" ? border.beside.through : undefined])).toStrictEqual([
      ["guard $.a.b + 2 * $.y < 60", "told", undefined],
      ["guard $.a.b + 2 * $.y >= -10", "not told", undefined],
    ]);
  });
});
