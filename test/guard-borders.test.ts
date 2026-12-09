import { Decimal } from "decimal.js";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import {
  generate,
  action,
  array,
  behavior,
  spec,
  check,
  decimal,
  example,
  examples,
  implement,
  date,
  datetime,
  dependency,
  instant,
  int,
  number,
  object,
  string,
  time,
  variants,
  model,
  choose,
  map as mapOf,
} from "../src/index.js";
import type { Condition, Rule, TermOf } from "../src/index.js";

const 注文を受け付ける = behavior("注文を受け付ける", {
  input: variants("状態", { 入力済み: object({ 合計: int().refine(v => v.$gte(0)) }) }),
  result: variants("結果", { 受付: object({}), 要承認: object({ 理由: string() }) }),
  effects: variants("種類", {}),
});

const 上限で分ける = implement(注文を受け付ける, {
  cases: {
    入力済み: action("上限で分ける", {
      guards: 注文 => [
        注文.合計.$lte(100000).$else(() => ({
          result: { 結果: "要承認", 理由: "上限超過" },
          effects: [],
        })),
      ],
      run: () => ({ result: { 結果: "受付" }, effects: [] }),
    }),
  },
});

function 合計で(合計: number) {
  return { [`合計${合計}`]: example(注文を受け付ける, {
    given: { 状態: "入力済み", 合計 },
    expect:
      合計 <= 100000
        ? { result: { 結果: "受付" }, effects: [] }
        : { result: { 結果: "要承認", 理由: "上限超過" }, effects: [] },
  }) };
}

async function guardBorders(rows: readonly ReturnType<typeof 合計で>[]) {
  const report = await check(
    spec("受付", {
      examples: examples(注文を受け付ける, Object.assign({}, ...rows)),
      implementation: 上限で分ける,
    }),
  );
  return report.borders.filter(border => border.rule.startsWith("guard"));
}

describe("borders a guard draws", () => {
  it("owes all four points of a guard's border, since both sides can be constructed", async () => {
    expect(await guardBorders([合計で(100000)])).toStrictEqual([
      {
        path: "@入力済み.合計",
        rule: "guard $.合計 <= 100000",
        points: [
          { role: "ON", relation: "= 100000", status: "met" },
          { role: "OFF", relation: "= 100001", status: "gap" },
          { role: "IN", relation: "< 100000", status: "gap" },
          { role: "OUT", relation: "> 100001", status: "gap" },
        ],
      },
    ]);
  });
});

describe("a guard's border is met by reaching the comparison", () => {
  const 審査する = behavior("審査する", {
    input: variants("状態", {
      申請済み: object({ 会員: int(), 合計: int() }),
    }),
    result: variants("結果", { 受付: object({}), 却下: object({ 理由: string() }) }),
    effects: variants("種類", {}),
  });
  const 二段で審査する = implement(審査する, {
    cases: {
      申請済み: action("二段で審査する", {
        guards: 申請 => [
          申請.会員.$gte(1).$else(() => ({ result: { 結果: "却下", 理由: "非会員" }, effects: [] })),
          申請.合計.$lte(100).$else(() => ({ result: { 結果: "却下", 理由: "上限超過" }, effects: [] })),
        ],
        run: () => ({ result: { 結果: "受付" }, effects: [] }),
      }),
    },
  });

  it("does not let a row that left through an earlier guard meet a later guard's point", async () => {
    const report = await check(
      spec("審査", {
        examples: examples(審査する, {
          "非会員は合計に関係なく却下": {
            given: { 状態: "申請済み", 会員: 0, 合計: 100 },
            expect: { result: { 結果: "却下", 理由: "非会員" }, effects: [] },
          },
        }),
        implementation: 二段で審査する,
      }),
    );

    expect(
      report.borders.find(border => border.rule === "guard $.合計 <= 100")!.points[0],
    ).toStrictEqual({ role: "ON", relation: "= 100", status: "gap" });
  });

  it("excludes a guard's point the invariants of the position refuse", async () => {
    const ゼロ円は要承認 = implement(注文を受け付ける, {
      cases: {
        入力済み: action("ゼロ円は要承認", {
          guards: 注文 => [
            注文.合計.$gte(1).$else(() => ({
              result: { 結果: "要承認", 理由: "ゼロ円" },
              effects: [],
            })),
          ],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const report = await check(
      spec("受付", {
        examples: examples(注文を受け付ける, {}),
        implementation: ゼロ円は要承認,
      }),
    );

    expect(report.borders.find(border => border.rule === "guard $.合計 >= 1")!.points).toStrictEqual([
      { role: "ON", relation: "= 1", status: "gap" },
      { role: "OFF", relation: "= 0", status: "gap" },
      { role: "IN", relation: "> 1", status: "gap" },
      { role: "OUT", relation: "< 0", status: "excluded" },
    ]);
  });
});

describe("a border between two positions", () => {
  const 注文を確定する = behavior("注文を確定する", {
    input: variants("状態", {
      商品あり: object({ 明細: array(object({ 数量: int(), 在庫数: int() })) }),
    }),
    result: variants("結果", { 確定: object({}), 不可: object({ 理由: string() }) }),
    effects: variants("種類", {}),
  });
  const 在庫を確かめる = implement(注文を確定する, {
    cases: {
      商品あり: action("在庫を確かめる", {
        guards: カート => [
          カート.明細.$all(明細 => 明細.数量.$lte(明細.在庫数)).$else(() => ({
            result: { 結果: "不可", 理由: "在庫不足" },
            effects: [],
          })),
        ],
        run: () => ({ result: { 結果: "確定" }, effects: [] }),
      }),
    },
  });

  it("draws the line on the difference of the two and reads it for every element the rule reached", async () => {
    const report = await check(
      spec("確定", {
        examples: examples(注文を確定する, {
          "ちょうど在庫分": {
            given: { 状態: "商品あり", 明細: [{ 数量: 5, 在庫数: 9 }, { 数量: 3, 在庫数: 3 }] },
            expect: { result: { 結果: "確定" }, effects: [] },
          },
        }),
        implementation: 在庫を確かめる,
      }),
    );

    expect(report.borders).toStrictEqual([
      {
        path: "@商品あり.明細[].数量 − @商品あり.明細[].在庫数",
        rule: "guard $.明細[].数量 <= $.明細[].在庫数",
        points: [
          { role: "ON", relation: "= 0", status: "met" },
          { role: "OFF", relation: "= 1", status: "gap" },
          { role: "IN", relation: "< 0", status: "met" },
          { role: "OUT", relation: "> 1", status: "gap" },
        ],
      },
    ]);
  });

  it("names no OFF point on the difference of two numbers, which has no step", async () => {
    const 比べる = behavior("比べる", {
      input: variants("状態", { 入力済み: object({ 予算: number(), 見積: number() }) }),
      result: object({}),
      effects: variants("種類", {}),
    });
    const 予算内か = implement(比べる, {
      cases: {
        入力済み: action("予算内か", {
          guards: 入力 => [入力.見積.$lte(入力.予算).$else(() => ({ result: {}, effects: [] }))],
          run: () => ({ result: {}, effects: [] }),
        }),
      },
    });
    const report = await check(
      spec("比較", { examples: examples(比べる, {}), implementation: 予算内か }),
    );

    expect(report.borders[0]!.points[1]).toStrictEqual({
      role: "OFF",
      relation: "neighbour not named",
      status: "not named",
    });
  });
});

describe("classes cut from a range an object invariant bounds", () => {
  it("reads the admitted range from an invariant written on the object holding the field", async () => {
    const 受け付ける = behavior("受け付ける", {
      input: variants("状態", {
        入力済み: object({ 合計: int() }).refine(v => v.合計.$gte(0)),
      }),
      result: object({}),
      effects: variants("種類", {}),
    });
    const 上限 = implement(受け付ける, {
      cases: {
        入力済み: action("上限", {
          guards: 入力 => [入力.合計.$lte(100).$else(() => ({ result: {}, effects: [] }))],
          run: () => ({ result: {}, effects: [] }),
        }),
      },
    });
    const report = await check(
      spec("上限", { examples: examples(受け付ける, {}), implementation: 上限 }),
    );

    expect(report.partitions).toMatchObject([{ missing: ["0 <= v <= 100", "100 < v"] }]);
  });
  it("excludes a guard point an invariant on the object holding the field refuses", async () => {
    const 受け付ける = behavior("受け付ける", {
      input: variants("状態", {
        入力済み: object({ 合計: int() }).refine(v => v.合計.$gte(0)),
      }),
      result: object({}),
      effects: variants("種類", {}),
    });
    const 下限 = implement(受け付ける, {
      cases: {
        入力済み: action("下限", {
          guards: 入力 => [入力.合計.$gte(0).$else(() => ({ result: {}, effects: [] }))],
          run: () => ({ result: {}, effects: [] }),
        }),
      },
    });
    const report = await check(
      spec("下限", { examples: examples(受け付ける, {}), implementation: 下限 }),
    );

    expect(report.borders[0]!.points.map(point => point.status)).toStrictEqual([
      "gap",
      "excluded",
      "gap",
      "excluded",
    ]);
  });
});

describe("elements a quantifier never reached", () => {
  const 注文を確定する = behavior("注文を確定する", {
    input: variants("状態", {
      商品あり: object({ 明細: array(object({ 数量: int(), 在庫数: int() })) }),
    }),
    result: variants("結果", { 確定: object({}), 不可: object({ 理由: string() }) }),
    effects: variants("種類", {}),
  });
  const 在庫を確かめる = implement(注文を確定する, {
    cases: {
      商品あり: action("在庫を確かめる", {
        guards: カート => [
          カート.明細.$all(明細 => 明細.数量.$lte(明細.在庫数)).$else(() => ({
            result: { 結果: "不可", 理由: "在庫不足" },
            effects: [],
          })),
        ],
        run: () => ({ result: { 結果: "確定" }, effects: [] }),
      }),
    },
  });

  it("does not let an element after the first one all() failed on meet a point", async () => {
    const report = await check(
      spec("確定", {
        examples: examples(注文を確定する, {
          "先頭の明細が在庫不足": {
            given: { 状態: "商品あり", 明細: [{ 数量: 4, 在庫数: 3 }, { 数量: 1, 在庫数: 5 }] },
            expect: { result: { 結果: "不可", 理由: "在庫不足" }, effects: [] },
          },
        }),
        implementation: 在庫を確かめる,
      }),
    );

    expect(report.borders[0]!.points.find(point => point.role === "IN")).toStrictEqual({
      role: "IN",
      relation: "< 0",
      status: "gap",
    });
  });
});

describe("generateExamples for guard borders", () => {
  const 注文を確定する = behavior("注文を確定する", {
    input: variants("状態", {
      商品あり: object({ 明細: array(object({ 数量: int(), 在庫数: int() })) }),
    }),
    result: variants("結果", { 確定: object({}), 不可: object({ 理由: string() }) }),
    effects: variants("種類", {}),
  });
  const 在庫を確かめる = implement(注文を確定する, {
    cases: {
      商品あり: action("在庫を確かめる", {
        guards: カート => [
          カート.明細.$all(明細 => 明細.数量.$lte(明細.在庫数)).$else(() => ({
            result: { 結果: "不可", 理由: "在庫不足" },
            effects: [],
          })),
        ],
        run: () => ({ result: { 結果: "確定" }, effects: [] }),
      }),
    },
  });

  it("moves one side of a compared pair so the difference stands at each point no row reached", () => {
    const existing = examples(注文を確定する, {
      "ちょうど在庫分": {
        given: { 状態: "商品あり", 明細: [{ 数量: 3, 在庫数: 3 }] },
        expect: { result: { 結果: "確定" }, effects: [] },
      },
    });

    expect(
      generate(existing, 在庫を確かめる).rows.map(row => ({ name: row.name, given: row.given })),
    ).toStrictEqual([
      {
        name: "注文を確定する: @商品あり.明細[].数量 − @商品あり.明細[].在庫数 OFF (= 1)",
        given: { 状態: "商品あり", 明細: [{ 数量: 4, 在庫数: 3 }] },
      },
      {
        name: "注文を確定する: @商品あり.明細[].数量 − @商品あり.明細[].在庫数 IN (< 0)",
        given: { 状態: "商品あり", 明細: [{ 数量: 2, 在庫数: 3 }] },
      },
      {
        name: "注文を確定する: @商品あり.明細[].数量 − @商品あり.明細[].在庫数 OUT (> 1)",
        given: { 状態: "商品あり", 明細: [{ 数量: 5, 在庫数: 3 }] },
      },
    ]);
  });
});

describe("classes a guard's threshold divides a position into", () => {
  it("cuts the range the invariants admit at the guard's threshold", async () => {
    const report = await check(
      spec("受付", {
        examples: examples(注文を受け付ける, { ...合計で(100000) }),
        implementation: 上限で分ける,
      }),
    );

    expect(report.partitions).toStrictEqual([
      {
        path: "@入力済み.合計",
        kind: "divided",
        covered: ["0 <= v <= 100000"],
        missing: ["100000 < v"],
        excluded: [],
      },
    ]);
  });

  const 点数を判定する = behavior("点数を判定する", {
    input: variants("状態", { 採点済み: object({ 点数: int() }) }),
    result: object({}),
    effects: variants("種類", {}),
  });
  const 判定 = (guards: (入力: TermOf<{ readonly 点数: number }>) => readonly (Rule & Condition)[]) =>
    implement(点数を判定する, {
      cases: {
        採点済み: action("判定", {
          guards: 入力 => guards(入力).map(condition => condition.$else(() => ({ result: {}, effects: [] }))),
          run: () => ({ result: {}, effects: [] }),
        }),
      },
    });
  const partitionsOf = async (implementation: ReturnType<typeof 判定>) =>
    (
      await check(
        spec("判定", { examples: examples(点数を判定する, {}), implementation }),
      )
    ).partitions;

  it("leaves a side open where no invariant bounds it", async () => {
    expect(await partitionsOf(判定(入力 => [入力.点数.$lte(59)]))).toMatchObject([
      { missing: ["v <= 59", "59 < v"] },
    ]);
  });

  it("merges the thresholds of several guards on one position into one partition", async () => {
    expect(
      await partitionsOf(判定(入力 => [入力.点数.$gt(10), 入力.点数.$gt(20)])),
    ).toMatchObject([{ missing: ["v <= 10", "10 < v <= 20", "20 < v"] }]);
  });

  it("divides neither position a guard compares with each other", async () => {
    const 比べる = behavior("比べる", {
      input: variants("状態", { 入力済み: object({ 数量: int(), 在庫数: int() }) }),
      result: object({}),
      effects: variants("種類", {}),
    });
    const 在庫内か = implement(比べる, {
      cases: {
        入力済み: action("在庫内か", {
          guards: 入力 => [入力.数量.$lte(入力.在庫数).$else(() => ({ result: {}, effects: [] }))],
          run: () => ({ result: {}, effects: [] }),
        }),
      },
    });
    const report = await check(
      spec("比較", { examples: examples(比べる, {}), implementation: 在庫内か }),
    );

    expect(report.partitions.map(partition => partition.kind)).toStrictEqual([
      "not-derivable",
      "not-derivable",
    ]);
  });

  it("offers a row in each class a guard threshold drew that no row is in", () => {
    const names = generate(examples(注文を受け付ける, { ...合計で(100000) }), 上限で分ける).rows.map(
      row => row.name,
    );

    expect(names.filter(name => name.includes(" = "))).toStrictEqual([
      "注文を受け付ける: @入力済み.合計 = 100000 < v",
    ]);
  });
});

describe("borders of a rule that names one value", () => {
  const 判定する = behavior("判定する", {
    input: variants("状態", { 入力済み: object({ 数量: int() }) }),
    result: object({}),
    effects: variants("種類", {}),
  });
  const pointsOf = async (condition: (入力: TermOf<{ readonly 数量: number }>) => Rule & Condition) => {
    const 判定 = implement(判定する, {
      cases: {
        入力済み: action("判定", {
          guards: 入力 => [condition(入力).$else(() => ({ result: {}, effects: [] }))],
          run: () => ({ result: {}, effects: [] }),
        }),
      },
    });
    const report = await check(
      spec("判定", { examples: examples(判定する, {}), implementation: 判定 }),
    );
    return report.borders[0]!.points;
  };

  it("owes an OFF point on each side of an equality and says it has no IN point", async () => {
    expect(await pointsOf(入力 => 入力.数量.$eq(10))).toStrictEqual([
      { role: "ON", relation: "= 10", status: "gap" },
      { role: "OFF", relation: "= 9", status: "gap" },
      { role: "OFF", relation: "= 11", status: "gap" },
      { role: "IN", relation: "none: the rule keeps a single value", status: "no point" },
      { role: "OUT", relation: "< 9", status: "gap" },
      { role: "OUT", relation: "> 11", status: "gap" },
    ]);
  });

  it("owes an ON point on each side of an inequality and says it has no OUT point", async () => {
    expect(await pointsOf(入力 => 入力.数量.$ne(10))).toStrictEqual([
      { role: "ON", relation: "= 9", status: "gap" },
      { role: "ON", relation: "= 11", status: "gap" },
      { role: "OFF", relation: "= 10", status: "gap" },
      { role: "IN", relation: "< 9", status: "gap" },
      { role: "IN", relation: "> 11", status: "gap" },
      { role: "OUT", relation: "none: the rule leaves out a single value", status: "no point" },
    ]);
  });

  it("parts the value an equality names from the values on either side of it", async () => {
    const 判定 = implement(判定する, {
      cases: {
        入力済み: action("判定", {
          guards: 入力 => [入力.数量.$eq(10).$else(() => ({ result: {}, effects: [] }))],
          run: () => ({ result: {}, effects: [] }),
        }),
      },
    });
    const report = await check(
      spec("判定", { examples: examples(判定する, {}), implementation: 判定 }),
    );

    expect(report.partitions).toMatchObject([{ missing: ["v < 10", "v = 10", "10 < v"] }]);
  });
});

describe("comparisons Chisel could not read", () => {
  it("reads two instants on their difference in nanoseconds", async () => {
    const 比べる = behavior("比べる", {
      input: variants("状態", { 入力済み: object({ 開始: instant(), 終了: instant() }) }),
      result: object({}),
      effects: variants("種類", {}),
    });
    const 順序 = implement(比べる, {
      cases: {
        入力済み: action("順序", {
          guards: 入力 => [入力.開始.$lt(入力.終了).$else(() => ({ result: {}, effects: [] }))],
          run: () => ({ result: {}, effects: [] }),
        }),
      },
    });
    const report = await check(
      spec("順序", { examples: examples(比べる, {}), implementation: 順序 }),
    );

    expect(report.borders[0]!.points.map(point => point.relation)).toStrictEqual([
      "= -1",
      "= 0",
      "< -1",
      "> 0",
    ]);
  });

  function orderedBy(field: Parameters<typeof object>[0][string]) {
    const 比べる = behavior("比べる", {
      input: variants("状態", { 入力済み: object({ 開始: field, 終了: field }) }),
      result: object({}),
      effects: variants("種類", {}),
    });
    const 順序 = implement(比べる, {
      cases: {
        入力済み: action("順序", {
          guards: 入力 => [
            (入力.開始 as unknown as TermOf<number>).$lt(入力.終了 as unknown as TermOf<number>).$else(() => ({
              result: {},
              effects: [],
            })),
          ],
          run: () => ({ result: {}, effects: [] }),
        }),
      },
    });
    return { 比べる, 順序 };
  }

  async function differenceRelations(field: Parameters<typeof object>[0][string]) {
    const { 比べる, 順序 } = orderedBy(field);
    const report = await check(spec("順序", { examples: examples(比べる, {}), implementation: 順序 }));
    return report.borders[0]!.points.map(point => point.relation);
  }

  function composedDifferenceRows(field: Parameters<typeof object>[0][string]) {
    const { 比べる, 順序 } = orderedBy(field);
    return generate(examples(比べる, {}), 順序)
      .rows.filter(row => row.name.includes(" − "))
      .map(row => {
        const given = row.given as { readonly 開始: unknown; readonly 終了: unknown };
        return `${row.name.slice(row.name.lastIndexOf(" − ") + " − @入力済み.終了 ".length)}: ${String(given.開始)} / ${String(given.終了)}`;
      });
  }

  it("reads two dates on their difference in days", async () => {
    expect(await differenceRelations(date())).toStrictEqual(["= -1", "= 0", "< -1", "> 0"]);
  });

  it("reads two times on their difference in nanoseconds", async () => {
    expect(await differenceRelations(time())).toStrictEqual(["= -1", "= 0", "< -1", "> 0"]);
  });

  it("reads two datetimes on their difference in nanoseconds", async () => {
    expect(await differenceRelations(datetime())).toStrictEqual(["= -1", "= 0", "< -1", "> 0"]);
  });

  it("places a row whose datetimes lie one nanosecond apart at the ON point, however far from 1970 they are", async () => {
    const { 比べる, 順序 } = orderedBy(datetime());
    const report = await check(
      spec("順序", {
        examples: examples(比べる, {
          "1ns 違い": {
            given: {
              状態: "入力済み",
              開始: Temporal.PlainDateTime.from("2026-01-01T09:00"),
              終了: Temporal.PlainDateTime.from("2026-01-01T09:00:00.000000001"),
            },
            expect: { result: {}, effects: [] },
          },
        } as never),
        implementation: 順序,
      }),
    );

    expect(report.borders[0]!.points.filter(point => point.status === "met").map(point => point.role)).toStrictEqual([
      "ON",
    ]);
  });

  it("places a row of dates in another calendar on their difference in days", async () => {
    const { 比べる, 順序 } = orderedBy(date());
    const report = await check(
      spec("順序", {
        examples: examples(比べる, {
          "グレゴリオ暦": {
            given: {
              状態: "入力済み",
              開始: Temporal.PlainDate.from("2026-01-01[u-ca=gregory]"),
              終了: Temporal.PlainDate.from("2026-01-02[u-ca=gregory]"),
            },
            expect: { result: {}, effects: [] },
          },
        } as never),
        implementation: 順序,
      }),
    );

    expect(report.borders[0]!.points.filter(point => point.status === "met").map(point => point.role)).toStrictEqual([
      "ON",
    ]);
  });

  it("composes a row on the difference of two dates by moving one of them in days", () => {
    expect(composedDifferenceRows(date())).toStrictEqual([
      "ON (= -1): 1999-12-31 / 2000-01-01",
      "IN (< -1): 1999-12-30 / 2000-01-01",
      "OUT (> 0): 2000-01-02 / 2000-01-01",
    ]);
  });

  it("composes a row on the difference of two times by moving the other one where the first would wrap past midnight", () => {
    expect(composedDifferenceRows(time())).toStrictEqual([
      "ON (= -1): 00:00:00 / 00:00:00.000000001",
      "IN (< -1): 00:00:00 / 00:00:00.000000002",
      "OUT (> 0): 00:00:00.000000001 / 00:00:00",
    ]);
  });

  it("names a comparison it drew no border for and leaves the verdict undetermined", async () => {
    const 比べる = behavior("比べる", {
      input: variants("状態", { 入力済み: object({ 姓: string(), 名: string() }) }),
      result: object({}),
      effects: variants("種類", {}),
    });
    const 並び = implement(比べる, {
      cases: {
        入力済み: action("並び", {
          guards: 入力 => [入力.姓.$lt(入力.名).$else(() => ({ result: {}, effects: [] }))],
          run: () => ({ result: {}, effects: [] }),
        }),
      },
    });
    const report = await check(
      spec("並び", { examples: examples(比べる, {}), implementation: 並び }),
    );

    expect(report.measures.comparisons).toStrictEqual({
      status: "partial",
      notRead: ["並び: $.姓 < $.名"],
    });
  });
});

describe("a guard on a length", () => {
  const 明細を確かめる = behavior("明細を確かめる", {
    input: variants("状態", { 入力済み: object({ 明細: array(int()), 上限: int() }) }),
    result: variants("結果", { 受付: object({}), 断る: object({}) }),
    effects: variants("種類", {}),
  });

  async function pointsReached(
    condition: (注文: TermOf<{ 状態: "入力済み"; 明細: number[]; 上限: number }>) => Rule & Condition,
    given: { 明細: number[]; 上限: number },
  ) {
    const 確かめる = implement(明細を確かめる, {
      cases: {
        入力済み: action("確かめる", {
          guards: 注文 => [condition(注文).$else(() => ({ result: { 結果: "断る" }, effects: [] }))],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const report = await check(
      spec("明細", {
        examples: examples(明細を確かめる, {
          "行": {
            given: { 状態: "入力済み", ...given },
            expect: { result: { 結果: "受付" }, effects: [] },
          },
        }),
        implementation: 確かめる,
      }),
    );
    return report.borders
      .filter(border => border.rule.startsWith("guard"))
      .flatMap(border => border.points.filter(point => point.status === "met"))
      .map(point => point.role);
  }

  it("places a row at the length it reached", async () => {
    expect(await pointsReached(注文 => 注文.明細.$length().$gt(0), { 明細: [1], 上限: 0 })).toStrictEqual([
      "ON",
    ]);
  });

  it("places a row at the difference between a length and another position", async () => {
    expect(
      await pointsReached(注文 => 注文.明細.$length().$lte(注文.上限), { 明細: [1, 2, 3], 上限: 3 }),
    ).toStrictEqual(["ON"]);
  });
});

describe("a guard point no row can reach", () => {
  const 数量を見る = behavior("数量を見る", {
    input: variants("状態", { 入力済み: object({ 数量: int() }) }),
    result: variants("結果", { 受付: object({}), 却下: object({}) }),
    effects: variants("種類", {}),
  });
  const 二段 = implement(数量を見る, {
    cases: {
      入力済み: action("二段", {
        guards: 入力 => [
          入力.数量.$gte(10).$and(入力.数量.$gte(5)).$else(() => ({
            result: { 結果: "却下" },
            effects: [],
          })),
        ],
        run: () => ({ result: { 結果: "受付" }, effects: [] }),
      }),
    },
  });

  it("owes no row at a point of a comparison only reached with values outside it", async () => {
    const report = await check(
      spec("二段", { examples: examples(数量を見る, {}), implementation: 二段 }),
    );

    expect(
      report.borders
        .find(border => border.rule === "guard $.数量 >= 5")!
        .points.map(point => `${point.role} ${point.status}`),
    ).toStrictEqual(["ON no row owed", "OFF no row owed", "IN gap", "OUT no row owed"]);
  });

  it("offers no row at such a point", () => {
    expect(
      generate(examples(数量を見る, {}), 二段).rows
        .map(row => row.name)
        .filter(name => /@入力済み\.数量 (ON \(= 5\)|OFF \(= 4\)|OUT \(< 4\))/.test(name)),
    ).toStrictEqual([]);
  });
});

describe("a point of a border between two positions no row can reach", () => {
  const 比べる = behavior("比べる", {
    input: variants("状態", { 入力済み: object({ 数量: int(), 上限: int() }) }),
    result: variants("結果", { 受付: object({}), 却下: object({}) }),
    effects: variants("種類", {}),
  });
  const 却下 = () => ({ result: { 結果: "却下" as const }, effects: [] });
  const 上限ちょうど = implement(比べる, {
    cases: {
      入力済み: action("上限ちょうど", {
        guards: 入力 => [入力.数量.$lte(入力.上限).$else(却下), 入力.数量.$gte(入力.上限).$else(却下)],
        run: () => ({ result: { 結果: "受付" }, effects: [] }),
      }),
    },
  });

  it("owes no row at a point of a later guard that an earlier guard leaves no value at, as Souther refutes it", async () => {
    const report = await check(
      spec("上限ちょうど", { examples: examples(比べる, {}), implementation: 上限ちょうど }),
    );

    expect(
      report.borders
        .find(border => border.rule === "guard $.数量 >= $.上限")!
        .points.map(point => `${point.role} ${point.status}`),
    ).toStrictEqual(["ON gap", "OFF gap", "IN no row owed", "OUT gap"]);
  });

  it("owes no row at a point on the far side of a later guard that an earlier guard stops short of", async () => {
    const 上限未満 = implement(比べる, {
      cases: {
        入力済み: action("上限未満", {
          guards: 入力 => [入力.数量.$lte(入力.上限).$else(却下), 入力.数量.$lt(入力.上限).$else(却下)],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const report = await check(spec("上限未満", { examples: examples(比べる, {}), implementation: 上限未満 }));

    expect(
      report.borders
        .find(border => border.rule === "guard $.数量 < $.上限")!
        .points.filter(point => point.status === "no row owed")
        .map(point => point.role),
    ).toStrictEqual(["OUT"]);
  });

  it("offers no row at a point no row can reach", () => {
    expect(
      generate(examples(比べる, {}), 上限ちょうど).rows
        .map(row => row.name)
        .filter(name => name.includes("@入力済み.数量 − @入力済み.上限 IN (> 0)")),
    ).toStrictEqual([]);
  });
});

describe("a border an input invariant draws between two positions", () => {
  const 受け付ける = behavior("受け付ける", {
    input: variants("状態", {
      入力済み: object({ 数量: int(), 上限: int() }).refine(v => v.数量.$lte(v.上限)),
    }),
    result: variants("結果", { 受付: object({}) }),
    effects: variants("種類", {}),
  });

  it("owes the ON and IN points of the difference and excludes the OFF and OUT points no value can be built at, as Souther does", async () => {
    const report = await check(spec("受け付ける", { examples: examples(受け付ける, {}) }));

    expect(report.borders.filter(border => border.rule.startsWith("invariant"))).toStrictEqual([
      {
        path: "@入力済み.数量 − @入力済み.上限",
        rule: "invariant $.数量 <= $.上限",
        points: [
          { role: "ON", relation: "= 0", status: "gap" },
          { role: "OFF", relation: "= 1", status: "excluded" },
          { role: "IN", relation: "< 0", status: "gap" },
          { role: "OUT", relation: "> 1", status: "excluded" },
        ],
      },
    ]);
  });

  it("offers a row at a point of a border between the lengths of two arrays, resizing one of them", () => {
    const 並べる = behavior("並べる", {
      input: variants("状態", {
        入力済み: object({ 甲: array(int()), 乙: array(int()) }).refine(v => v.甲.$length().$lte(v.乙.$length())),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const { rows, notComposed } = generate(examples(並べる, {}));

    expect({
      rows: rows
        .filter(row => row.name.startsWith("並べる: length(@入力済み.甲) − length(@入力済み.乙)"))
        .map(row => ({ name: row.name, parsed: 並べる.input.parse(row.given).success })),
      notComposed,
    }).toStrictEqual({
      rows: [{ name: "並べる: length(@入力済み.甲) − length(@入力済み.乙) IN (< 0)", parsed: true }],
      notComposed: [],
    });
  });

  it("excludes a point of one invariant that another invariant on the same difference refuses, as it does on one position", async () => {
    const 一致させる = behavior("一致させる", {
      input: variants("状態", {
        入力済み: object({ 数量: int(), 上限: int() })
          .refine(v => v.数量.$lte(v.上限))
          .refine(v => v.上限.$lte(v.数量)),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("一致させる", { examples: examples(一致させる, {}) }));

    expect(
      report.borders
        .filter(border => border.rule.startsWith("invariant"))
        .map(border => `${border.rule}: ${border.points.map(point => `${point.role} ${point.status}`).join(", ")}`),
    ).toStrictEqual([
      "invariant $.数量 <= $.上限: ON gap, OFF excluded, IN excluded, OUT excluded",
      "invariant $.上限 <= $.数量: ON gap, OFF excluded, IN excluded, OUT excluded",
    ]);
  });

  it("excludes a refused point of a border between two decimals, whose difference is counted in units", async () => {
    const 一致させる = behavior("一致させる", {
      input: variants("状態", {
        入力済み: object({ 数量: decimal(2), 上限: decimal(2) })
          .refine(v => v.数量.$lte(v.上限))
          .refine(v => v.上限.$lte(v.数量)),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("一致させる", { examples: examples(一致させる, {}) }));

    expect({
      borders: report.borders
        .filter(border => border.rule.startsWith("invariant"))
        .map(border => `${border.rule}: ${border.points.map(point => `${point.role} ${point.status}`).join(", ")}`),
      modelIssues: report.modelIssues,
    }).toStrictEqual({
      borders: [
        "invariant $.数量 <= $.上限: ON gap, OFF excluded, IN excluded, OUT excluded",
        "invariant $.上限 <= $.数量: ON gap, OFF excluded, IN excluded, OUT excluded",
      ],
      modelIssues: [],
    });
  });

  it("meets a point of an invariant an object a field holds declares by an answered row writing it", async () => {
    const 範囲 = behavior("範囲", {
      input: variants("状態", {
        入力済み: object({ 範囲: object({ 下限: int(), 上限: int() }).refine(v => v.下限.$lte(v.上限)) }),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(
      spec("範囲", {
        examples: examples(範囲, {
          等しい: {
            given: { 状態: "入力済み", 範囲: { 下限: 3, 上限: 3 } },
            expect: { result: { 結果: "受付" }, effects: [] },
          },
        }),
      }),
    );

    expect(
      report.borders
        .filter(border => border.rule.startsWith("invariant"))
        .map(border => border.points.map(point => `${point.role} ${point.status}`).join(", ")),
    ).toStrictEqual(["ON met, OFF excluded, IN gap, OUT excluded"]);
  });

  it("draws the border of an invariant an object a field holds declares, under the field's path", async () => {
    const 範囲 = behavior("範囲", {
      input: variants("状態", {
        入力済み: object({ 範囲: object({ 下限: int(), 上限: int() }).refine(v => v.下限.$lte(v.上限)) }),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("範囲", { examples: examples(範囲, {}) }));

    expect(
      report.borders
        .filter(border => border.rule.startsWith("invariant"))
        .map(border => `${border.path}: ${border.points.map(point => `${point.role} ${point.status}`).join(", ")}`),
    ).toStrictEqual(["@入力済み.範囲.下限 − @入力済み.範囲.上限: ON gap, OFF excluded, IN gap, OUT excluded"]);
  });

  it("draws no border for an invariant comparing a position with itself, which every value keeps", async () => {
    const 自明 = behavior("自明", {
      input: variants("状態", { 入力済み: object({ 数量: int() }).refine(v => v.数量.$lte(v.数量)) }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("自明", { examples: examples(自明, {}) }));

    expect({
      borders: report.borders.filter(border => border.rule.startsWith("invariant")),
      modelIssues: report.modelIssues,
    }).toStrictEqual({ borders: [], modelIssues: [] });
  });

  it("reports an invariant comparing a position with itself that no value keeps as a model error", async () => {
    const 不能 = behavior("不能", {
      input: variants("状態", { 入力済み: object({ 数量: int() }).refine(v => v.数量.$lt(v.数量)) }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("不能", { examples: examples(不能, {}) }));

    expect({
      borders: report.borders.filter(border => border.rule.startsWith("invariant")),
      modelIssues: report.modelIssues,
    }).toStrictEqual({ borders: [], modelIssues: ["@入力済み: no value satisfies the invariants (invariant $.数量 < $.数量)"] });
  });

  it("reports a self-cancelling invariant on decimals compared with a decimal that no value keeps as a model error", async () => {
    const 小数 = behavior("小数", {
      input: variants("状態", {
        入力済み: object({ 額: decimal(2) }).refine(v => v.額.$minus(v.額).$ne(new Decimal(0))),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("小数", { examples: examples(小数, {}) }));

    expect(report.modelIssues).toStrictEqual(["@入力済み: no value satisfies the invariants (invariant 0 != 0)"]);
  });

  it("reports invariants on two positions that leave no value even when an expression over them is also ordered", async () => {
    const 矛盾と式 = behavior("矛盾と式", {
      input: variants("状態", {
        入力済み: object({ 数量: int(), 上限: int() })
          .refine(v => v.数量.$lte(v.上限))
          .refine(v => v.上限.$lt(v.数量))
          .refine(v => v.数量.$plus(v.上限).$lte(0)),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("矛盾と式", { examples: examples(矛盾と式, {}) }));

    expect(report.modelIssues).toStrictEqual([
      "@入力済み.数量 − @入力済み.上限: no value satisfies the invariants (invariant $.数量 <= $.上限, invariant $.上限 < $.数量)",
    ]);
  });

  it("reports no model error for orderings of one difference that a band of values keeps", async () => {
    const 帯 = behavior("帯", {
      input: variants("状態", {
        入力済み: object({ 数量: int(), 上限: int() })
          .refine(v => v.数量.$gt(v.上限))
          .refine(v => v.数量.$lt(v.上限.$plus(10))),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("帯", { examples: examples(帯, {}) }));

    expect(report.modelIssues).toStrictEqual([]);
  });

  it("tells apart a key holding a NUL from the nested path it would spell when joined", async () => {
    const 紛らわしい = behavior("紛らわしい", {
      input: variants("状態", {
        入力済み: object({ "a\u0000b": int(), a: object({ b: int() }) }).refine(v => v["a\u0000b"].$minus(v.a.b).$lt(0)),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("紛らわしい", { examples: examples(紛らわしい, {}) }));

    expect(report.modelIssues).toStrictEqual([]);
  });

  it("excludes no point of an invariant by another that reads the same fields through another expression", async () => {
    const 二つの式 = behavior("二つの式", {
      input: variants("状態", {
        入力済み: object({ 数量: int(), 上限: int() })
          .refine(v => v.数量.$plus(v.上限).$lte(0))
          .refine(v => v.数量.$minus(v.上限).$gte(0)),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("二つの式", { examples: examples(二つの式, {}) }));

    expect(
      report.borders
        .filter(border => border.rule.startsWith("invariant"))
        .map(border => `${border.rule}: ${border.points.map(point => `${point.role} ${point.status}`).join(", ")}`),
    ).toStrictEqual([
      "invariant $.数量 + $.上限 <= 0: ON gap, OFF excluded, IN gap, OUT excluded",
      "invariant $.数量 - $.上限 >= 0: ON gap, OFF excluded, IN gap, OUT excluded",
    ]);
  });

  it("reports invariants on two positions that leave no value as a model error, as it does for one position", async () => {
    const 矛盾する = behavior("矛盾する", {
      input: variants("状態", {
        入力済み: object({ 数量: int(), 上限: int() })
          .refine(v => v.数量.$lte(v.上限))
          .refine(v => v.上限.$lt(v.数量)),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("矛盾する", { examples: examples(矛盾する, {}) }));

    expect(report.modelIssues).toStrictEqual([
      "@入力済み.数量 − @入力済み.上限: no value satisfies the invariants (invariant $.数量 <= $.上限, invariant $.上限 < $.数量)",
    ]);
  });

  it("draws no border when the behavior disregards either of the two positions", async () => {
    const 無視する = behavior("無視する", {
      input: variants("状態", {
        入力済み: object({ 数量: int(), 上限: int() }).refine(v => v.数量.$lte(v.上限)),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
      disregards: { 入力済み: r => [r.上限] },
    });
    const report = await check(spec("無視する", { examples: examples(無視する, {}) }));

    expect(report.borders.filter(border => border.rule.startsWith("invariant"))).toStrictEqual([]);
  });

  it("moves the other side of the difference when moving the first would break its own bound", () => {
    const 下限あり = behavior("下限あり", {
      input: variants("状態", {
        入力済み: object({ 数量: int().min(0), 上限: int() }).refine(v => v.数量.$lte(v.上限)),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const { rows, notComposed } = generate(examples(下限あり, {}));

    expect({
      rows: rows
        .filter(row => row.name.startsWith("下限あり: @入力済み.数量 − @入力済み.上限"))
        .map(row => ({ name: row.name, given: row.given })),
      notComposed: notComposed.filter(line => line.startsWith("下限あり: @入力済み.数量 − @入力済み.上限")),
    }).toStrictEqual({
      rows: [
        { name: "下限あり: @入力済み.数量 − @入力済み.上限 IN (< 0)", given: { 状態: "入力済み", 数量: 0, 上限: 1 } },
      ],
      notComposed: [],
    });
  });

  it("names the border after the invariant it was drawn from, as a named invariant on one position does", async () => {
    const 名付ける = behavior("名付ける", {
      input: variants("状態", {
        入力済み: object({ 数量: int(), 上限: int() }).refine("上限まで", v => v.数量.$lte(v.上限)),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("名付ける", { examples: examples(名付ける, {}) }));

    expect(report.borders.filter(border => border.rule.startsWith("invariant")).map(border => border.rule)).toStrictEqual([
      "invariant 上限まで: $.数量 <= $.上限",
    ]);
  });

  it("draws the border of an invariant written on the input sum under every case it is passed down to", async () => {
    const 仕分ける = behavior("仕分ける", {
      input: variants("状態", {
        通常: object({ 数量: int(), 上限: int() }),
        至急: object({ 数量: int(), 上限: int() }),
      }).refine(v => v.数量.$lte(v.上限)),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("仕分ける", { examples: examples(仕分ける, {}) }));

    expect(report.borders.filter(border => border.rule.startsWith("invariant")).map(border => border.path)).toStrictEqual([
      "@通常.数量 − @通常.上限",
      "@至急.数量 − @至急.上限",
    ]);
  });

  it("offers a row inside the invariant at each point no row stands at", () => {
    const rows = generate(examples(受け付ける, {})).rows;

    expect(
      rows
        .filter(row => row.name.startsWith("受け付ける: @入力済み.数量 − @入力済み.上限"))
        .map(row => ({ name: row.name, parsed: 受け付ける.input.parse(row.given).success })),
    ).toStrictEqual([{ name: "受け付ける: @入力済み.数量 − @入力済み.上限 IN (< 0)", parsed: true }]);
  });
});

describe("a guard comparing an expression of positions", () => {
  it("draws the border on the expression and meets its points by the rows that reached it, as Souther does", async () => {
    const 釣り合わせる = behavior("釣り合わせる", {
      input: variants("状態", { 入力済み: object({ 甲: int(), 乙: int(), 丙: int() }) }),
      result: variants("結果", { 受付: object({}), 却下: object({}) }),
      effects: variants("種類", {}),
    });
    const 差まで = implement(釣り合わせる, {
      cases: {
        入力済み: action("差まで", {
          guards: 入力 => [入力.甲.$gte(入力.乙.$minus(入力.丙)).$else(() => ({ result: { 結果: "却下" }, effects: [] }))],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const report = await check(
      spec("差まで", {
        examples: examples(釣り合わせる, {
          足りる: { given: { 状態: "入力済み", 甲: 2, 乙: 5, 丙: 3 }, expect: { result: { 結果: "受付" }, effects: [] } },
          足りない: { given: { 状態: "入力済み", 甲: 1, 乙: 5, 丙: 3 }, expect: { result: { 結果: "却下" }, effects: [] } },
        }),
        implementation: 差まで,
      }),
    );

    expect({
      failures: report.failures,
      comparisons: report.measures.comparisons,
      border: report.borders.find(border => border.rule === "guard $.甲 >= $.乙 - $.丙"),
    }).toStrictEqual({
      failures: [],
      comparisons: { status: "complete" },
      border: {
        path: "@入力済み.甲 − @入力済み.乙 + @入力済み.丙",
        rule: "guard $.甲 >= $.乙 - $.丙",
        points: [
          { role: "ON", relation: "= 0", status: "met" },
          { role: "OFF", relation: "= -1", status: "met" },
          { role: "IN", relation: "> 0", status: "gap" },
          { role: "OUT", relation: "< -1", status: "gap" },
        ],
      },
    });
  });

  const 釣り合わせる = behavior("釣り合わせる", {
    input: variants("状態", { 入力済み: object({ 甲: int(), 乙: int(), 丙: int() }) }),
    result: variants("結果", { 受付: object({}), 却下: object({}) }),
    effects: variants("種類", {}),
  });
  const 却下 = () => ({ result: { 結果: "却下" as const }, effects: [] });

  it("offers a row at each point of the expression's border by moving one of its positions", () => {
    const 差まで = implement(釣り合わせる, {
      cases: {
        入力済み: action("差まで", {
          guards: 入力 => [入力.甲.$gte(入力.乙.$minus(入力.丙)).$else(却下)],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const { rows, notComposed } = generate(examples(釣り合わせる, {}), 差まで);
    const value = (given: unknown) => {
      const { 甲, 乙, 丙 } = given as { 甲: number; 乙: number; 丙: number };
      return 甲 - 乙 + 丙;
    };

    expect({
      rows: rows
        .filter(row => row.name.startsWith("釣り合わせる: @入力済み.甲 − @入力済み.乙 + @入力済み.丙"))
        .map(row => [row.name.slice("釣り合わせる: @入力済み.甲 − @入力済み.乙 + @入力済み.丙 ".length), value(row.given)]),
      notComposed: notComposed.filter(line => line.includes("@入力済み.甲 − @入力済み.乙")),
    }).toStrictEqual({ rows: [["OFF (= -1)", -1], ["IN (> 0)", 1], ["OUT (< -1)", -2]], notComposed: [] });
  });

  const 挟む = implement(釣り合わせる, {
    cases: {
      入力済み: action("挟む", {
        guards: 入力 => [
          入力.甲.$lte(入力.乙.$minus(入力.丙)).$else(却下),
          入力.甲.$gte(入力.乙.$minus(入力.丙)).$else(却下),
        ],
        run: () => ({ result: { 結果: "受付" }, effects: [] }),
      }),
    },
  });

  it("owes no row at a point of a later guard on an expression that an earlier guard on it leaves no value at", async () => {
    const report = await check(spec("挟む", { examples: examples(釣り合わせる, {}), implementation: 挟む }));

    expect(
      report.borders
        .find(border => border.rule === "guard $.甲 >= $.乙 - $.丙")!
        .points.map(point => `${point.role} ${point.status}`),
    ).toStrictEqual(["ON gap", "OFF gap", "IN no row owed", "OUT gap"]);
  });

  it("reads two guards as comparing one expression however each is written, its constant included", async () => {
    const 余裕ちょうど = implement(釣り合わせる, {
      cases: {
        入力済み: action("余裕ちょうど", {
          guards: 入力 => [
            入力.甲.$plus(2).$lte(入力.乙).$else(却下),
            入力.乙.$minus(2).$lte(入力.甲).$else(却下),
          ],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const report = await check(
      spec("余裕ちょうど", { examples: examples(釣り合わせる, {}), implementation: 余裕ちょうど }),
    );

    expect(
      report.borders
        .find(border => border.rule === "guard $.乙 - 2 <= $.甲")!
        .points.map(point => `${point.role} ${point.status}`),
    ).toStrictEqual(["ON gap", "OFF gap", "IN no row owed", "OUT gap"]);
  });

  it("settles the ways through guards on one expression by the values the expression can take", async () => {
    const report = await check(spec("挟む", { examples: examples(釣り合わせる, {}), implementation: 挟む }));

    expect(
      report.measures.rules.status === "complete" ? report.measures.rules.rules.map(rule => rule.status) : [],
    ).toStrictEqual(["gap", "gap", "gap"]);
  });

  it("settles a way when a position of the expression is also compared on its own, by the range that leaves it", async () => {
    const 下限つき = implement(釣り合わせる, {
      cases: {
        入力済み: action("下限つき", {
          guards: 入力 => [入力.甲.$gte(10).$else(却下), 入力.甲.$lte(入力.乙.$minus(入力.丙)).$else(却下)],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const report = await check(spec("下限つき", { examples: examples(釣り合わせる, {}), implementation: 下限つき }));

    expect(
      report.measures.rules.status === "complete" ? report.measures.rules.rules.map(rule => rule.status) : [],
    ).toStrictEqual(["gap", "gap", "gap"]);
  });

  it("leaves a way undecided when a position of the expression is part of another expression too", async () => {
    const 二つの式 = implement(釣り合わせる, {
      cases: {
        入力済み: action("二つの式", {
          guards: 入力 => [
            入力.甲.$gte(入力.乙.$plus(入力.丙)).$else(却下),
            入力.甲.$lte(入力.乙.$minus(入力.丙)).$else(却下),
          ],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const report = await check(spec("二つの式", { examples: examples(釣り合わせる, {}), implementation: 二つの式 }));

    expect(
      report.measures.rules.status === "complete" ? report.measures.rules.rules.map(rule => rule.status) : [],
    ).toStrictEqual(["undecided", "undecided", "gap"]);
  });

  it("names the points of an expression no position of which is counted once, rather than offer a row it cannot write", () => {
    const 倍 = implement(釣り合わせる, {
      cases: {
        入力済み: action("倍", {
          guards: 入力 => [入力.甲.$plus(入力.甲).$gte(入力.乙.$plus(入力.乙)).$else(却下)],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const { rows, notComposed } = generate(examples(釣り合わせる, {}), 倍);

    expect({
      rows: rows.filter(row => row.name.includes("2 * @入力済み.甲")).map(row => row.name),
      notComposed: notComposed.filter(line => line.includes("2 * @入力済み.甲")).length,
    }).toStrictEqual({ rows: [], notComposed: 3 });
  });

  const 下限のある = behavior("下限のある", {
    input: variants("状態", { 入力済み: object({ 甲: int().min(0), 乙: int().min(0), 丙: int().min(0) }) }),
    result: variants("結果", { 受付: object({}), 却下: object({}) }),
    effects: variants("種類", {}),
  });
  const 下限のある差まで = implement(下限のある, {
    cases: {
      入力済み: action("下限のある差まで", {
        guards: 入力 => [入力.甲.$gte(入力.乙.$minus(入力.丙)).$else(却下)],
        run: () => ({ result: { 結果: "受付" }, effects: [] }),
      }),
    },
  });

  it("owes a row at each point of an expression of three bounded positions that their ranges reach", async () => {
    const report = await check(
      spec("下限のある差まで", { examples: examples(下限のある, {}), implementation: 下限のある差まで }),
    );

    expect(
      report.borders
        .find(border => border.rule === "guard $.甲 >= $.乙 - $.丙")!
        .points.map(point => `${point.role} ${point.status}`),
    ).toStrictEqual(["ON gap", "OFF gap", "IN gap", "OUT gap"]);
  });

  it("owes no row at a point of an expression that the ranges of its positions leave no value at", async () => {
    const 上限のある = behavior("上限のある", {
      input: variants("状態", { 入力済み: object({ 甲: int().min(0), 乙: int().max(0), 丙: int().min(0) }) }),
      result: variants("結果", { 受付: object({}), 却下: object({}) }),
      effects: variants("種類", {}),
    });
    const 上限のある差まで = implement(上限のある, {
      cases: {
        入力済み: action("上限のある差まで", {
          guards: 入力 => [入力.甲.$gte(入力.乙.$minus(入力.丙)).$else(却下)],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const report = await check(
      spec("上限のある差まで", { examples: examples(上限のある, {}), implementation: 上限のある差まで }),
    );

    expect(
      report.borders
        .find(border => border.rule === "guard $.甲 >= $.乙 - $.丙")!
        .points.map(point => `${point.role} ${point.status}`),
    ).toStrictEqual(["ON gap", "OFF no row owed", "IN gap", "OUT no row owed"]);
  });

  it("offers rows standing at every point of an expression of three bounded positions, moving a part its bound lets move", () => {
    const { rows, notComposed } = generate(examples(下限のある, {}), 下限のある差まで);
    const values = rows.map(row => {
      const { 甲, 乙, 丙 } = row.given as { 甲: number; 乙: number; 丙: number };
      return 甲 - 乙 + 丙;
    });

    expect({
      ON: values.some(value => value === 0),
      OFF: values.some(value => value === -1),
      IN: values.some(value => value > 0),
      OUT: values.some(value => value < -1),
      notComposed: notComposed.filter(line => line.includes("@入力済み.甲 − @入力済み.乙")),
    }).toStrictEqual({ ON: true, OFF: true, IN: true, OUT: true, notComposed: [] });
  });

  it("owes no row on a way through an expression of two positions that their own bounds leave no value at", async () => {
    const 届かない = implement(釣り合わせる, {
      cases: {
        入力済み: action("届かない", {
          guards: 入力 => [
            入力.甲.$lte(3).$else(却下),
            入力.乙.$gte(0).$else(却下),
            入力.甲.$minus(入力.乙).$gte(5).$else(却下),
          ],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const report = await check(spec("届かない", { examples: examples(釣り合わせる, {}), implementation: 届かない }));

    expect(
      report.measures.rules.status === "complete" ? report.measures.rules.rules.map(rule => rule.status) : [],
    ).toStrictEqual(["no row owed", "gap", "gap", "gap"]);
  });

  it("writes a point of an expression holding the length of a stand-in at the coordinate it names", () => {
    const 依存の長さ = behavior("依存の長さ", {
      input: variants("状態", { 入力済み: object({ 甲: int() }) }),
      result: variants("結果", { 受付: object({}), 却下: object({}) }),
      effects: variants("種類", {}),
      dependencies: { 明細: dependency(array(int())) },
    });
    const 長さまで = implement(依存の長さ, {
      cases: {
        入力済み: action("長さまで", {
          guards: (入力, deps) => [入力.甲.$plus(deps.明細.$length()).$lte(10).$else(却下)],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const { rows } = generate(
      examples(依存の長さ, {
        三つ: { given: { 状態: "入力済み", 甲: 0 }, with: { 明細: [1, 2, 3] }, expect: { result: { 結果: "受付" }, effects: [] } },
      }),
      長さまで,
    );

    expect(
      rows.filter(row => row.name.includes(" ON ")).map(row => (row.given as { 甲: number }).甲),
    ).toStrictEqual([7]);
  });

  it("owes no row at a point of a guard that an input invariant ordering the same fields refuses", async () => {
    const 揃える = behavior("揃える", {
      input: variants("状態", { 入力済み: object({ 甲: int(), 乙: int() }).refine(v => v.甲.$lte(v.乙)) }),
      result: variants("結果", { 受付: object({}), 却下: object({}) }),
      effects: variants("種類", {}),
    });
    const 同じ式 = implement(揃える, {
      cases: {
        入力済み: action("同じ式", {
          guards: 入力 => [入力.甲.$lte(入力.乙).$else(却下)],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const report = await check(spec("同じ式", { examples: examples(揃える, {}), implementation: 同じ式 }));

    expect(
      report.borders
        .find(border => border.rule === "guard $.甲 <= $.乙")!
        .points.map(point => `${point.role} ${point.status}`),
    ).toStrictEqual(["ON gap", "OFF no row owed", "IN gap", "OUT no row owed"]);
  });

  it("still owes rows at the points of an expression whose positions an input invariant also orders", async () => {
    const 訂正 = behavior("訂正", {
      input: variants("状態", {
        入力済み: object({ 甲: int().min(0), 乙: int().min(1), 丙: int().min(0) }).refine(v => v.丙.$lt(v.乙)),
      }),
      result: variants("結果", { 受付: object({}), 却下: object({}) }),
      effects: variants("種類", {}),
    });
    const 差まで = implement(訂正, {
      cases: {
        入力済み: action("差まで", {
          guards: 入力 => [入力.甲.$gte(入力.乙.$minus(入力.丙)).$else(却下)],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const report = await check(spec("差まで", { examples: examples(訂正, {}), implementation: 差まで }));

    expect(
      report.borders
        .find(border => border.rule === "guard $.甲 >= $.乙 - $.丙")!
        .points.map(point => `${point.role} ${point.status}`),
    ).toStrictEqual(["ON gap", "OFF gap", "IN gap", "OUT gap"]);
  });

  it("owes no row at a point of a guard that an input invariant comparing the same expression with a constant refuses", async () => {
    const 和 = behavior("和", {
      input: variants("状態", { 入力済み: object({ 甲: int(), 乙: int() }).refine(v => v.甲.$plus(v.乙).$gte(0)) }),
      result: variants("結果", { 受付: object({}), 却下: object({}) }),
      effects: variants("種類", {}),
    });
    const 和まで = implement(和, {
      cases: {
        入力済み: action("和まで", {
          guards: 入力 => [入力.甲.$plus(入力.乙).$gte(0).$else(却下)],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const report = await check(spec("和まで", { examples: examples(和, {}), implementation: 和まで }));

    expect(
      report.borders
        .find(border => border.rule === "guard $.甲 + $.乙 >= 0")!
        .points.map(point => `${point.role} ${point.status}`),
    ).toStrictEqual(["ON gap", "OFF no row owed", "IN gap", "OUT no row owed"]);
  });

  it("writes a point of an expression by moving a part that still reaches the guard, past an earlier guard on another", () => {
    const 先に = implement(釣り合わせる, {
      cases: {
        入力済み: action("先に", {
          guards: 入力 => [入力.甲.$lte(0).$else(却下), 入力.甲.$plus(入力.乙).$gte(10).$else(却下)],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const { rows } = generate(examples(釣り合わせる, {}), 先に);
    const on = rows.find(row => row.name === "釣り合わせる: @入力済み.甲 + @入力済み.乙 − 10 ON (= 0)")?.given as
      | { 甲: number; 乙: number }
      | undefined;

    expect(on !== undefined && on.甲 <= 0 && on.甲 + on.乙 === 10).toBe(true);
  });

  it("carries a constant of the expression into the border's name", async () => {
    const 余裕 = implement(釣り合わせる, {
      cases: {
        入力済み: action("余裕", {
          guards: 入力 => [入力.甲.$plus(2).$lte(入力.乙).$else(却下)],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const report = await check(spec("余裕", { examples: examples(釣り合わせる, {}), implementation: 余裕 }));

    expect(report.borders.map(border => border.path)).toContain("@入力済み.甲 − @入力済み.乙 + 2");
  });

  it("draws the border of an input invariant comparing an expression, owing its ON and IN points", async () => {
    const 制約 = behavior("制約", {
      input: variants("状態", {
        入力済み: object({ 甲: int(), 乙: int(), 丙: int() }).refine(v => v.甲.$lte(v.乙.$minus(v.丙))),
      }),
      result: variants("結果", { 受付: object({}) }),
      effects: variants("種類", {}),
    });
    const report = await check(spec("制約", { examples: examples(制約, {}) }));

    expect(
      report.borders.map(border => `${border.path}: ${border.points.map(point => `${point.role} ${point.status}`).join(", ")}`),
    ).toStrictEqual(["@入力済み.甲 − @入力済み.乙 + @入力済み.丙: ON gap, OFF excluded, IN gap, OUT excluded"]);
  });
});

describe("a guard point between two positions one of which has a bound of its own", () => {
  it("moves the other side when moving the first would break the first one's bound", () => {
    const 比べる = behavior("比べる", {
      input: variants("状態", { 入力済み: object({ 数量: int().min(0), 上限: int() }) }),
      result: variants("結果", { 受付: object({}), 却下: object({}) }),
      effects: variants("種類", {}),
    });
    const 上限まで = implement(比べる, {
      cases: {
        入力済み: action("上限まで", {
          guards: 入力 => [入力.数量.$lte(入力.上限).$else(() => ({ result: { 結果: "却下" }, effects: [] }))],
          run: () => ({ result: { 結果: "受付" }, effects: [] }),
        }),
      },
    });
    const { rows, notComposed } = generate(examples(比べる, {}), 上限まで);

    expect({
      given: rows.find(row => row.name === "比べる: @入力済み.数量 − @入力済み.上限 IN (< 0)")?.given,
      notComposed: notComposed.filter(line => line.includes("@入力済み.数量 − @入力済み.上限")),
    }).toStrictEqual({ given: { 状態: "入力済み", 数量: 0, 上限: 1 }, notComposed: [] });
  });
});

describe("an equality between two positions", () => {
  const 照合する = behavior("照合する", {
    input: variants("状態", { 入力済み: object({ 請求額: int(), 入金額: int() }) }),
    result: variants("結果", { 一致: object({}), 不一致: object({}) }),
    effects: variants("種類", {}),
  });

  async function reportFor(condition: (入力: TermOf<{ 状態: "入力済み"; 請求額: number; 入金額: number }>) => Rule & Condition) {
    const 照合 = implement(照合する, {
      cases: {
        入力済み: action("照合", {
          guards: 入力 => [condition(入力).$else(() => ({ result: { 結果: "不一致" }, effects: [] }))],
          run: () => ({ result: { 結果: "一致" }, effects: [] }),
        }),
      },
    });
    return check(
      spec("照合", { examples: examples(照合する, {}), implementation: 照合 }),
    );
  }

  it("draws no border, since the arms already put a whole arm on each side of the line", async () => {
    const report = await reportFor(入力 => 入力.請求額.$eq(入力.入金額));

    expect(report.borders.filter(border => border.rule.startsWith("guard"))).toStrictEqual([]);
  });

  it("counts an equality as read, not as a comparison Chisel cannot read", async () => {
    const report = await reportFor(入力 => 入力.請求額.$ne(入力.入金額));

    expect(report.measures.comparisons).toStrictEqual({ status: "complete" });
  });
});

describe("a guard on a field the cases of a sum share", () => {
  it("draws a border under each case, held to the bounds that case declares", async () => {
    const sum = variants("t", { a: object({ n: int().min(10) }), b: object({ n: int().min(0) }) });
    const definition = behavior("shared field", { input: variants("kind", { go: object({ s: sum }) }), result: int(), effects: variants("kind", {}) });
    const implementation = implement(definition, { cases: { go: action("g", {
      guards: input => [input.s.n.$gte(5).$else(() => ({ result: 0, effects: [] }))], run: () => ({ result: 1, effects: [] }),
    }) } });
    const rows = examples(definition, { b: { given: { kind: "go", s: { t: "b", n: 5 } }, expect: { result: 1, effects: [] } } });
    const report = await check(spec("shared field", { implementation, examples: rows }));
    const points = report.borders.filter(border => border.rule === "guard $.s.n >= 5").map(border => border.points.map(point => `${point.role} ${point.status}`));
    expect(points).toStrictEqual([
      ["ON excluded", "OFF excluded", "IN gap", "OUT excluded"],
      ["ON met", "OFF gap", "IN gap", "OUT gap"],
    ]);
  });
});

describe("a guard on a field the cases of a sum share, read from an element of an iteration", () => {
  it("is met only by an element of the case the border is drawn under", async () => {
    const sum = variants("t", { a: object({ n: int().min(10) }), b: object({ n: int().min(0) }) });
    const definition = behavior("shared element", { input: variants("kind", { go: object({ xs: array(sum) }) }), result: array(int()), effects: variants("kind", {}) });
    const implementation = implement(definition, { cases: { go: model("go", input => ({
      result: mapOf(sum, int(), input.xs, x => choose(x.n.$gte(5), 1, 0)), effects: [],
    })) } });
    const rows = examples(definition, { b: { given: { kind: "go", xs: [{ t: "a", n: 10 }] }, expect: { result: [1], effects: [] } } });
    const report = await check(spec("shared element", { implementation, examples: rows }));
    const points = report.borders.filter(border => border.rule.startsWith("guard") && border.rule.includes(">= 5")).map(border => border.points.map(point => `${point.role} ${point.status}`));
    expect(points).toStrictEqual([["ON excluded", "OFF excluded", "IN met", "OUT excluded"], ["ON gap", "OFF gap", "IN gap", "OUT gap"]]);
  });
});

describe("a guard on a field of a sum's case whose own invariant bounds the field", () => {
  it("excludes the points that invariant refuses", async () => {
    const sum = variants("t", { a: object({ n: int() }).refine(value => value.n.$gte(10)), b: object({ n: int().min(0) }) });
    const definition = behavior("case invariant", { input: variants("kind", { go: object({ s: sum }) }), result: int(), effects: variants("kind", {}) });
    const implementation = implement(definition, { cases: { go: action("g", {
      guards: input => [input.s.n.$gte(5).$else(() => ({ result: 0, effects: [] }))], run: () => ({ result: 1, effects: [] }),
    }) } });
    const rows = examples(definition, { b: { given: { kind: "go", s: { t: "b", n: 5 } }, expect: { result: 1, effects: [] } } });
    const report = await check(spec("case invariant", { implementation, examples: rows }));
    const first = report.borders.find(border => border.rule === "guard $.s.n >= 5")!;
    expect(first.points.map(point => `${point.role} ${point.status}`)).toStrictEqual(["ON excluded", "OFF excluded", "IN gap", "OUT excluded"]);
  });
});

describe("a guard on a field the cases of a sum share", () => {
  it("owes no row at the points of a case the guard before it has already excluded", async () => {
    const shared = c.variants("t", { a: c.object({ n: c.int() }), b: c.object({ n: c.int() }) });
    const definition = c.behavior("shared field", {
      input: c.variants("kind", { go: c.object({ s: shared }) }), result: c.variants("verdict", { none: c.object({}) }), effects: c.variants("kind", {}),
    });
    const none = { result: { verdict: "none" as const }, effects: [] };
    const impl = c.implement(definition, { cases: { go: c.action("only a", {
      guards: input => [input.s.t.$eq("a").$and(input.s.n.$gte(5)).$else(() => none)], run: () => none,
    }) } });
    const rows = c.examples(definition, { one: { given: { kind: "go", s: { t: "a", n: 7 } }, expect: none } });
    const report = await c.check(c.spec("shared field", { implementation: impl, examples: rows }));
    const under = (tag: string) => report.borders.filter(border => border.rule.includes(">= 5") && border.path.includes(`@${tag}`)).flatMap(border => border.points.map(point => point.status));
    expect(under("b").length).toBeGreaterThan(0);
    expect(under("b").filter(status => status === "gap")).toStrictEqual([]);
    expect(under("a")).toContain("gap");
  });
});

describe("a guard comparing two fields the cases of a sum share", () => {
  it("draws the border under each case, with the scale each case declares", async () => {
    const shared = c.variants("t", {
      coarse: c.object({ a: c.decimal(1), b: c.decimal(1) }),
      fine: c.object({ a: c.decimal(2), b: c.decimal(2) }),
    });
    const definition = c.behavior("pair", {
      input: c.variants("kind", { go: c.object({ s: shared }) }), result: c.variants("verdict", { none: c.object({}) }), effects: c.variants("kind", {}),
    });
    const none = { result: { verdict: "none" as const }, effects: [] };
    const impl = c.implement(definition, { cases: { go: c.action("ordered", {
      guards: input => [input.s.a.$gte(input.s.b).$else(() => none)], run: () => none,
    }) } });
    const rows = c.examples(definition, { one: { given: { kind: "go", s: { t: "coarse", a: new Decimal("1.0"), b: new Decimal("1.0") } }, expect: none } });
    const report = await c.check(c.spec("pair", { implementation: impl, examples: rows }));
    const paths = report.borders.filter(border => border.rule.includes(">=")).map(border => border.path);
    expect(paths.some(path => path.includes("@coarse"))).toBe(true);
    expect(paths.some(path => path.includes("@fine"))).toBe(true);
  });
});

describe("a guard comparing an expression of fields the cases of a sum share", () => {
  it("draws the border under each case", async () => {
    const shared = c.variants("t", { coarse: c.object({ a: c.int(), b: c.int() }), fine: c.object({ a: c.int(), b: c.int() }) });
    const definition = c.behavior("expression", {
      input: c.variants("kind", { go: c.object({ s: shared }) }), result: c.variants("verdict", { none: c.object({}) }), effects: c.variants("kind", {}),
    });
    const none = { result: { verdict: "none" as const }, effects: [] };
    const impl = c.implement(definition, { cases: { go: c.action("ordered", {
      guards: input => [input.s.a.$plus(1).$gte(input.s.b).$else(() => none)], run: () => none,
    }) } });
    const rows = c.examples(definition, { one: { given: { kind: "go", s: { t: "coarse", a: 1, b: 1 } }, expect: none } });
    const report = await c.check(c.spec("expression", { implementation: impl, examples: rows }));
    const paths = report.borders.filter(border => border.rule.includes(">=")).map(border => border.path);
    expect(paths.some(path => path.includes("@coarse"))).toBe(true);
    expect(paths.some(path => path.includes("@fine"))).toBe(true);
  });
});
