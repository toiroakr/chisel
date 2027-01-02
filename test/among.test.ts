import { expect, expectTypeOf, it } from "vitest";
import * as c from "../src/index.js";
import { Decimal } from "../src/decimal-js.js";
import * as runtime from "../src/runtime.js";
import { checkMachine, valuesOf } from "../src/verification.js";
import { machine, specify } from "../src/plain.js";

const Line = c.object({ item: c.int(), unit: c.enum(["box", "piece"]), quantity: c.int(), note: c.string().optional() });
const LINES = [{ item: 1, unit: "box", quantity: 2 }, { item: 2, unit: "piece", quantity: 1, note: "gift" }] as const;

it("holds a schema to the values written and lists them, however wide its fields are", () => {
  const Listed = c.among(Line, LINES);
  expectTypeOf<c.Infer<typeof Listed>>().toEqualTypeOf<c.Infer<typeof Line>>();
  expect(Listed.parse(LINES[1]).success).toBe(true);
  expect(Listed.parse({ item: 1, unit: "box", quantity: 3 }).success).toBe(false);
  expect(valuesOf(Listed)).toStrictEqual([...LINES]);
  expect(valuesOf(c.array(Listed).max(2))).toHaveLength(7);
  // `-0` passes a comparison with 0, so it is listed where the two are told apart; in an object it does not.
  expect(valuesOf(c.among(c.int(), [0, 5]), { negativeZero: true })).toStrictEqual([0, 5, -0]);
  expect(valuesOf(c.among(c.object({ n: c.int() }), [{ n: 0 }]), { negativeZero: true })).toStrictEqual([{ n: 0 }]);
  expect(valuesOf(c.among(c.string(), ["only"]))).toStrictEqual(["only"]);
  expect(valuesOf(runtime.among(c.array(Line), [[], [LINES[0]]]))).toStrictEqual([[], [LINES[0]]]);
});

it("keeps to the other rules of the schema, and lists a rule that names the values alike", () => {
  expect(valuesOf(c.among(c.int(), [1, 2, 3]).refine(n => n.$gt(1)))).toStrictEqual([2, 3]);
  expect(valuesOf(c.int().refine(n => n.$eq(4).$or(n.$eq(9))))).toStrictEqual([4, 9]);
  // A part that names no one value, or a field alone, lists nothing.
  expect(() => valuesOf(c.int().refine(n => n.$eq(4).$or(n.$gt(9))))).toThrow("cannot enumerate");
  expect(() => valuesOf(c.object({ a: c.int(), b: c.int() }).refine(v => v.a.$eq(1)))).toThrow("cannot enumerate");
});

it("claims to list a schema whole only where no other value passes the rule", () => {
  // The decimal 1 and the same date of another calendar pass these, and neither is the value written.
  expect(() => valuesOf(c.decimal().refine(value => c.at(value).$eq(1)))).toThrow("cannot enumerate");
  expect(valuesOf(c.among(c.decimal(2), [new Decimal("1.5")]))).toStrictEqual([new Decimal("1.5")]);
  const date = Temporal.PlainDate.from("2026-01-01");
  expect(() => valuesOf(c.among(c.date(), [date]))).toThrow("cannot enumerate");
  expect(valuesOf(c.among(c.object({ on: c.date() }), [{ on: date }]))).toStrictEqual([{ on: date }]);
  expect(valuesOf(c.among(c.int(), [-0]))).toStrictEqual([0]);
  expect(valuesOf(c.among(c.int(), [-0]), { negativeZero: true })).toStrictEqual([0, -0]);
});

it("refuses no value, and a value the schema refuses", () => {
  expect(() => c.among(Line, [])).toThrow("among takes the values");
  expect(() => c.among(c.int().max(3), [1, 4])).toThrow("among: value 2 is none of the schema");
  expect(() => runtime.among(c.int().optional(), [1])).toThrow("among takes no optional schema");
  expect(valuesOf(c.array(c.among(c.int(), [1]).optional()).length(1))).toHaveLength(2);
});

it("lets a machine take a few commands of a wide schema, searched whole", () => {
  const specification = specify(machine("basket", {
    state: c.object({ lines: c.array(Line) }), command: c.variants("op", { add: c.object({ line: c.among(Line, LINES) }), clear: c.object({}) }), initial: [{ lines: [] }],
    update: ({ lines }, command) => command.op === "clear" ? { state: { lines: [] } } : lines.length < 2 ? { state: { lines: [...lines, command.line] } } : { refused: "full" },
  }), {});
  expect(checkMachine(specification)).toMatchObject({ status: "held", states: 7, transitions: 21 });
});
