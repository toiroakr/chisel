import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { constantsOf } from "../src/domain.js";
import { mulberry32, sampler } from "../src/world.js";

const drawsOf = <T>(schema: c.Schema<T>, count = 2000): T[] => {
  const draw = sampler(schema as never, constantsOf([]), mulberry32(7));
  return Array.from({ length: count }, () => draw() as T);
};
const share = <T>(values: readonly T[], holds: (value: T) => boolean) => values.filter(holds).length / values.length;

describe("a draw of a refined object", () => {
  const Shape = c.object({ f: c.enum(["absent", "optional", "required"]), x: c.boolean(), y: c.boolean() });
  const none = { f: "absent", x: false, y: false } as const;

  it("takes each value of the choice as often as the schema without the refinement does, however few values go with it", () => {
    const whole = drawsOf(c.object({ there: c.boolean(), shape: Shape }).refine(t => c.or(t.there, t.shape.$eq(none))));
    const apart = drawsOf(c.object({ there: c.boolean(), shape: Shape }).refine(t => c.or(t.there, c.and(t.shape.f.$eq("absent"), t.shape.x.$eq(false), t.shape.y.$eq(false)))));
    for (const values of [whole, apart]) {
      expect(share(values, value => value.there)).toBeGreaterThan(0.45);
      expect(share(values, value => value.there)).toBeLessThan(0.55);
      expect(values.every(value => value.there || value.shape.f === "absent" && !value.shape.x && !value.shape.y)).toBe(true);
      // A shape that is there is drawn as it was, not drawn towards the empty one.
      expect(share(values.filter(value => value.there), value => value.shape.f === "absent")).toBeLessThan(0.4);
    }
  });

  it("takes each case of a refined sum as often as another", () => {
    const values = drawsOf(c.variants("is", { none: c.object({ n: c.int().min(0).max(1000) }), some: c.object({ n: c.int().min(0).max(1000) }) }).refine(v => c.or(v.is.$eq("some"), v.n.$eq(0))));
    expect(share(values, value => value.is === "none")).toBeGreaterThan(0.4);
    expect(share(values, value => value.is === "none")).toBeLessThan(0.6);
  });

  it("gives up a choice no value goes with, and one an invariant refuses by itself", () => {
    const none = drawsOf(c.object({ kind: c.enum(["a", "b", "c"]), n: c.int().min(0).max(5) }).refine(v => v.kind.$ne("b")).refine(v => c.or(v.kind.$ne("c"), v.n.$gt(5))), 300);
    expect(new Set(none.map(value => value.kind))).toStrictEqual(new Set(["a"]));
  });

  it("draws an object of choices alone as before, each combination kept as often as another", () => {
    const flags = drawsOf(c.object({ a: c.boolean(), b: c.boolean() }).refine(v => c.implies(v.a, v.b)));
    expect(share(flags, value => value.a)).toBeGreaterThan(0.28);
    expect(share(flags, value => value.a)).toBeLessThan(0.39);
  });

  it("draws a long list whose elements each have a choice no value goes with, and one whose cases declare their discriminant", () => {
    const Slot = c.object({ flag: c.boolean(), n: c.int().min(0).max(5) }).refine(v => c.or(v.flag.$eq(false), v.n.$gt(5)));
    for (const length of [200, 2000]) expect(drawsOf(c.array(Slot).length(length), 1)[0]).toHaveLength(length);
    const own = drawsOf(c.variants("is", { a: c.object({ is: c.enum(["a", "bogus"]), n: c.int().min(0).max(5) }) }).refine(v => v.n.$gt(0)), 100);
    expect(own.every(value => value !== undefined && value.n > 0)).toBe(true);
  });
});
