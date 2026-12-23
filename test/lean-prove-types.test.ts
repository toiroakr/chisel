import { spawnSync } from "node:child_process";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { equivalenceSource, proveEquivalent, proveProperty } from "../src/lean-prove.js";
import { selfTerm } from "../src/rule.js";

const lean = process.env.CHISEL_LEAN ?? "lean";
const hasLean = spawnSync(lean, ["--version"]).status === 0;
const withLean = (name: string, body: () => Promise<void>) => (hasLean ? it : it.skip)(name, body, 180000);

const model = (id: string, build: (input: any) => any) => (c.model(id, build as never) as unknown as { expression: unknown }).expression;
const proved = async (left: unknown, right: unknown, schema: unknown) => proveEquivalent(left, right, schema as never, { lean });

describe("proveEquivalent over fields of every kind", () => {
  const flags = c.object({ paid: c.boolean(), express: c.boolean(), n: c.int().min(0).max(100) }) as never;

  withLean("proves two spellings of a choice on booleans", async () => {
    const one = model("one", i => c.choose(i.paid.$eq(true), c.choose(i.express.$eq(true), 2, 1), 0));
    const other = model("other", i => c.choose(i.paid.$ne(true), 0, c.choose(i.express.$ne(true), 1, 2)));
    expect(await proved(one, other, flags)).toMatchObject({ status: "proved", engine: "lean" });
  });

  const levels = c.object({ level: c.enum(["low", "mid", "high"]), n: c.int().min(0).max(10) }) as never;

  withLean("proves a choice on an enum and refuses it when a value is missed", async () => {
    const one = model("one", i => c.choose(i.level.$eq("high"), 3, c.choose(i.level.$eq("mid"), 2, 1)));
    const other = model("other", i => c.choose(i.level.$eq("low"), 1, c.choose(i.level.$eq("mid"), 2, 3)));
    expect(await proved(one, other, levels)).toMatchObject({ status: "proved", engine: "lean" });
    const wrong = model("wrong", i => c.choose(i.level.$eq("low"), 1, c.choose(i.level.$eq("mid"), 2, 4)));
    expect(await proved(one, wrong, levels)).toMatchObject({ status: "refuted", engine: "chisel" });
  });

  const texts = c.object({ name: c.string().min(1), tag: c.string() }) as never;

  withLean("proves what the length of a text and its prefix say, and a concatenation of two texts", async () => {
    const one = model("one", i => c.choose(i.name.$length().$gte(1), "ok", "empty"));
    const other = model("other", i => c.choose(i.name.$length().$lt(1), "empty", "ok"));
    expect(await proved(one, other, texts)).toMatchObject({ status: "proved", engine: "lean" });
    const joined = model("joined", i => c.concat(i.name, i.tag));
    const joinedAgain = model("joined again", i => c.concat(i.name, i.tag));
    expect(await proved(joined, joinedAgain, texts)).toMatchObject({ status: "proved", engine: "lean" });
    const swapped = model("swapped", i => c.concat(i.tag, i.name));
    expect(await proved(joined, swapped, texts)).toMatchObject({ status: "refuted", engine: "chisel" });
  });

  withLean("proves a relation on text", async () => {
    const one = model("one", i => c.choose(i.name.$startsWith("a"), 1, 0));
    const same = model("same", i => c.choose(i.name.$startsWith("a").$not().$not(), 1, 0));
    expect(await proved(one, same, texts)).toMatchObject({ status: "proved", engine: "lean" });
    const contains = model("contains", i => c.choose(i.name.$contains("é"), 1, 0));
    const containsAgain = model("contains again", i => c.choose(i.name.$contains("é").$not().$not(), 1, 0));
    expect(await proved(contains, containsAgain, texts)).toMatchObject({ status: "proved", engine: "lean" });
    const other = model("other", i => c.choose(i.name.$contains("e"), 1, 0));
    expect((await proved(contains, other, c.object({ name: c.string().min(1), tag: c.string() }))).status).not.toBe("proved");
  });

  withLean("takes the text of a relation as written, so a composed and a decomposed letter are not the same", async () => {
    const composed = model("composed", i => c.choose(i.name.$startsWith("\u00e9"), 1, 0));
    const decomposed = model("decomposed", i => c.choose(i.name.$startsWith("e\u0301"), 1, 0));
    expect((await proved(composed, decomposed, texts)).status).not.toBe("proved");
  });

  const nested = c.object({ order: c.object({ total: c.int().min(0), lines: c.array(c.int().min(1)) }), note: c.string() }) as never;

  withLean("proves a place deeper than one step and a quantifier over the elements", async () => {
    const one = model("one", i => c.choose(i.order.lines.$all((line: any) => line.$gte(1)), i.order.total, 0));
    const other = model("other", i => c.choose(i.order.lines.$any((line: any) => line.$lt(1)).$not(), i.order.total, 0));
    expect(await proved(one, other, nested)).toMatchObject({ status: "proved", engine: "lean" });
  });

  const shapes = c.variants("kind", {
    circle: c.object({ radius: c.int().min(0) }),
    square: c.object({ side: c.int().min(0) }),
  });
  const shaped = c.object({ shape: shapes }) as never;

  withLean("proves a choice on the case of a sum", async () => {
    const one = model("one", i => c.choose(i.shape.kind.$eq("circle"), 1, 2));
    const other = model("other", i => c.choose(i.shape.kind.$ne("circle"), 2, 1));
    expect(await proved(one, other, shaped)).toMatchObject({ status: "proved", engine: "lean" });
  });

  withLean("proves a construction of an object", async () => {
    const point = c.object({ x: c.int(), y: c.int() });
    const one = model("one", i => c.construct(point as never, { x: i.n, y: c.arithmetic("add", i.n, 1) } as never));
    const other = model("other", i => c.construct(point as never, { x: i.n, y: c.arithmetic("add", 1, i.n) } as never));
    expect(await proved(one, other, flags)).toMatchObject({ status: "proved", engine: "lean" });
  });

  it("refuses to equate an optional raw string copy with NFC construction", () => {
    const raw = c.object({ x: c.rawString().optional() }) as never;
    const constructed = model("constructed", i => c.construct(c.string().optional() as never, i.x));
    const unchanged = model("unchanged", i => i.x);
    expect(() => equivalenceSource(constructed, unchanged, raw)).toThrow(/optional copy/);
  });

  const sums = c.object({
    shape: c.variants("kind", {
      bag: c.object({ items: c.array(c.int().min(0)) }),
    }),
  }) as never;

  withLean("uses what a schema promises of the elements of an array inside a case of a sum", async () => {
    const total = model("total", i => c.fold(c.int(), c.int(), i.shape.items, 0, (acc: any, x: any) => c.arithmetic("add", acc, x)));
    const result = await proveProperty({ kind: "fold", fold: total, invariant: selfTerm<number>().$gte(0) }, sums, { lean });
    expect(result).toMatchObject({ status: "proved", engine: "lean" });
  });

  it("names a field Lean cannot read instead of writing it", () => {
    const odd = c.object({ "a»b": c.int() }) as never;
    const m = model("m", i => i["a»b"]);
    expect(() => equivalenceSource(m, m, odd)).toThrow(/not one Lean can read/);
  });

  it("states an integer field with the range of a safe integer as a hypothesis", () => {
    const { source, assumptions } = equivalenceSource(model("m", i => i.n), model("m", i => i.n), flags);
    expect(source).toContain("9007199254740991");
    expect(assumptions).toContain("n: safe integer");
  });
});
