import { spawnSync } from "node:child_process";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { equivalenceSource, proveEquivalent } from "../src/lean-prove.js";

const lean = process.env.CHISEL_LEAN ?? "lean";
const hasLean = spawnSync(lean, ["--version"]).status === 0;
const withLean = hasLean ? it : it.skip;

const schema = c.object({ a: c.int().min(0).max(1000), b: c.int().min(0), xs: c.array(c.int().min(0)) }) as never;
const model = (id: string, build: (input: any) => any) => (c.model(id, build as never) as unknown as { expression: unknown }).expression;
const sum = (order: "acc-first" | "element-first") => model(order, input =>
  c.fold(c.int(), c.int(), input.xs, 0, (acc: any, x: any) => order === "acc-first" ? c.arithmetic("add", acc, x) : c.arithmetic("add", x, acc)));
const maxOf = model("max", input => c.choose(input.a.$gte(input.b), input.a, input.b));
const maxSwapped = model("max swapped", input => c.choose(input.b.$lte(input.a), input.a, input.b));
const notMax = model("not max", input => c.choose(input.a.$gt(input.b), input.a, input.a));

describe("proveEquivalent: two models answering alike, proved in Lean", () => {
  it("writes the statement with the invariants of the schema as hypotheses", () => {
    const { source, assumptions } = equivalenceSource(maxOf, maxSwapped, schema);
    expect(source).toContain("theorem equivalent (v_a : Int) (v_b : Int) (h0 : (v_a ≥ 0)) (h1 : (v_a ≤ 1000)) (h2 : (v_b ≥ 0)) :");
    expect(source).toContain("(if (v_a ≥ v_b) then v_a else v_b) =\n    (if (v_b ≤ v_a) then v_a else v_b)");
    expect(source).toContain("#print axioms equivalent");
    expect(assumptions).toHaveLength(3);
  });

  it("refutes models that differ with an input chisel ran them on, never by Lean", async () => {
    const result = await proveEquivalent(maxOf, notMax, schema, { lean: "/nonexistent/lean" });
    expect(result).toMatchObject({ status: "refuted", engine: "chisel", input: { a: 0, b: 1, xs: [] }, left: 1, right: 0 });
  });

  it("refutes a difference only signed zero shows, by running chisel on -0 and negative inputs", async () => {
    const timesZero = model("times zero", input => c.arithmetic("multiply", input.a, 0));
    const zero = model("zero", () => 0 as never);
    const result = await proveEquivalent(timesZero, zero, c.object({ a: c.int().min(0) }) as never, { lean: "/nonexistent/lean" });
    expect(result.status).toBe("refuted");
    expect(result.status === "refuted" && Object.is((result.input as { a: number }).a, -0)).toBe(true);
  });

  it("is undetermined, not proved, where there is no lean to ask", async () => {
    const result = await proveEquivalent(maxOf, maxSwapped, schema, { lean: "/nonexistent/lean" });
    expect(result).toMatchObject({ status: "undetermined", reason: expect.stringContaining("no lean executable") });
  });

  it("is undetermined, naming the construct, where the translation has none", async () => {
    const halved = model("halved", input => c.quotient(input.a, 2));
    const result = await proveEquivalent(halved, halved, schema, { lean: "/nonexistent/lean" });
    expect(result).toMatchObject({ status: "undetermined", reason: "Lean has no translation of the operation quotient" });
  });

  it("states an answer written as an object part by part", () => {
    const answered = (build: (input: any) => any) => model("answered", input => ({ result: build(input), effects: [input.b] }));
    const { source } = equivalenceSource(answered(input => c.choose(input.a.$gte(input.b), input.a, input.b)), answered(input => c.choose(input.b.$lte(input.a), input.a, input.b)), schema);
    expect(source).toContain("(v_a ≥ v_b)");
    expect(source).toContain("∧");
    expect(source).toContain("refine ⟨?_, ?_⟩");
  });

  it("matches the keys of an answer by name, not by the order they were written in", () => {
    const { source } = equivalenceSource(model("one", input => ({ result: input.a, effects: [] }) as never), model("two", input => ({ effects: [], result: input.a }) as never), schema);
    expect(source).toContain("v_a =\n    v_a");
  });

  withLean("proves a fold inside an answer that has other parts", async () => {
    const folded = (order: "acc-first" | "element-first") => model(order, input => ({
      result: c.fold(c.int(), c.int(), input.xs, 0, (acc: any, x: any) => order === "acc-first" ? c.arithmetic("add", acc, x) : c.arithmetic("add", x, acc)),
      effects: [input.a],
    }));
    expect(await proveEquivalent(folded("acc-first"), folded("element-first"), schema, { lean })).toMatchObject({ status: "proved", engine: "lean" });
  });

  it("refuses answers of different shapes instead of calling them equal", () => {
    expect(() => equivalenceSource(model("one", () => ({ result: 1 }) as never), model("two", () => ({ result: 1, effects: [] }) as never), schema)).toThrow("answers of different shapes");
  });

  withLean("proves the two spellings of a maximum and of a sum over every input", async () => {
    expect(await proveEquivalent(maxOf, maxSwapped, schema, { lean })).toMatchObject({ status: "proved", engine: "lean", signedZero: "not told apart", axioms: expect.not.arrayContaining(["sorryAx"]) });
    const summed = await proveEquivalent(sum("acc-first"), sum("element-first"), schema, { lean });
    expect(summed).toMatchObject({ status: "proved", engine: "lean" });
    expect(summed.status === "proved" && summed.source).toContain("foldl_congr_on");
  });

  withLean("does not call a difference past the inputs chisel tried proved", async () => {
    const large = model("large", input => c.choose(input.b.$gte(5000), 0, input.b));
    const plain = model("plain", input => input.b);
    const result = await proveEquivalent(large, plain, schema, { lean, candidates: 1 });
    expect(result.status).toBe("undetermined");
    expect(result.status === "undetermined" && result.reason).toContain("lean did not prove it");
  });
});
