import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";

const shipping = (mode: "iff" | "implies" | "opposite" | "impossible") => c.behavior("shipping", {
  input: c.object({ total: c.int().min(49).max(51) }),
  result: c.boolean(),
  ensures: clause => [
    clause.always("free", (input, free) => {
      const qualifies = input.total.$gte(50);
      const result = free.$eq(mode !== "opposite");
      if (mode === "impossible") return c.and(qualifies, result, c.not(result));
      return mode === "implies" ? c.implies(qualifies, result) : c.iff(qualifies, result);
    }),
  ],
});
const strong = shipping("iff"), weak = shipping("implies");
const cases = {
  below: { given: { total: 49 }, expect: false },
  at: { given: { total: 50 }, expect: true },
  above: { given: { total: 51 }, expect: true },
};

describe("contracts without an implementation", () => {
  it("distinguishes allowing the right result from requiring it", () => {
    expect(c.checkContract(c.examples(strong, cases)).entailed).toBe(true);
    const report = c.checkContract(c.examples(weak, cases));
    expect(report.entailed).toBe(false);
    expect(report.rows[0]).toMatchObject({ status: "underconstrained", alternative: true });
    expect(c.checkContract(c.examples(shipping("opposite"), cases)).rows[0]?.status).toBe("refuted");
    expect(c.checkContract(c.examples(shipping("impossible"), cases)).rows[0]?.status).toBe("contradiction");
  });

  it("only requires uniqueness on request and never accepts contradictions", () => {
    expect(c.analyzeContract(weak).status).toBe("held");
    expect(c.analyzeContract(weak, { deterministic: true }).findings).toStrictEqual([
      { kind: "ambiguous", input: { total: 49 }, answers: [false, true] },
    ]);
    expect(c.analyzeContract(shipping("impossible")).findings).toHaveLength(3);
    expect(c.analyzeContract(strong, { candidates: 3 }).status).toBe("undetermined");
    expect(c.checkContract(c.examples(strong, cases), { candidates: 1 }).entailed).toBe(false);
  });

  it("handles empty, unanswered, invalid and case-only rows", () => {
    expect(c.checkContract(c.examples(strong, {})).entailed).toBe(false);
    const rows = c.examples(strong, {
      open: { given: { total: 49 }, expect: c.todo() },
      bad: { given: { total: 48 }, expect: true },
      wrong: { given: { total: 49 }, expect: 3 as never },
    });
    expect(c.checkContract(rows).rows.map(r => r.status)).toStrictEqual(["unanswered", "invalid", "invalid"]);
    const b = c.behavior("one case", { input: c.object({}), result: c.variants("type", { ok: c.object({ checked: c.boolean() }) }) });
    expect(c.checkContract(c.examples(b, { any: { given: {}, expect: c.caseOf("ok") } })).entailed).toBe(true);
    expect(c.checkContract(c.examples(b, { one: { given: {}, expect: { type: "ok", checked: false } } })).entailed).toBe(false);
  });

  it("compares both directions and refuses incomplete or different domains", () => {
    expect(c.diffContracts(strong, weak)).toStrictEqual({ status: "weakened", added: { input: { total: 49 }, result: true } });
    expect(c.diffContracts(weak, strong).status).toBe("strengthened");
    expect(c.diffContracts(strong, shipping("opposite")).status).toBe("changed");
    expect(c.diffContracts(strong, shipping("iff")).status).toBe("equivalent");
    expect(c.diffContracts(strong, weak, { candidates: 4 }).status).toBe("undetermined");
    const other = c.behavior("other", { input: c.object({}), result: c.boolean() });
    expect(c.diffContracts(strong, other).status).toBe("undetermined");
    const open = c.behavior("open", { input: c.object({}), result: c.string() });
    expect(c.diffContracts(open, open).status).toBe("undetermined");
    expect(() => c.analyzeContract(c.behavior("calls", { input: c.object({}), result: c.boolean(), effects: c.variants("type", {}) }))).toThrow(/effectless/);
  });

  it("weakens an iff one direction at a time and exposes missing examples", () => {
    const missing = c.mutateContract(c.examples(strong, { at: cases.at, above: cases.above }));
    expect(missing.mutants).toContainEqual(expect.objectContaining({ description: "drop free[1]", status: "gap" }));
    const all = c.mutateContract(c.examples(strong, cases));
    expect(all.mutants).toContainEqual(expect.objectContaining({ description: "drop free[1]", status: "killed" }));
    expect(all.complete).toBe(true);
    expect(c.mutateContract(c.examples(strong, cases), { maxMutants: 1 }).complete).toBe(false);
    expect(() => c.mutateContract(c.examples(weak, cases))).toThrow(/entail/);
  });
});

describe("contract CLI", () => {
  async function run(...args: string[]) {
    const { runCommand } = await import("@politty/zod");
    const { cli } = await import("../src/cli.js");
    return runCommand(cli, args, { captureLogs: true });
  }

  const before = "examples/shipping.spec.ts", after = "test/fixtures/weaker-shipping.spec.ts";

  it("rejects a weakened contract and accepts the reverse change", async () => {
    expect((await run("diff", before, after)).error?.message).toMatch(/weakened/);
    expect((await run("diff", after, before)).exitCode).toBe(0);
  }, 15_000);

  it("accepts a complete mutation run and rejects an incomplete contract", async () => {
    expect((await run("contract", before, "--mutate", "--deterministic")).exitCode).toBe(0);
    expect((await run("contract", after, "--deterministic")).exitCode).toBe(1);
    expect((await run("contract", after, "--mutate")).exitCode).toBe(1);
  }, 15_000);
});

it("distinguishes a forbidden case from two permitted cases", () => {
  const b = c.behavior("cases", {
    input: c.object({ flag: c.boolean() }),
    result: c.variants("outcome", { no: c.object({}), yes: c.object({}) }),
    ensures: clause => [clause.always("yes iff flag", (i, r) => c.iff(i.flag.$eq(true), r.outcome.$eq("yes")))],
  });
  const rows = c.examples(b, { wrong: { given: { flag: false }, expect: c.caseOf("yes") } });
  expect(c.checkContract(rows).rows[0]?.status).toBe("refuted");
  expect(c.checkContract(rows, { candidates: 1 }).rows[0]?.status).toBe("undetermined");
});

it("respects the root runtime's signed-zero equality including after clause removal", async () => {
  const root = await import("../src/lean/index.js");
  const zero = root.behavior("zero", {
    input: root.object({ n: root.pipe(root.int(), root.min(0), root.max(0)) }),
    result: root.boolean(),
    ensures: clause => [clause.always("positive zero", (i, r) => root.iff(root.eq(i.n, 0), root.eq(r, true)))],
  });
  const given = { n: -0 };
  expect(c.checkContract(c.examples(zero, { negative: { given, expect: true } })).entailed).toBe(false);
  const good = c.examples(zero, { negative: { given, expect: false } });
  expect(c.checkContract(good).entailed).toBe(true);
  expect(c.mutateContract(good).mutants[0]?.status).toBe("killed");
});
