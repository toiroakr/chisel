import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import type { Callback, ModelBody } from "../src/index.js";
import * as v from "../src/verification.js";
import { cli } from "../src/cli.js";
import { runCommand } from "@politty/zod";
import { fileURLToPath } from "node:url";

const Input = c.variants("kind", { only: c.object({ big: c.boolean() }) });
const answer = c.behavior("answer", { input: Input, result: c.enum(["a", "b"] as const), effects: c.variants("kind", {}) });
const fixture = (path: string) => fileURLToPath(new URL(`../${path}`, import.meta.url));

describe("what a case is decided by is named for what it is", () => {
  it("calls a model's body a model, and a hand-written function a callback", async () => {
    const written = c.implement(answer, { cases: { only: c.model("only", input => ({ result: c.choose(input.big.$eq(true), "a" as const, "b" as const), effects: [] })) } });
    const body: ModelBody<unknown, unknown, unknown> = written.cases.only as never;
    expect(body.kind).toBe("model");

    const handwritten: Callback<unknown, unknown, unknown> = { kind: "callback", id: "by hand", run: () => ({ result: "a", effects: [] }) };
    const opaque = c.implement(answer, { cases: { only: handwritten as never } });
    expect(c.performSync(opaque, { kind: "only", big: true })).toStrictEqual({ result: "a", effects: [] });
    expect((await c.check(c.spec("opaque", { implementation: opaque, examples: c.examples(answer, {}) }))).measures.arms.status).toBe("unavailable");
  });

  it("calls the table of the ways of an implementation a way table", () => {
    const written = c.implement(answer, { cases: { only: c.model("only", () => ({ result: "a" as const, effects: [] })) } });
    const table: v.WayTable = v.wayTable(c.spec("answer", { implementation: written, examples: c.examples(answer, {}) }));
    const row: v.WayRow | undefined = table.rows[0];
    expect(row?.inputCase).toBe("only");
  });

  it("draws the choices of a model with diagram --kind flow, and no longer with --kind decision", async () => {
    const file = fixture("examples/verified.spec.ts");
    const drawn = await runCommand(cli, ["diagram", file, "--kind", "flow"], { captureLogs: true });
    expect(drawn.exitCode).toBe(0);
    expect(drawn.logs.entries.map(entry => entry.message).join("\n")).toContain("flowchart TD");
    const refused = await runCommand(cli, ["diagram", file, "--kind", "decision"], { captureLogs: true });
    expect(refused.exitCode).toBe(2);
    expect(v.diagramFlow).toBeTypeOf("function");
  });

  describe("an implementation built with the kinds of an older version", () => {
    const aged = (kind: string) => {
      const current = c.implement(answer, { cases: { only: c.model("only", input => ({ result: c.choose(input.big.$eq(true), "a" as const, "b" as const), effects: [] })) } });
      return { ...current, cases: { only: { ...(current.cases.only as object), kind } } } as never as typeof current;
    };

    it.each(["rules", "decision"])("is refused by perform, naming the case and the kind %s", async kind => {
      await expect(c.perform(aged(kind), { kind: "only", big: true })).rejects.toThrow(
        new RegExp(`case only is "${kind}", built by an older version`),
      );
      expect(() => c.performSync(aged(kind), { kind: "only", big: true })).toThrow(c.SpecificationError);
    });

    it.each(["rules", "decision"])("is refused by check and generate, never reported as covered (kind %s)", async kind => {
      const implementation = aged(kind);
      await expect(c.check(c.spec("aged", { implementation, examples: c.examples(answer, {}) }))).rejects.toThrow(/older version/);
      expect(() => c.generate(answer, implementation)).toThrow(/older version/);
    });

    it.each(["rules", "decision"])("is refused by wayTable, diagramFlow and verify instead of drawn as a callback (kind %s)", kind => {
      const implementation = aged(kind);
      expect(() => v.wayTable(c.spec("aged", { implementation, examples: c.examples(answer, {}) }))).toThrow(/older version/);
      expect(() => v.diagramFlow(implementation)).toThrow(/older version/);
      expect(() => c.verify(implementation)).toThrow(/older version/);
    });
  });
});
