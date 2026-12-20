import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import type { Callback, ModelBody } from "../src/index.js";
import * as v from "../src/verification.js";
import { cli } from "../src/cli.js";
import { runCommand } from "@politty/zod";
import { fileURLToPath, pathToFileURL } from "node:url";
import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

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
    });

    const given = { kind: "only", big: true } as const;
    const specified = (implementation: ReturnType<typeof aged>) => c.spec("aged", { implementation, examples: c.examples(answer, {}) });
    const exploring = (implementation: ReturnType<typeof aged>) =>
      c.explore(
        c.world("aged world", {
          state: c.object({ n: c.int().min(0).max(1) }),
          initial: [{ n: 0 }],
          operations: [{ implementation, input: () => given, next: state => state }],
          invariants: [c.invariant<{ n: number }>("always", state => state.n.$gte(0))],
        }),
        { runs: 1, steps: 1 },
      );
    const entries: readonly (readonly [string, (implementation: ReturnType<typeof aged>) => unknown])[] = [
      ["perform", implementation => c.perform(implementation, given)],
      ["performSync", implementation => c.performSync(implementation, given)],
      ["performExecution", implementation => c.performExecution(implementation, given)],
      ["performExecutionSync", implementation => c.performExecutionSync(implementation, given)],
      ["check", implementation => c.check(specified(implementation))],
      ["generate", implementation => c.generate(answer, implementation)],
      ["modelChanges", implementation => c.modelChanges(specified(implementation))],
      ["verify", implementation => c.verify(implementation)],
      ["compareWith", implementation => c.compareWith(implementation, { reference: () => "a" as const })],
      ["compareWithAsync", implementation => c.compareWithAsync(implementation, { reference: async () => "a" as const })],
      ["explore", exploring],
      ["wayTable", implementation => v.wayTable(specified(implementation))],
      ["diagramFlow", implementation => v.diagramFlow(implementation)],
    ];

    const refused = async (call: () => unknown) => {
      try {
        await call();
      } catch (error) {
        return error;
      }
      return undefined;
    };

    it.each(entries.flatMap(([name, call]) => ["rules", "decision"].map(kind => [name, kind, call] as const)))(
      "%s refuses a case of kind %s with a SpecificationError that says it was built by an older version",
      async (_name, kind, call) => {
        const error = await refused(() => call(aged(kind)));
        expect(error).toBeInstanceOf(c.SpecificationError);
        expect((error as Error).message).toMatch(new RegExp(`case only is "${kind}", built by an older version`));
      },
    );

    describe("through the command line", () => {
      const source = pathToFileURL(fixture("src/index.ts")).href;
      const file = (kind: string) => {
        const path = join(mkdtempSync(join(tmpdir(), "older-kind-")), "aged.spec.ts");
        writeFileSync(
          path,
          `import * as c from ${JSON.stringify(source)};
const Input = c.variants("kind", { only: c.object({ big: c.boolean() }) });
export const answer = c.behavior("answer", { input: Input, result: c.enum(["a", "b"] as const), effects: c.variants("kind", {}) });
const current = c.implement(answer, { cases: { only: c.model("only", input => ({ result: c.choose(input.big.$eq(true), "a" as const, "b" as const), effects: [] })) } });
export const implementation = { ...current, cases: { only: { ...current.cases.only, kind: ${JSON.stringify(kind)} } } };
export const aged = c.spec("aged", { implementation, examples: c.examples(answer, {}) });
`,
        );
        return path;
      };
      const commands: readonly (readonly [string, (path: string) => string[]])[] = [
        ["check", path => ["check", path]],
        ["generate", path => ["generate", path]],
        ["run", path => ["run", path, "--input", JSON.stringify({ kind: "only", big: true })]],
        ["verify", path => ["verify", path]],
        ["diagram --kind flow", path => ["diagram", path, "--kind", "flow"]],
        ["diagram --kind table", path => ["diagram", path, "--kind", "table"]],
        ["equivalent", path => ["equivalent", path, "--left", "implementation", "--right", "implementation"]],
      ];

      it.each(commands.flatMap(([name, argv]) => ["rules", "decision"].map(kind => [name, kind, argv] as const)))(
        "chisel %s exits 1 and says the case was built by an older version (kind %s)",
        async (_name, kind, argv) => {
          const result = await runCommand(cli, argv(file(kind)), { captureLogs: true });
          expect(result.exitCode).toBe(1);
          expect(String(result.error)).toMatch(new RegExp(`case only is "${kind}", built by an older version`));
        },
      );
    });
  });
});
