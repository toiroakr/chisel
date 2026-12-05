import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { runCommand } from "@politty/zod";
import type { RunResult } from "@politty/zod";
import { describe, expect, it } from "vitest";
import { cli } from "../src/cli.js";
import * as c from "../src/runtime.js";
import { machineDocs } from "../src/machine-docs.js";
import { invariant, specifyMachine } from "../src/verification.js";
import { basketSpecification } from "./fixtures/docs-machine.js";
import { orderSpecification } from "../examples/order-machine.spec.js";

const root = (path: string): string => fileURLToPath(new URL(`../${path}`, import.meta.url));
const run = (argv: string[]): Promise<RunResult> => runCommand(cli, argv, { captureLogs: true });
const stdoutOf = (result: RunResult): string => result.logs.entries.filter(entry => entry.stream === "stdout").map(entry => entry.message).join("\n");
const namesIn = (page: string, pattern: RegExp): string[] => [...page.matchAll(pattern)].map(match => match[1]!);

describe("chisel docs", () => {
  it("writes the stored Markdown for the order machine", async () => {
    const result = await run(["docs", root("examples/order-machine.spec.ts")]);
    expect(result.exitCode).toBe(0);
    expect(`${stdoutOf(result)}\n`).toBe(readFileSync(root("test/fixtures/order-machine.docs.md"), "utf8"));
  });

  it("names every command, invariant and transition the machine declares, and no other", async () => {
    const page = stdoutOf(await run(["docs", root("examples/order-machine.spec.ts")]));
    expect(namesIn(page, /^### (.+)$/gm)).toStrictEqual(Object.keys((orderSpecification.machine.command as unknown as { variants: object }).variants));
    expect(namesIn(page, /^- `([^`]+)`: /gm)).toStrictEqual([...orderSpecification.invariants, ...orderSpecification.transitions].map(item => item.name));
  });

  it("reads descriptions, enum labels, notes, goals, liveness and fairness from the declarations", async () => {
    const page = stdoutOf(await run(["docs", root("test/fixtures/docs-machine.ts")]));
    expect(page).toContain("# basket rules");
    expect(page).toContain("a basket");
    expect(page).toContain("`\"open\"` (accepting items)");
    expect(page).toContain("free text for the clerk");
    expect(page).toContain("`note` | string (may be left out)");
    expect(page).toContain("  - Authority: policy 7");
    expect(page).toContain("  - Limits: says nothing of quantities");
    expect(page).toContain("- `can be closed`: some run reaches `$.status == \"closed\"`");
    expect(page).toContain("- `never more than three`: always");
    expect(page).toContain("- Weakly fair: `close`");
    expect(namesIn(page, /^### (.+)$/gm)).toStrictEqual(["add", "close"]);
    expect(basketSpecification.name).toBe("basket rules");
  });

  it("lists a bounded number of initial states, with the total and how many it left out, for 340,000 starts", async () => {
    const result = await run(["docs", root("test/fixtures/docs-many-starts.ts")]);
    expect(result.exitCode).toBe(0);
    const page = stdoutOf(result);
    expect(page.length).toBeLessThan(10_000);
    expect(namesIn(page, /^- `\{"n":(\d+)\}`$/gm).map(Number)).toStrictEqual(Array.from({ length: 50 }, (_, n) => n));
    expect(page).toContain("- … 339950 more not listed (340000 initial states in all, the first 50 shown)");
  });

  it("selects one machine by name and fails for an unknown one or a file with none", async () => {
    const one = await run(["docs", root("examples/open-machine.spec.ts"), "--name", "open counter"]);
    expect(stdoutOf(one)).toContain("# open counter");
    expect((await run(["docs", root("examples/open-machine.spec.ts"), "--name", "nope"])).exitCode).toBe(1);
    expect((await run(["docs", root("examples/order-cancellation.spec.ts")])).exitCode).toBe(1);
  });
});

describe("machineDocs on declarations the first fixture does not hold", () => {
  const Mark = c.object({ label: c.string().describe("inner").optional().describe("outer"), "a|b": c.int() }).refine("count is small", v => v["a|b"].$lte(5));
  const Go = c.variants("type", { go: c.object({ code: c.string() }) });
  const marked = c.machine("marked", {
    state: Mark, command: Go, initial: [{ "a|b": 1 }],
    update: state => ({ state: { label: state.label, "a|b": state["a|b"] } }),
  });
  const page = machineDocs(specifyMachine(marked, {
    requires: { go: (_state, command) => command.code.$startsWith("x") },
    invariants: [invariant<c.Infer<typeof Mark>>("positive", state => state["a|b"].$gt(0))],
  }) as never);

  it("keeps the description of the optional wrapper, not the inner one", () => {
    expect(page).toContain("| outer |");
    expect(page).not.toContain("inner");
  });

  it("prints the invariants written on the root object, and escapes a field name holding a pipe", () => {
    expect(page).toContain("`(the value)` | object |");
    expect(page).toContain("`a\\|b`");
  });

  it("prints a relation as the precondition", () => {
    expect(page).toContain("`startsWith($.command.code, \"x\")`");
  });
});
