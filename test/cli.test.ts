import { readFileSync } from "node:fs";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { fileURLToPath } from "node:url";
import { dirname, join, resolve } from "node:path";
import { spawnSync } from "node:child_process";
import { runCommand } from "@politty/zod";
import type { RunResult } from "@politty/zod";
import { describe, expect, it } from "vitest";
import { cli } from "../src/cli.js";
import { dotAvailable } from "./support/dot-layout.js";
import { validate } from "./support/json-schema.js";

const repoRoot = fileURLToPath(new URL("..", import.meta.url));

function fixture(path: string): string {
  return resolve(repoRoot, path);
}

function run(argv: string[]): Promise<RunResult> {
  return runCommand(cli, argv, { captureLogs: true });
}

function stdoutOf(result: RunResult): string {
  return result.logs.entries
    .filter(entry => entry.stream === "stdout")
    .map(entry => entry.message)
    .join("\n");
}

describe("chisel check", () => {
  it("prints a report and exits 0 when the specification is inadequate but not strict", async () => {
    const result = await run(["check", fixture("examples/order-cancellation.spec.ts")]);

    expect(result.exitCode).toBe(0);
    expect(stdoutOf(result)).toMatch(/order cancellation \(cancel-order\)/);
    expect(stdoutOf(result)).toMatch(/adequacy: not satisfied/);
  });

  it("exits 1 in --strict mode when the specification is inadequate", async () => {
    const result = await run([
      "check",
      fixture("examples/order-cancellation.spec.ts"),
      "--strict",
    ]);

    expect(result.exitCode).toBe(1);
    expect(stdoutOf(result)).toMatch(/adequacy: not satisfied/);
    expect(result.error?.message).toMatch(/Some specification is not adequate/);
  });

  it("fails with a missing-argument message when no file is given", async () => {
    const result = await run(["check"]);

    expect(result.exitCode).toBe(2);
    expect(result.error?.message).toMatch(/Missing required argument <file>/);
  });

  it("fails when the file exports no behavior or specification", async () => {
    const result = await run(["check", fixture("test/fixtures/empty-spec.ts")]);

    expect(result.exitCode).toBe(1);
    expect(result.error?.message).toMatch(
      /exports no behavior or specification/,
    );
  });

  it("fails when the spec file cannot be found", async () => {
    const result = await run(["check", fixture("test/fixtures/does-not-exist.ts")]);

    expect(result.exitCode).toBe(1);
    expect(result.error?.message).toMatch(/Cannot find module/);
  });

  it("synthesizes an empty specification for a behavior exported without one", async () => {
    const result = await run(["check", fixture("test/fixtures/gap-coverage.ts")]);

    expect(result.exitCode).toBe(0);
    expect(stdoutOf(result)).toMatch(/unreferenced \(unreferenced\)/);
    expect(stdoutOf(result)).toMatch(/implementation\s+absent/);
  });

  it("uses a bare exported example set as the examples of its behavior", async () => {
    const checked = await run(["check", fixture("test/fixtures/bare-examples.ts")]);
    expect(checked.exitCode).toBe(0);
    expect(stdoutOf(checked)).toMatch(/value: specified/);
    expect(stdoutOf(checked)).toMatch(/doubled: specified/);
    const drawn = await run(["diagram", fixture("test/fixtures/bare-examples.ts"), "--kind", "examples"]);
    expect(drawn.exitCode).toBe(0);
    expect(stdoutOf(drawn)).not.toContain("no example rows");
    expect(stdoutOf(drawn)).toContain("| two |");
    expect(stdoutOf(drawn)).toContain("| three |");
  });

  it("lists unanswered examples and failures in the report", async () => {
    const result = await run(["check", fixture("test/fixtures/gap-coverage.ts")]);
    const stdout = stdoutOf(result);

    expect(stdout).toMatch(/! unanswered example: ready — undecided/);
    expect(stdout).not.toMatch(/依存関係の誤り/);
    expect(stdout).toMatch(/✗ archived: Expected/);
  });
});

describe("chisel machines", () => {
  it("prints the events of a run, and names their laws beside the interleavings", async () => {
    const directory = await mkdtemp(join(tmpdir(), "chisel-events-"));
    try {
      const file = join(directory, "switch.ts");
      await writeFile(file, `import * as c from ${JSON.stringify(fixture("src/index.ts"))};
import { specifyMachine } from ${JSON.stringify(fixture("src/verification.ts"))};
export const machine = c.machine("switch", { state: c.boolean(), command: c.enum(["on", "off"]), event: c.string(), initial: [false],
  update: (state, command) => c.choose(state.$eq(c.choose(command.$eq("on"), true, false)), { refused: "already so" }, { state: c.choose(state, false, true), events: ["turned"] }) });
export const specification = specifyMachine(machine, { events: { "one at most": ({ events }) => events.$length().$lte(1) }, interleavings: { copies: ["on", "off"] } });
`);
      const ran = await run(["run-machine", file, "--state", "false", "--command", '"on"']);
      expect(ran.error?.message).toBeUndefined();
      expect(JSON.parse(stdoutOf(ran)).steps).toMatchObject([{ events: ["turned"] }]);
      const refused = await run(["run-machine", file, "--state", "true", "--command", '"on"']);
      expect(JSON.parse(stdoutOf(refused)).steps).toMatchObject([{ refused: "already so" }]);
      const checked = await run(["model-check", file]);
      expect(stdoutOf(checked)).toContain("laws of events are not read over interleavings, so this says nothing of one at most");
      expect(JSON.parse(stdoutOf(await run(["model-check", file, "--json"])))).toMatchObject([{ status: "held" }, { eventLawsNotRead: ["one at most"] }]);
    } finally { await rm(directory, { recursive: true }); }
  }, 30_000);

  it("proves an invariant over an open command domain", async () => {
    const result = await run(["prove-machine", fixture("examples/open-machine.spec.ts"), "--json"]);
    expect(result.exitCode).toBe(0);
    expect(JSON.parse(stdoutOf(result))).toMatchObject([{ name: "open counter", status: "proved" }]);
  }, 15_000);
  it("checks a generated TLA+ machine with Manyan", async () => {
    const result = await run(["model-check", fixture("examples/order-machine.spec.ts"), "--engine", "tla", "--json"]);
    expect(result.exitCode).toBe(0);
    expect(JSON.parse(stdoutOf(result))).toMatchObject([{ name: "order fulfillment", status: "held" }]);
    expect(JSON.parse(stdoutOf(result))[0]).toHaveProperty("generatedStates");
    expect(JSON.parse(stdoutOf(result))[0]).not.toHaveProperty("transitions");
  });

  it("exports a TLA+ module and its model-checker configuration", async () => {
    const result = await run(["tla", fixture("examples/order-machine.spec.ts")]);
    expect(result.exitCode).toBe(0);
    const module = JSON.parse(stdoutOf(result));
    expect(module).toMatchObject({ name: "ChiselOrderFulfillment" });
    expect(module.source).toContain("Step(s, c) ==");
    expect(module.config).toContain("INIT Init NEXT Next");
    expect(module.config).toContain("INVARIANT Inv0");
  });

  it("preserves both TLA artifacts on a failed export and replaces them only with --force", async () => {
    const directory = await mkdtemp(resolve(tmpdir(), "chisel-tla-test-"));
    try {
      const file = fixture("examples/order-machine.spec.ts");
      const config = resolve(directory, "ChiselOrderFulfillment.cfg");
      const source = resolve(directory, "ChiselOrderFulfillment.tla");
      await writeFile(config, "old config");
      const refused = await run(["tla", file, "--output-dir", directory]);
      expect(refused.exitCode).toBe(1);
      expect(await readFile(config, "utf8")).toBe("old config");
      await expect(readFile(source, "utf8")).rejects.toMatchObject({ code: "ENOENT" });
      const replaced = await run(["tla", file, "--output-dir", directory, "--max-commands", "7", "--force"]);
      expect(replaced.exitCode).toBe(0);
      expect(await readFile(config, "utf8")).toContain("INVARIANT Budget");
      expect(await readFile(source, "utf8")).toContain("MaxCommands == 7");
    } finally { await rm(directory, { recursive: true, force: true }); }
  });
  it("explains what a machine check guarantees, in text and in JSON", async () => {
    const file = fixture("examples/order-machine.spec.ts");
    const text = await run(["explain", file]);
    expect(text.exitCode).toBe(0);
    expect(stdoutOf(text)).toContain("# order fulfillment: held");
    expect(stdoutOf(text)).toContain("## Scope");
    const json = await run(["explain", file, "--json", "--mutate"]);
    expect(json.exitCode).toBe(0);
    expect(JSON.parse(stdoutOf(json))).toMatchObject([{ machine: "order fulfillment", verdict: "held", sensitivity: { total: expect.any(Number) } }]);
  });
  it("draws a machine as a Graphviz DOT state diagram by default, with a command that leaves a box as one loop arrow", async () => {
    const file = fixture("examples/order-machine.spec.ts");
    const dot = await run(["diagram", file, "--view", "phase"]);
    expect(dot.exitCode).toBe(0);
    expect(stdoutOf(dot)).toMatch(/^digraph machine \{/);
    expect(stdoutOf(dot)).toMatch(/s1 -> s1 \[label=" receive/);
    expect(stdoutOf(dot)).not.toContain("stateDiagram-v2");
  });

  it("folds the states by --view, refuses past --max-nodes and a view that is no field, and writes the figure to --out", async () => {
    const file = fixture("examples/order-machine.spec.ts");
    const folded = await run(["diagram", file, "--view", "phase"]);
    expect(folded.exitCode).toBe(0);
    expect(stdoutOf(folded)).toContain('label="draft"');
    expect(stdoutOf(folded)).not.toContain("ordered=");
    const refused = await run(["diagram", file, "--max-nodes", "2"]);
    expect(refused.exitCode).toBe(1);
    expect(String(refused.error?.message)).toMatch(/a diagram can show/);
    const typo = await run(["diagram", file, "--view", "phaze"]);
    expect(String(typo.error?.message)).toMatch(/is not a field of the state/);
    expect(typo.exitCode).toBe(1);
    const out = join(await mkdtemp(join(tmpdir(), "chisel-diagram-")), "order.dot");
    try {
      expect((await run(["diagram", file, "--view", "phase", "--out", out])).exitCode).toBe(0);
      expect(await readFile(out, "utf8")).toMatch(/^digraph machine \{/);
    } finally { await rm(dirname(out), { recursive: true, force: true }); }
  });

  it("draws the legend of a state diagram apart from the figure with --legend and --legend-out, worded by --legend-text", async () => {
    const file = fixture("examples/order-machine.spec.ts");
    const dir = await mkdtemp(join(tmpdir(), "chisel-legend-"));
    try {
      const only = await run(["diagram", file, "--view", "phase", "--legend", "only"]);
      expect(only.exitCode).toBe(0);
      expect(stdoutOf(only)).toMatch(/^digraph legend \{/);
      expect(stdoutOf(only)).not.toContain("digraph machine");
      const none = await run(["diagram", file, "--view", "phase", "--legend", "none"]);
      expect(stdoutOf(none)).toMatch(/^digraph machine \{/);
      expect(stdoutOf(none)).not.toContain("legend");
      const words = join(dir, "words.json");
      await writeFile(words, JSON.stringify({ arrow: "矢印の先へ移る" }));
      const figure = join(dir, "figure.dot");
      const legend = join(dir, "legend.dot");
      expect((await run(["diagram", file, "--view", "phase", "--legend", "none", "--legend-out", legend, "--legend-text", words, "--out", figure])).exitCode).toBe(0);
      expect(await readFile(figure, "utf8")).not.toContain("legend");
      expect(await readFile(legend, "utf8")).toContain("矢印の先へ移る");
      await writeFile(words, JSON.stringify({ arow: "typo" }));
      const typo = await run(["diagram", file, "--view", "phase", "--legend-text", words]);
      expect(typo.exitCode).toBe(1);
      expect(String(typo.error?.message)).toMatch(/unknown key "arow"/);
      await writeFile(words, JSON.stringify({ shared: "heading" }));
      expect(String((await run(["diagram", file, "--view", "phase", "--legend-text", words])).error?.message)).toMatch(/unknown key "shared"/);
      await writeFile(words, JSON.stringify({ arrow: 3 }));
      expect(String((await run(["diagram", file, "--legend-text", words])).error?.message)).toMatch(/"arrow" must be a string/);
      const missing = await run(["diagram", file, "--legend-text", join(dir, "missing.json")]);
      expect(missing.exitCode).toBe(1);
      expect(String(missing.error?.message)).toMatch(/--legend-text .*missing\.json/);
    } finally { await rm(dir, { recursive: true, force: true }); }
  }, 30_000);

  describe("the lines a state diagram carries besides the figure", () => {
    const cases = [
      ["a note", "examples/open-machine.spec.ts", "note:"],
      ["a violation", "test/fixtures/docs-machine.ts", "violated:"],
      ["a heading for each of several machines", "test/fixtures/interleave-shop.spec.ts", ""],
    ] as const;

    for (const [what, path, word] of cases) {
      it(`writes ${what} as a // comment, since % does not start a comment in DOT`, async () => {
        const result = await run(["diagram", fixture(path), "--legend", "none"]);
        expect(result.exitCode).toBe(0);
        expect(stdoutOf(result)).not.toMatch(/^%%/m);
        expect(stdoutOf(result)).toMatch(new RegExp(`^// ${word}`, "m"));
      }, 30_000);

      it.skipIf(!dotAvailable)(`draws ${what} so that dot reads the whole output`, async () => {
        const result = await run(["diagram", fixture(path), "--legend", "none"]);
        const read = spawnSync("dot", ["-Tsvg"], { input: stdoutOf(result), encoding: "utf8" });
        expect(read.stderr).not.toMatch(/syntax error/);
        expect(read.status).toBe(0);
      }, 30_000);
    }
  });

  it("has no --format: politty warns that the option is unknown and the figure is Graphviz DOT whatever is asked", async () => {
    for (const format of ["dot", "mermaid"]) {
      const result = await run(["diagram", fixture("examples/order-machine.spec.ts"), "--format", format, "--view", "phase"]);
      const warnings = result.logs.entries.filter(entry => entry.stream === "stderr").map(entry => entry.message);
      expect(warnings).toContain("Warning: Unknown option: format");
      expect(stdoutOf(result)).toMatch(/^digraph machine \{/);
    }
  });

  it("draws the choices of a model as a flowchart with diagram --kind flow", async () => {
    const file = fixture("examples/verified.spec.ts");
    const drawn = await run(["diagram", file, "--kind", "flow"]);
    expect(drawn.exitCode).toBe(0);
    expect(stdoutOf(drawn)).toContain("flowchart TD");
    expect(stdoutOf(drawn)).toContain('{"$.first == true"}');
    // Several implementations of one behavior are each drawn, in a fenced block of its own.
    const several = await run(["diagram", fixture("examples/equivalent.spec.ts"), "--kind", "flow"]);
    expect(several.exitCode).toBe(0);
    expect(stdoutOf(several).match(/```mermaid/g)).toHaveLength(3);
    expect(stdoutOf(several)).toContain("(implementation 2)");
    expect(stdoutOf(several)).toContain("(implementation 3)");
    const refused = await run(["diagram", file, "--kind", "flow", "--max-nodes", "3"]);
    expect(refused.exitCode).toBe(1);
    expect(String(refused.error?.message)).toMatch(/maxNodes/);
  });
  it("writes a way table with diagram --kind table", async () => {
    const file = fixture("examples/verified.spec.ts");
    const drawn = await run(["diagram", file, "--kind", "table"]);
    expect(drawn.exitCode).toBe(0);
    expect(stdoutOf(drawn)).toContain("| Input case | Condition | Result | Example rows |");
    expect(stdoutOf(drawn)).toContain("$.first == true holds and $.second == true fails");
    expect(stdoutOf(drawn)).toContain("a row takes it");
    const several = await run(["diagram", fixture("examples/equivalent.spec.ts"), "--kind", "table"]);
    expect(several.exitCode).toBe(0);
    expect(stdoutOf(several)).toContain("(implementation 2)");
    const limited = await run(["diagram", file, "--kind", "table", "--max-nodes", "2"]);
    expect(limited.exitCode).toBe(1);
    expect(String(limited.error?.message)).toMatch(/maxRows/);
  });
  it("writes the example rows as a table of the fields that change with diagram --kind examples", async () => {
    const drawn = await run(["diagram", fixture("examples/verified.spec.ts"), "--kind", "examples"]);
    expect(drawn.exitCode).toBe(0);
    expect(stdoutOf(drawn)).toContain("## count-flags");
    expect(stdoutOf(drawn)).toContain("| row | given.first | given.second | expect.result |");
    expect(stdoutOf(drawn)).toContain("Same in every row: expect.effects = []");
    const limited = await run(["diagram", fixture("examples/verified.spec.ts"), "--kind", "examples", "--max-nodes", "1"]);
    expect(limited.exitCode).toBe(1);
    expect(String(limited.error?.message)).toMatch(/maxRows/);
  });
  it("draws the data of the behaviors as an entity-relationship diagram with diagram --kind data", async () => {
    const file = fixture("examples/order-cancellation.spec.ts");
    const drawn = await run(["diagram", file, "--kind", "data"]);
    expect(drawn.exitCode).toBe(0);
    expect(stdoutOf(drawn)).toMatch(/^erDiagram\n/);
    expect(stdoutOf(drawn)).toMatch(/\.input@/);
    expect(stdoutOf(drawn)).toContain('"cancel-order.result@accepted"');
    expect(stdoutOf(drawn)).toContain('"cancel-order.effects@refund"');
    expect(stdoutOf(drawn)).toContain('"cancel-order.result@accepted" ||--|| "cancel-order.result@accepted.order"');
    const refused = await run(["diagram", file, "--kind", "data", "--max-nodes", "1"]);
    expect(refused.exitCode).toBe(1);
    expect(String(refused.error?.message)).toMatch(/maxNodes/);
    const out = join(await mkdtemp(join(tmpdir(), "chisel-diagram-")), "data.mmd");
    try {
      expect((await run(["diagram", file, "--kind", "data", "--out", out])).exitCode).toBe(0);
      expect(await readFile(out, "utf8")).toContain("erDiagram");
    } finally { await rm(dirname(out), { recursive: true, force: true }); }
  });
  it("writes a counterexample as a Mermaid sequence diagram with model-check --out-sequence", async () => {
    const directory = await mkdtemp(join(tmpdir(), "chisel-sequence-"));
    try {
      const out = join(directory, "violation.mmd");
      const file = fixture("test/fixtures/itf-counter.spec.ts");
      const result = await run(["model-check", file, "--out-sequence", out]);
      // The counterexample still fails the run; the diagram is written beside the report.
      expect(result.exitCode).toBe(1);
      const text = await readFile(out, "utf8");
      expect(text.startsWith("sequenceDiagram\n")).toBe(true);
      expect(text).toContain("caller->>p0: go");
      expect(text).toContain("broken: ");
      const held = await run(["model-check", fixture("examples/order-machine.spec.ts"), "--out-sequence", join(directory, "none.mmd")]);
      expect(String(held.error?.message)).toMatch(/no machine has a counterexample/);
      const kept = join(directory, "kept.mmd");
      await writeFile(kept, "sentinel");
      const refused = await run(["model-check", file, "--out-sequence", kept, "--max-steps", "1"]);
      expect(refused.exitCode).toBe(1);
      expect(String(refused.error?.message)).toMatch(/maxSteps/);
      expect(await readFile(kept, "utf8")).toBe("sentinel");
      // The steps of an interleaving are reads and writes, not commands, so they are refused rather than drawn as commands.
      const interleaved = await run(["model-check", fixture("test/fixtures/interleave-shop.spec.ts"), "--out-sequence", join(directory, "shop.mmd")]);
      expect(String(interleaved.error?.message)).toMatch(/not whole commands|no machine has a counterexample/);
      // A simulated counterexample is drawn too.
      const simulated = join(directory, "simulated.mmd");
      const sim = await run(["model-check", file, "--simulate", "--seed", "1", "--out-sequence", simulated]);
      expect(sim.exitCode).toBe(1);
      expect((await readFile(simulated, "utf8")).startsWith("sequenceDiagram\n")).toBe(true);
    } finally { await rm(directory, { recursive: true, force: true }); }
  }, 30_000);
  it("checks a written report against the explanation with explain --lint", async () => {
    const file = fixture("examples/order-machine.spec.ts");
    const directory = await mkdtemp(join(tmpdir(), "chisel-lint-"));
    try {
      const clean = join(directory, "clean.md");
      await writeFile(clean, "Every state the search reached keeps the laws.\n");
      expect((await run(["explain", file, "--lint", clean])).exitCode).toBe(0);
      const bad = join(directory, "bad.md");
      await writeFile(bad, "The order machine has no bugs.\n");
      const result = await run(["explain", file, "--lint", bad]);
      expect(result.exitCode).toBe(1);
      expect(stdoutOf(result)).toContain('overclaim "no bugs"');
      expect(result.error?.message).toContain("1 sentence claims more than the evidence shows");
    } finally { await rm(directory, { recursive: true, force: true }); }
  });
  it("asks for --name when the legend alone is wanted of several machines", async () => {
    const result = await run(["diagram", fixture("test/fixtures/select-properties.spec.ts"), "--legend", "only"]);
    expect(result.exitCode).toBe(1);
    expect(String(result.error?.message)).toContain("--legend only draws the legend of one machine: pass --name");
  });

  it("asks for --name when --lint would read a report against several machines", async () => {
    const directory = await mkdtemp(join(tmpdir(), "chisel-lint-"));
    try {
      const report = join(directory, "report.md");
      await writeFile(report, "Every state the search reached keeps the laws.\n");
      const result = await run(["explain", fixture("test/fixtures/interleave-shop.spec.ts"), "--lint", report]);
      expect(result.exitCode).toBe(1);
      expect(String(result.error)).toMatch(/pass --name/);
    } finally { await rm(directory, { recursive: true, force: true }); }
  });
  it("shows a case of each law with explain --examples", async () => {
    const result = await run(["explain", fixture("examples/order-machine.spec.ts"), "--examples"]);
    expect(result.exitCode).toBe(0);
    const text = stdoutOf(result);
    expect(text).toContain("  - allowed: ");
    const section = (name: string) => text.slice(text.indexOf(`- ${name}: `)).split("\n- ")[0]!;
    expect(section("allocate")).toContain("  - accepted: ");
    expect(section("allocate")).toContain("  - refused: ");
    expect(section("receive")).toContain("  - accepted: ");
    expect(section("receive")).toContain("  - refused: ");
  });
  it("checks a typed workflow from an exported module", async () => {
    const result = await run(["model-check", fixture("examples/order-machine.spec.ts"), "--json"]);
    expect(result.exitCode).toBe(0);
    expect(JSON.parse(stdoutOf(result))).toMatchObject([{ name: "order fulfillment", status: "held" }]);
  });

  it("breaks the states down by field with --state-space, in text and in JSON, and refuses it where it cannot be done", async () => {
    const file = fixture("examples/order-machine.spec.ts");
    const json = JSON.parse(stdoutOf(await run(["model-check", file, "--state-space", "--json"])));
    expect(json[0].stateSpace.fields.length).toBeGreaterThan(0);
    expect(json[0].stateSpace).toMatchObject({ exhaustive: true, states: json[0].states });
    const text = await run(["model-check", file, "--state-space"]);
    expect(stdoutOf(text)).toContain("state space of the");
    expect(stdoutOf(await run(["model-check", file, "--json"]))).not.toContain("stateSpace");
    for (const other of [["--engine", "tla"], ["--simulate"], ["--sample-starts", "2"], ["--jobs", "2"]]) {
      const refused = await run(["model-check", file, "--state-space", ...other]);
      expect(refused.exitCode).toBe(1);
      expect(String(refused.error)).toContain("--state-space is only used with --engine chisel");
    }
  });

  it("says what a result over a coarse machine depends on (assumes), in text and JSON", async () => {
    const file = fixture("test/fixtures/refine-shop.spec.ts");
    const json = JSON.parse(stdoutOf(await run(["model-check", file, "--json"])));
    expect(json[0].status).toBe("held");
    expect(json[0].assumes).toStrictEqual([{ field: "approval", name: "approval refines outcome", detailed: "approval", coarse: "outcome", status: "held", states: 3 }]);
    expect(stdoutOf(await run(["model-check", file]))).toContain("assumes approval: approval refines outcome: held (3 detailed states)");
    const refused = await run(["model-check", file, "--engine", "tla"]);
    expect(refused.exitCode).toBe(1);
    expect(String(refused.error)).toContain("does not check the refinement");
  });

  it("slices the state with --slice, says what was kept, and refuses it where it cannot be done", async () => {
    const file = fixture("test/fixtures/slice-shop.spec.ts");
    const json = JSON.parse(stdoutOf(await run(["model-check", file, "--slice", "--json"])));
    expect(json[0].slice).toStrictEqual({ kept: ["paid"], dropped: ["note"] });
    expect(stdoutOf(await run(["model-check", file, "--slice"]))).toContain("left out of the search: note");
    const off = JSON.parse(stdoutOf(await run(["model-check", fixture("examples/order-machine.spec.ts"), "--slice", "--json"])));
    expect(off[0].slice.dropped).toStrictEqual([]);
    expect(off[0].slice.reason).toMatch(/columns|requires/);
    expect(stdoutOf(await run(["model-check", file, "--json"]))).not.toContain("\"slice\"");
    for (const other of [["--engine", "tla"], ["--simulate"], ["--jobs", "2"], ["--state-space"]]) {
      const refused = await run(["model-check", file, "--slice", ...other]);
      expect(refused.exitCode).toBe(1);
      expect(String(refused.error)).toContain("--slice is only used with --engine chisel");
    }
  });

  it("lists a run for each law with --counterexamples, leaves failures out with --no-faults, and refuses both where they cannot be done", async () => {
    const file = fixture("test/fixtures/two-laws.spec.ts");
    const first = JSON.parse(stdoutOf(await run(["model-check", file, "--json"])));
    expect(first[0]).toMatchObject({ status: "broken", counterexample: { reason: "Invariant charged only when paid failed after mark failed" } });
    expect(Object.keys(first[0])).not.toContain("counterexamples");
    expect(Object.keys(first[0])).not.toContain("faults");
    const each = await run(["model-check", file, "--counterexamples", "each-law", "--json"]);
    expect(each.exitCode).toBe(1);
    expect(JSON.parse(stdoutOf(each))[0].counterexamples.map((trace: { reason: string }) => trace.reason)).toStrictEqual([
      "Invariant charged only when paid failed after mark failed", "Invariant refunded only when paid failed"]);
    const text = stdoutOf(await run(["model-check", file, "--counterexamples", "each-law"]));
    expect(text).toContain("  2 counterexamples, the shortest for each law broken:");
    expect(text.match(/"reason":"Invariant/g)).toHaveLength(2);
    const states = JSON.parse(stdoutOf(await run(["model-check", file, "--counterexamples", "each-state", "--max-counterexamples", "3", "--json"])));
    expect(states[0]).toMatchObject({ status: "broken", reason: "Reached maxCounterexamples (3); the search stopped there" });
    expect(states[0].counterexamples).toHaveLength(3);
    const quiet = JSON.parse(stdoutOf(await run(["model-check", file, "--no-faults", "--counterexamples", "each-law", "--json"])));
    expect(quiet[0].faults).toBe(false);
    expect(quiet[0].counterexamples.map((trace: { reason: string }) => trace.reason)).toStrictEqual(["Invariant refunded only when paid failed"]);
    expect(stdoutOf(await run(["model-check", file, "--no-faults"]))).toContain("  no effect was failed and no process died (--no-faults)");
    expect(stdoutOf(await run(["model-check", file, "--no-faults", "--jobs", "2", "--json"]))).toBe(stdoutOf(await run(["model-check", file, "--no-faults", "--json"])));
    for (const flags of [["--counterexamples", "each-law"], ["--no-faults"]]) {
      for (const other of [["--engine", "tla"], ["--simulate"]]) {
        const refused = await run(["model-check", file, ...flags, ...other]);
        expect(refused.exitCode).toBe(1);
        expect(String(refused.error)).toContain("--counterexamples and --no-faults are only used with --engine chisel");
      }
    }
    const lone = await run(["model-check", file, "--max-counterexamples", "3"]);
    expect(String(lone.error)).toContain("--max-counterexamples is only used with --counterexamples each-law or each-state");
  }, 60_000);

  it("reproduces the same machine counterexample with the same seed", async () => {
    const file = fixture("test/fixtures/simulate-counter.spec.ts");
    const broken = await run(["model-check", file, "--seed", "1", "--runs", "50", "--steps", "10", "--json"]);
    expect(broken.exitCode).toBe(1);
    expect(JSON.parse(stdoutOf(broken))).toMatchObject([{ name: "big counter", status: "broken", seed: 1, reproduce: "Use seed=1 to reproduce",
      counterexample: { start: 0, reason: "Invariant below 3 failed" } }]);
    expect(JSON.parse(stdoutOf(broken))[0].counterexample.commands).toStrictEqual(["inc", "inc", "inc"]);
    const same = await run(["model-check", file, "--seed", "1", "--runs", "50", "--steps", "10", "--json"]);
    expect(stdoutOf(same)).toBe(stdoutOf(broken));
  });

  it("reports the shortened simulation trace in JSON and text", async () => {
    const file = fixture("test/fixtures/simulate-counter.spec.ts");
    const long = await run(["model-check", file, "--seed", "1", "--runs", "50", "--steps", "50", "--json"]);
    expect(JSON.parse(stdoutOf(long))[0]).toMatchObject({ shrunk: { to: 3 }, counterexample: { commands: ["inc", "inc", "inc"] } });
    expect(stdoutOf(await run(["model-check", file, "--seed", "1", "--runs", "50", "--steps", "50"]))).toMatch(/shrunk from \d+ to 3 commands/);
  });

  it("reports a simulation without violations as undetermined and prints the seed", async () => {
    const file = fixture("test/fixtures/simulate-counter.spec.ts");
    const text = stdoutOf(await run(["model-check", file, "--simulate", "--runs", "2", "--steps", "1"]));
    expect(text).toContain("big counter: undetermined (2 runs, 2 steps)");
    expect(text).toContain("sampled 2 runs, no violation");
    expect(text).toContain("Use seed=1 to reproduce");
  });

  it("simulates a machine with goals and a terminal, reporting a goal reached and a stuck state", async () => {
    const file = fixture("test/fixtures/simulate-goals.spec.ts");
    const result = await run(["model-check", file, "--seed", "1", "--runs", "50", "--steps", "20", "--json"]);
    expect(result.exitCode).toBe(1);
    expect(JSON.parse(stdoutOf(result))).toMatchObject([{ name: "climber", status: "broken", reason: "Stuck in a state that is not terminal: no command changes it",
      reached: [{ name: "three", status: "reached", trace: { reason: "Reached three" } }, { name: "too far", status: "undetermined" }] }]);
    const text = stdoutOf(await run(["model-check", file, "--simulate", "--runs", "50", "--steps", "20"]));
    expect(text).toMatch(/reach three: reached \[("inc"|"reset"|,)+\]/);
    expect(text).toMatch(/reach three: reached .* \(entered in 1 of 1 runs\)/);
    expect(text).toContain("reach too far: undetermined (entered in 0 of 1 runs)");
    // The state is too wide to list, so the TLA+ engine reads the states the machine reaches, all of them: a goal none of them holds is not reached.
    const wide = await run(["model-check", file, "--engine", "tla"]);
    expect(wide.exitCode).toBe(1);
    expect(stdoutOf(wide)).toMatch(/reach three: reached .*\n\s*reach too far: unreached/);
  });

  it("refuses simulation options where they mean nothing", async () => {
    const file = fixture("examples/order-machine.spec.ts");
    expect((await run(["model-check", file, "--runs", "5"])).exitCode).toBe(1);
    expect((await run(["model-check", file, "--seed", "1", "--engine", "tla"])).exitCode).toBe(1);
    expect((await run(["model-check", file, "--seed", "-1"])).exitCode).toBe(2);
    expect((await run(["model-check", file, "--simulate", "--max-states", "5"])).exitCode).toBe(1);
  });

  it("prints what each command does in each state of the declared columns", async () => {
    const file = fixture("examples/order-machine.spec.ts");
    const text = stdoutOf(await run(["model-check", file]));
    expect(text).toContain("phase=draft");
    expect(text).toContain('    {"type":"allocate"}: changes never, precondition never');
    expect(text).toContain('    {"type":"receive","units":1}: changes sometimes, precondition sometimes');
    const json = JSON.parse(stdoutOf(await run(["model-check", file, "--json"])));
    expect(json[0].matrix.columns).toStrictEqual(["phase"]);
  });

  it("prints column values that are bigints or hold quotes as they are", async () => {
    const result = await run(["model-check", fixture("test/fixtures/matrix-columns.spec.ts")]);
    expect(result.exitCode).toBe(0);
    expect(stdoutOf(result)).toContain('count=0, label=a"b');
  });

  it("fails the command when a proof is incomplete", async () => {
    const result = await run(["model-check", fixture("examples/order-machine.spec.ts"), "--max-states", "1"]);
    expect(result.exitCode).toBe(1);
    expect(stdoutOf(result)).toMatch(/undetermined/);
  });

  it("bounds the search with --max-depth and refuses it for the tla engine", async () => {
    const bounded = await run(["model-check", fixture("examples/order-machine.spec.ts"), "--max-depth", "1"]);
    expect(bounded.exitCode).toBe(1);
    expect(stdoutOf(bounded)).toMatch(/No violation within 1 commands/);
    const tla = await run(["model-check", fixture("examples/order-machine.spec.ts"), "--engine", "tla", "--max-depth", "1"]);
    expect(tla.exitCode).toBe(1);
    expect(String(tla.error)).toMatch(/--max-depth is not used with --engine tla/);
  });

  it("selects the invariants to check with --only and --except", async () => {
    const file = fixture("test/fixtures/select-properties.spec.ts");
    const all = await run(["model-check", file, "--name", "counter"]);
    expect(all.exitCode).toBe(1);
    expect(stdoutOf(all)).toContain("Invariant stays below two failed");
    const only = await run(["model-check", file, "--name", "counter", "--only", "never negative", "--only", "never decreases"]);
    expect(only.exitCode).toBe(0);
    expect(stdoutOf(only)).toContain("counter: held");
    const broken = await run(["model-check", file, "--name", "counter", "--only", "stays below two"]);
    expect(broken.exitCode).toBe(1);
    expect(stdoutOf(broken)).toContain("Invariant stays below two failed");
    const except = await run(["model-check", file, "--name", "counter", "--except", "stays below two"]);
    expect(except.exitCode).toBe(0);
    expect(stdoutOf(except)).toContain("counter: held");
    const tla = await run(["model-check", file, "--name", "counter", "--engine", "tla", "--except", "stays below two"]);
    expect(tla.exitCode).toBe(0);
    expect(stdoutOf(tla)).toContain("counter: held");
  }, 30_000);

  it("leaves out a machine that holds none of the --only names", async () => {
    const file = fixture("test/fixtures/select-properties.spec.ts");
    const json = JSON.parse(stdoutOf(await run(["model-check", file, "--only", "stays at zero or more", "--json"])));
    expect(json.map((report: { name: string }) => report.name)).toStrictEqual(["second counter"]);
  });

  it("refuses an unknown name, listing the known ones, and --only with --except", async () => {
    const file = fixture("test/fixtures/select-properties.spec.ts");
    const unknown = await run(["model-check", file, "--only", "nothing"]);
    expect(unknown.exitCode).toBe(1);
    expect(String(unknown.error)).toContain("Unknown property nothing. Known invariants, transitions, event laws, reach goals and liveness properties: stays below two, never negative, never decreases, stays at zero or more");
    const both = await run(["model-check", file, "--only", "never negative", "--except", "stays below two"]);
    expect(both.exitCode).toBe(1);
    expect(String(both.error)).toContain("--only and --except cannot be used together");
  });

  it("refuses --validation-limit for an engine that has no translation to validate", async () => {
    const result = await run(["model-check", fixture("examples/order-machine.spec.ts"), "--validation-limit", "5"]);
    expect(result.exitCode).toBe(1);
    expect(String(result.error)).toMatch(/--validation-limit is only used with --engine tla/);
  });

  it("executes a transition without choosing a persistence backend", async () => {
    const result = await run([
      "run-machine", fixture("examples/order-machine.ts"),
      "--state", '{"phase":"draft","ordered":2,"received":0}',
      "--command", '{"type":"submit"}',
    ]);
    expect(result.exitCode).toBe(0);
    expect(JSON.parse(stdoutOf(result))).toMatchObject({
      state: { phase: "issued", ordered: 2, received: 0 },
      steps: [{ command: { type: "submit" } }, { command: { type: "allocate" } }],
    });
  });

  it("runs a command that declares effects and fails the ones it is told to", async () => {
    const file = fixture("test/fixtures/effects-machine.ts");
    const args = ["run-machine", file, "--state", '{"label":"none","migrated":false}', "--command", '"deploy"'];
    expect(JSON.parse(stdoutOf(await run(args)))).toMatchObject({
      state: { label: "checkpoint", migrated: true },
      steps: [{ performed: [{ name: "writeLabel", outcome: "succeeded" }, { name: "runScript", outcome: "succeeded" }, { name: "writeLabel", outcome: "succeeded" }] }],
    });
    expect(JSON.parse(stdoutOf(await run([...args, "--fail", "none, runScript"])))).toMatchObject({
      state: { label: "in-progress", migrated: false },
    });
    expect(JSON.parse(stdoutOf(await run([...args, "--fail", "runScript"])))).toMatchObject({
      state: { label: "in-progress", migrated: false },
      steps: [{ performed: [{ name: "writeLabel", outcome: "succeeded" }, { name: "runScript", outcome: "failed" }] }],
    });
  });

  it("stops a command where the process is told to die", async () => {
    const file = fixture("test/fixtures/effects-machine.ts");
    const result = await run(["run-machine", file, "--state", '{"label":"none","migrated":false}', "--command", '"deploy"', "--die-after", "1"]);
    expect(JSON.parse(stdoutOf(result))).toMatchObject({
      state: { label: "in-progress", migrated: false },
      steps: [{ performed: [{ name: "writeLabel", outcome: "succeeded" }], died: { after: 1 } }],
    });
  });

  it.each([
    ["guarded shop", "native", "held"],
    ["unguarded shop", "native", "broken"],
    ["three shop", "native", "held"],
    ["guarded shop", "tla", "held"],
    ["unguarded shop", "tla", "broken"],
  ] as const)("checks %s interleavings with %s", async (name, engine, status) => {
    const file = fixture("test/fixtures/interleave-shop.spec.ts");
    const args = engine === "native" ? [] : ["--engine", engine];
    const result = await run(["model-check", file, "--name", name, ...args]);
    expect(result.exitCode).toBe(status === "held" ? 0 : 1);
    expect(stdoutOf(result)).toContain(`${name} (interleavings): ${status}`);
  }, 15_000);

  it.each(["each-law", "each-state"] as const)("rejects %s collection for interleaving specifications", async mode => {
    const result = await run(["model-check", fixture("test/fixtures/interleave-shop.spec.ts"), "--counterexamples", mode]);
    expect(result.exitCode).toBe(1);
    expect(String(result.error)).toContain("not supported for specifications declaring interleavings");
  });

  it("propagates --no-faults to the separate interleaving check", async () => {
    const file = fixture("test/fixtures/interleave-external.spec.ts");
    const result = await run(["model-check", file, "--no-faults", "--json"]);
    const [, actual] = JSON.parse(stdoutOf(result));
    const { interference } = await import("./fixtures/interleave-external.spec.js");
    const { checkInterleavings } = await import("../src/verification.js");
    const expected = checkInterleavings(interference, { ...interference.interleavings!, faults: false });
    expect(actual).toMatchObject({ ...expected, faults: false });
    const output = stdoutOf(await run(["model-check", file, "--no-faults"]));
    expect(output).toContain("interference (interleavings): broken");
    expect(output).toContain("no effect was failed and no process died (--no-faults)");
  });

  it.each(["native", "tla"])("checks declared external writes with %s", async engine => {
    const file = fixture("test/fixtures/interleave-external.spec.ts");
    const args = engine === "native" ? [] : ["--engine", engine];
    const result = await run(["model-check", file, "--json", ...args]);
    expect(result.exitCode).toBe(1);
    const [single, concurrent] = JSON.parse(stdoutOf(result));
    expect(single.status).toBe("held");
    expect(concurrent.status).toBe("broken");
    if (engine === "native") {
      expect(concurrent.counterexample.steps).toMatchObject([
        { action: "external", index: 1 }, { action: "read", copy: 0 }, { action: "write", copy: 0 },
      ]);
    } else expect(concurrent.validation.interleaving.complete).toBe(true);
  });

  it("preserves the signed zero needed to replay a counterexample in JSON", async () => {
    const file = fixture("test/fixtures/interleave-signed-zero.spec.ts");
    const result = await run(["model-check", file, "--json"]);
    const [, report] = JSON.parse(stdoutOf(result));
    expect(report.status).toBe("broken");
    expect(report.counterexample.start.n).toBe(-0);
    expect(report.counterexample.steps[0].before.n).toBe(-0);
    const { signed } = await import("./fixtures/interleave-signed-zero.spec.js");
    const { checkInterleavings } = await import("../src/verification.js");
    const replay = checkInterleavings(signed, { ...signed.interleavings!, starts: [report.counterexample.start] });
    expect(replay).toMatchObject({ status: "broken", counterexample: report.counterexample });
  });

  it("lists the machine and interleaving reports separately in JSON", async () => {
    const file = fixture("test/fixtures/interleave-shop.spec.ts");
    const json = JSON.parse(stdoutOf(await run(["model-check", file, "--name", "unguarded shop", "--json"])));
    expect(json.map((report: { name: string }) => report.name)).toStrictEqual(["unguarded shop", "unguarded shop (interleavings)"]);
  }, 30_000);

  it("passes the command limit to runtime execution", async () => {
    const result = await run(["run-machine", fixture("examples/order-machine.ts"),
      "--state", '{"phase":"draft","ordered":2,"received":0}', "--command", '{"type":"submit"}', "--max-commands", "1"]);
    expect(result.exitCode).toBe(1);
  });
});

describe("chisel check with a position the invariants leave empty", () => {
  it("prints the position as a model error", async () => {
    const result = await run(["check", fixture("test/fixtures/empty-position.ts")]);

    expect(stdoutOf(result)).toMatch(
      /^  ! model error: @入力済み\.数量: no value satisfies the invariants \(invariant \$ >= 10, invariant \$ <= 5\)$/m,
    );
  });
});

describe("chisel check with a way no row can take", () => {
  it("counts the way under its reason instead of listing it as a gap", async () => {
    const result = await run(["check", fixture("test/fixtures/infeasible-way.ts")]);

    expect(stdoutOf(result)).toMatch(
      /^    no row owed: the guard conditions cannot hold together for this value — 1$/m,
    );
  });
});

describe("chisel check with an input case the input sum refuses", () => {
  it("prints the case as excluded beside the input coverage", async () => {
    const result = await run(["check", fixture("test/fixtures/refused-case.ts")]);

    expect(stdoutOf(result)).toMatch(/^  input variants +0\/1; missing 入力済み; excluded 廃止$/m);
  });
});

describe("chisel check with ensures clauses", () => {
  it("prints how much of each rule the check reads and the cases no rule states", async () => {
    const result = await run(["check", fixture("test/fixtures/ensures-readings.ts")]);
    const stdout = stdoutOf(result);

    expect([
      /^    入力を写す: value\.数量 >= input\.数量 — derivable$/m.test(stdout),
      /^    商品は同じ: value\.商品ID == input\.商品ID — exact match$/m.test(stdout),
      /^    results not stated: 保留$/m.test(stdout),
    ]).toStrictEqual([true, true, true]);
  });
});

describe("chisel check with a composition", () => {
  it("measures the composition over its own cases and has no arms to measure", async () => {
    const result = await run(["check", fixture("test/fixtures/composition.ts")]);
    const stdout = stdoutOf(result);

    expect([
      /^見積 \(見積もる\)$/m.test(stdout),
      /^  result variants +1\/2; missing 無効$/m.test(stdout),
      /^  arms +not applicable$/m.test(stdout),
    ]).toStrictEqual([true, true, true]);
  });
});

describe("chisel check with disregards it did not check", () => {
  it("prints each row whose disregarded combinations it did not try, apart from rows it could not run", async () => {
    const result = await run(["check", fixture("test/fixtures/disregards-not-checked.ts")]);

    expect(stdoutOf(result)).toMatch(
      /^  ! row whose disregards were not checked: 全部倒れた — 511 disregards combinations exceed the limit of 255, so they were not checked$/m,
    );
  });
});

describe("chisel check with the limits of the disregards check", () => {
  it("takes the limit on the combinations it tries from an option", async () => {
    const result = await run([
      "check",
      fixture("test/fixtures/disregards-not-checked.ts"),
      "--disregard-combinations",
      "1000",
    ]);

    expect(stdoutOf(result)).not.toMatch(/row whose disregards were not checked/);
  });

  it("takes the limit on the candidates it counts from an option", async () => {
    const result = await run([
      "check",
      fixture("test/fixtures/disregards-not-checked.ts"),
      "--disregard-candidates",
      "10",
    ]);

    expect(stdoutOf(result)).toMatch(
      /^  ! row whose disregards were not checked: 全部倒れた — 511 candidate disregards combinations exceed the limit of 10, so they were not counted$/m,
    );
  });
});

describe("chisel check with the limit of the combinations feasibility tries", () => {
  it("takes the limit from an option and leaves a way past it undecided", async () => {
    const result = await run([
      "check",
      fixture("test/fixtures/finite-invariants.ts"),
      "--feasibility-combinations",
      "1",
    ]);

    expect(stdoutOf(result)).toMatch(
      /^    undecided: more combinations of values to try together with the invariants than the limit of 1 — 1$/m,
    );
  });
});

describe("chisel check and generate with the limit of the ways listed", () => {
  it("leaves a decision with more ways than the limit unmeasured in check", async () => {
    const result = await run(["check", fixture("test/fixtures/many-ways.ts"), "--feasibility-ways", "3"]);

    expect(stdoutOf(result)).toMatch(/^  ways +not measured, to be changed first: 多い \(to be changed first\)$/m);
  });

  it("measures the decision past the limit with --to-the-end and says so, while --strict still fails without it", async () => {
    const lifted = await run(["check", fixture("test/fixtures/many-ways.ts"), "--feasibility-ways", "5", "--to-the-end"]);
    const stdout = stdoutOf(lifted);

    expect(stdout).not.toContain("to be changed first");
    expect(stdout).not.toContain("--feasibility-ways");
    expect(stdout).toMatch(/^  ↻ measured to the end with --to-the-end: \S+ has 11 ways, past the limit of 5$/m);
    expect(stdout).toMatch(/\(complete\)$/m);
    expect((await run(["check", fixture("test/fixtures/many-ways.ts"), "--feasibility-ways", "5", "--strict"])).exitCode).toBe(1);
  });

  it("says what to change in the model before the report", async () => {
    const result = await run(["check", fixture("test/fixtures/many-ways.ts"), "--feasibility-ways", "5"]);
    const stdout = stdoutOf(result);

    expect(stdout).toMatch(/^Before measuring:\n  ↻ 多い: 13 ways, over the limit of 5, so it is not measured\./);
    expect(stdout).toContain("Make each of guard 1 (4 ways), guard 2 (4 ways) a behavior of its own and join them with compose, and each stage is measured within the limit.");
    expect(stdout.indexOf("Before measuring:")).toBeLessThan(stdout.indexOf("多さ (数える)"));
  });

  it("names such a decision instead of composing its ways in generate", async () => {
    const result = await run(["generate", fixture("test/fixtures/many-ways.ts"), "--feasibility-ways", "3"]);

    expect(stdoutOf(result)).toMatch(/^\/\/ Way not composed: 多い: not composed \(more ways than the limit of 3\)$/m);
  });
});

describe("chisel generate with rows suggested from a called behavior", () => {
  it("counts the suggested rows apart from the rows owed", async () => {
    const result = await run(["generate", fixture("test/fixtures/suggested.ts")]);

    expect(stdoutOf(result)).toMatch(/^\/\/ 0 rows owed, 1 suggested rows \(nothing owed\)$/m);
    expect(stdoutOf(result)).toContain("ask 在庫() the input of recorded row \\\"商品-Bは0個\\\" with $.商品ID");
  });
});

describe("chisel check with a step a run stops at under a stand-in", () => {
  it("prints the stand-in the run stopped with beside its input", async () => {
    const result = await run(["check", fixture("test/fixtures/stops-with.ts")]);

    expect(stdoutOf(result)).toMatch(/the run may stop: 平均を出す: quotient\(\$\.合計, deps\.人数\) — input \{(?=[^}]*種別: "入力済み")(?=[^}]*合計: 0)[^}]*\}, with \{(?=[^}]*人数: 0)[^}]*\}/s);
  });
});

describe("chisel check with an external implementation", () => {
  it("prints each row it could not run and why", async () => {
    const result = await run(["check", fixture("test/fixtures/external.ts")]);

    expect(stdoutOf(result)).toMatch(
      /^  ! row that could not run: 商品Aは10個 — cannot run: external stage \(在庫を照会する: 在庫サービスが答える\)$/m,
    );
  });
});

describe("chisel generate", () => {
  it("prints ready-to-paste example rows for uncovered input variants", async () => {
    const result = await run([
      "generate",
      fixture("examples/order-cancellation.spec.ts"),
    ]);

    expect(result.exitCode).toBe(0);
    const stdout = stdoutOf(result);
    expect(stdout).toMatch(/^  "cancel-order: preparing": \{$/m);
    expect(stdout).toMatch(/expect: c\.todo\(/);
  });

  it("imports decimal.js beside chisel when a row it writes holds a Decimal", async () => {
    const result = await run(["generate", fixture("test/fixtures/decimal-weight.ts")]);

    expect(stdoutOf(result).match(/^import .*;$/gm)).toStrictEqual([
      'import * as c from "@toiroakr/chisel/full";',
      'import { Decimal } from "decimal.js";',
    ]);
    expect(stdoutOf(result)).toContain('      weight: new Decimal("0.001"),');
  });

  it("wraps rows for a behavior with no specification in imports and spec", async () => {
    const result = await run(["generate", fixture("test/fixtures/gap-coverage.ts")]);

    expect(stdoutOf(result).match(/^import .* from "@toiroakr\/chisel\/full";$/gm)).toStrictEqual([
      'import * as c from "@toiroakr/chisel/full";',
    ]);
    expect(stdoutOf(result)).toContain(
      [
        "export const unreferencedBehaviorExamples = c.examples(unreferencedBehavior, {",
        '  "unreferenced: ready": {',
        "    given: {",
        '      state: "ready",',
        '      id: "<id>",',
        "    },",
        '    expect: c.todo("a human must decide the expected result of ready"),',
        "  },",
      ].join("\n"),
    );
    expect(stdoutOf(result)).toContain(
      [
        "export const unreferencedBehaviorImplementation = c.implement(unreferencedBehavior, {",
        "  cases: {",
        '    ready: c.todo("decision for ready is yet to be decided"),',
        '    archived: c.todo("decision for archived is yet to be decided"),',
        "  },",
        "  controls: {",
        '    none: c.todo("control for none is yet to be decided"),',
        "  },",
        "});",
      ].join("\n"),
    );
    expect(stdoutOf(result)).toContain(
      [
        'export const unreferencedBehaviorSpecification = c.spec("unreferenced", {',
        "  examples: unreferencedBehaviorExamples,",
        "  implementation: unreferencedBehaviorImplementation,",
        "});",
      ].join("\n"),
    );
  });

  it("prints only rows, each with a trailing comma, for a specification that has examples", async () => {
    const result = await run(["generate", fixture("examples/order-cancellation.spec.ts")]);

    expect(stdoutOf(result)).toMatch(/^  \},$/m);
    expect(stdoutOf(result)).not.toMatch(/^import /m);
  });

  it("derives a binding name from the behavior when it has no exported name of its own", async () => {
    const result = await run(["generate", fixture("test/fixtures/gap-coverage.ts")]);

    expect(result.exitCode).toBe(0);
    expect(stdoutOf(result)).toMatch(/^inlineCheck: no input variant is uncovered$/m);
  });
});

describe("chisel (root command)", () => {
  it("fails for an unknown subcommand", async () => {
    const result = await run([
      "frobnicate",
      fixture("examples/order-cancellation.spec.ts"),
    ]);

    expect(result.exitCode).toBe(2);
    expect(result.error?.message).toMatch(/Unknown subcommand: frobnicate/);
  });
});

describe("cli entry point (subprocess)", () => {
  it("runs check end-to-end through the shebang entry point and honours --strict", () => {
    const result = spawnSync(
      process.execPath,
      ["--import", "tsx", "src/cli.ts", "check", "examples/order-cancellation.spec.ts", "--strict"],
      { cwd: repoRoot, encoding: "utf8" },
    );

    expect(result.status).toBe(1);
    expect(result.stdout).toMatch(/order cancellation \(cancel-order\)/);
    expect(result.stdout).toMatch(/adequacy: not satisfied/);
    expect(result.stderr).toMatch(/Some specification is not adequate/);
  }, 30_000);

  it("says a run of --to-the-end cut by --timeout is undetermined, and exits 1", () => {
    const result = spawnSync(process.execPath, ["--import", "tsx", "src/cli.ts", "check", "test/fixtures/many-ways.ts", "--to-the-end", "--timeout", "1"], { cwd: repoRoot, encoding: "utf8" });
    expect(result.status).toBe(1);
    expect(result.stderr).toContain("--to-the-end was cut by --timeout: the measurement is undetermined, never satisfied");
  }, 30_000);

  it("exits 2 for an unknown property name, as for any other wrong command line", () => {
    const result = spawnSync(process.execPath, ["--import", "tsx", "src/cli.ts", "model-check", "test/fixtures/select-properties.spec.ts", "--only", "nothing"], { cwd: repoRoot, encoding: "utf8" });
    expect(result.status).toBe(2);
    expect(result.stderr).toContain("Unknown property nothing");
  }, 30_000);
});

describe("chisel check with classes", () => {
  async function report(): Promise<string> {
    const result = await run(["check", fixture("test/fixtures/classes.ts")]);
    return stdoutOf(result);
  }

  it("prints each divided position with the classes no row is in", async () => {
    expect(await report()).toMatch(/^    @商品あり\.クーポン +1\/2; missing present$/m);
  });

  it("prints the positions the model draws no line through as not derivable", async () => {
    expect(await report()).toMatch(
      /^  not derivable +@商品あり\.カートID, @商品あり\.クーポン\?$/m,
    );
  });

  it("prints how far the rows got for each input case", async () => {
    expect(await report()).toMatch(/^  evidence \(input\) +商品あり: specified, executed, verified$/m);
  });

  it("prints how far the rows got for each effect case", async () => {
    expect(await report()).toMatch(/^  evidence \(effects\) +決済要求: specified, observed, verified$/m);
  });

  it("prints arms as not measured and names the decisions it could not read", async () => {
    expect(await report()).toMatch(
      /^  arms +not measured; decisions not read: 確定する$/m,
    );
  });

  it("prints the combinations of classes as counts without asking for rows", async () => {
    const result = await run(["check", fixture("test/fixtures/pairs.ts")]);

    expect(stdoutOf(result)).toMatch(
      /^  pairs +@入力済み\.ギフト × @入力済み\.速達 1\/4$/m,
    );
  });

  it("prints the verdict in both words", async () => {
    expect(await report()).toMatch(/^adequacy: not satisfied$/m);
  });
});

describe("chisel check with borders", () => {
  async function report(): Promise<string> {
    const result = await run(["check", fixture("test/fixtures/borders.ts")]);
    return stdoutOf(result);
  }

  it("prints a class the rules refuse as excluded", async () => {
    expect(await report()).toMatch(/^    @入力済み\.同意 +1\/1; excluded false$/m);
  });

  it("prints each border with the rule that drew it", async () => {
    expect(await report()).toMatch(/^    @入力済み\.数量 +invariant \$ >= 1$/m);
  });

  it("prints each point with its role, relation and what became of it", async () => {
    const text = await report();

    expect([
      /^      ON  = 1 +met$/m.test(text),
      /^      OFF = 0 +excluded$/m.test(text),
      /^      IN  > 1 +! gap$/m.test(text),
      /^      OUT < 0 +excluded$/m.test(text),
    ]).toStrictEqual([true, true, true, true]);
  });
});

describe("chisel check with a border no row tells from a line beside it", () => {
  it("prints the line beside the border that every row falls on the same side of, and where to write a row", async () => {
    const result = await run(["check", fixture("test/fixtures/beside.ts")]);

    expect(stdoutOf(result)).toMatch(
      /^      line beside +! no row tells it from -@入力済み\.x \+ @入力済み\.y = 0: write a row at @入力済み\.x = 1, @入力済み\.y = 2$/m,
    );
  });
});

describe("chisel check and generate with a model body", () => {
  async function output(command: "check" | "generate"): Promise<string> {
    const result = await run([command, fixture("test/fixtures/rules.ts")]);
    return stdoutOf(result);
  }

  it("prints the arms as measured and marks each one", async () => {
    const text = await output("check");

    expect([
      /^  arms +measured \(complete\)$/m.test(text),
      /^    在庫を確かめる: guard all\(\$\.明細, \$\.明細\[\]\.数量 <= \$\.明細\[\]\.在庫数\) holds +met$/m.test(text),
      /^    在庫を確かめる: guard all\(\$\.明細, \$\.明細\[\]\.数量 <= \$\.明細\[\]\.在庫数\) else +! gap$/m.test(text),
    ]).toStrictEqual([true, true, true]);
  });

  it("prints the rules of the model body with the way each one goes", async () => {
    const text = await output("check");

    expect([
      /^  ways +measured \(complete\)$/m.test(text),
      /^    在庫を確かめる: all\(\$\.明細, \$\.明細\[\]\.数量 <= \$\.明細\[\]\.在庫数\) holds → otherwise +met$/m.test(text),
    ]).toStrictEqual([true, true]);
  });

  it("says every comparison in the guards could be read", async () => {
    expect(await output("check")).toMatch(/^  comparisons +all read \(complete\)$/m);
  });

  it("generates rows at the points of a guard border", async () => {
    expect(await output("generate")).toMatch(/在庫数 OFF \(= 1\)/);
  });
});

describe("chisel generate with a way it could not compose", () => {
  it("names the way as a comment instead of leaving it out", async () => {
    const result = await run(["generate", fixture("test/fixtures/uncomposable.ts")]);

    expect(stdoutOf(result)).toMatch(
      /^\/\/ Way not composed: 並び: \$\.姓 < \$\.名 holds → otherwise$/m,
    );
  });
});

describe("chisel generate --ways", () => {
  const way = '$.甲 == "x" holds, $.乙 == true holds → otherwise';

  it("names a way no single move reaches as a comment by default", async () => {
    const result = await run(["generate", fixture("test/fixtures/finite-ways.ts")]);

    expect(stdoutOf(result)).toContain(`// Way not composed: 両方そろえば: ${way}`);
  });

  it("writes a row for that way when asked to compose ways", async () => {
    const result = await run(["generate", fixture("test/fixtures/finite-ways.ts"), "--ways"]);
    const text = stdoutOf(result);

    expect([text.includes(`${JSON.stringify(`判定する: 両方そろえば ${way}`)}: {`), text.includes("Way not composed")]).toStrictEqual([
      true,
      false,
    ]);
  });
});

describe("chisel generate with the limit of the combinations feasibility tries", () => {
  it("takes the limit from an option, past which a class it cannot rule out is named", async () => {
    const result = await run([
      "generate",
      fixture("test/fixtures/finite-exclusion.ts"),
      "--feasibility-combinations",
      "1",
    ]);

    expect(stdoutOf(result)).toMatch(/^\/\/ Way not composed: 決まる: @入力済み\.乙 = v: /m);
  });
});

describe("chisel check --json", () => {
  it("writes the reports as one JSON document with a schema version", async () => {
    const result = await run(["check", fixture("test/fixtures/rules.ts"), "--json"]);
    const document = JSON.parse(stdoutOf(result)) as {
      readonly schemaVersion: number;
      readonly reports: readonly { readonly specification: string; readonly verdict: string }[];
    };

    expect({
      schemaVersion: document.schemaVersion,
      reports: document.reports.map(({ specification, verdict }) => ({ specification, verdict })),
    }).toStrictEqual({
      schemaVersion: 2,
      reports: [{ specification: "注文確定", verdict: "not_satisfied" }],
    });
  });

  it("keeps the exit status --strict decides", async () => {
    const result = await run(["check", fixture("test/fixtures/rules.ts"), "--json", "--strict"]);

    expect(result.exitCode).toBe(1);
  });
  async function documentFor(path: string) {
    const result = await run(["check", fixture(path), "--json"]);
    return JSON.parse(stdoutOf(result)) as {
      readonly sources: readonly { readonly id: string; readonly name: string }[];
      readonly reports: readonly Readonly<Record<string, unknown>>[];
    };
  }

  it("keeps to the published schema", async () => {
    const schema = JSON.parse(
      readFileSync(resolve(repoRoot, "schema/report.schema.json"), "utf8"),
    ) as Parameters<typeof validate>[0];
    const documents = [];
    for (const path of [
      "test/fixtures/rules.ts",
      "test/fixtures/classes.ts",
      "test/fixtures/borders.ts",
      "test/fixtures/beside.ts",
      "test/fixtures/gap-coverage.ts",
      "test/fixtures/infeasible-way.ts",
      "test/fixtures/ensures-readings.ts",
      "test/fixtures/composition.ts",
      "examples/cart-checkout/注文確定.spec.ts",
    ]) {
      documents.push(await documentFor(path));
    }

    expect(documents.flatMap(document => validate(schema, document))).toStrictEqual([]);
  }, 30_000);

  it("names the source each report is about", async () => {
    const document = await documentFor("test/fixtures/rules.ts");

    expect({
      sources: document.sources,
      source: document.reports.map(report => report.source),
    }).toStrictEqual({
      sources: [{ id: fixture("test/fixtures/rules.ts"), name: fixture("test/fixtures/rules.ts") }],
      source: [fixture("test/fixtures/rules.ts")],
    });
  });

  it("says what weakened a measure it could not finish", async () => {
    const document = await documentFor("test/fixtures/classes.ts");
    const measures = document.reports[0]!.measures as Readonly<Record<string, unknown>>;

    expect(measures.arms).toStrictEqual({
      status: "unavailable",
      reason: "not measured",
      notRead: ["確定する"],
      weakening: [{ kind: "decision not read", subject: "確定する" }],
    });
  });

  it("gives every obligation an identity of its own", async () => {
    const document = await documentFor("test/fixtures/rules.ts");
    const report = document.reports[0]! as {
      readonly borders: readonly { readonly points: readonly { readonly obligationId: string }[] }[];
      readonly measures: {
        readonly arms: { readonly arms: readonly { readonly obligationId: string }[] };
        readonly rules: { readonly rules: readonly { readonly obligationId: string }[] };
      };
    };
    const ids = [
      ...report.borders.flatMap(border => border.points.map(point => point.obligationId)),
      ...report.measures.arms.arms.map(arm => arm.obligationId),
      ...report.measures.rules.rules.map(rule => rule.obligationId),
    ];

    expect(new Set(ids).size).toBe(ids.length);
  });
});

describe("selecting one behavior", () => {
  it("checks only the behavior with the declared name", async () => {
    const result = await run(["check", fixture("test/fixtures/gap-coverage.ts"), "--behavior", "unreferenced", "--json"]);
    expect(result.exitCode).toBe(0);
    const document = JSON.parse(stdoutOf(result));
    expect(document.reports.map((report: { behavior: string }) => report.behavior)).toStrictEqual(["unreferenced"]);
  });

  it("generates only the selected behavior", async () => {
    const result = await run(["generate", fixture("test/fixtures/gap-coverage.ts"), "--behavior", "unreferenced"]);
    expect(result.exitCode).toBe(0);
    expect(stdoutOf(result)).toContain("c.examples(unreferencedBehavior,");
    expect(stdoutOf(result)).not.toContain("inlineCheck");
  });

  it.each(["check", "generate"])("%s refuses an unknown name and lists available names", async command => {
    const result = await run([command, fixture("test/fixtures/gap-coverage.ts"), "--behavior", "unreferencedBehavior"]);
    expect(result.exitCode).toBe(1);
    expect(result.error?.message).toContain("unreferencedBehavior");
    expect(result.error?.message).toContain("inline check, unreferenced");
    expect(stdoutOf(result)).toBe("");
  });
});

describe("chisel run", () => {
  it("decodes JSON and prints encoded results and effects for the sole implementation", async () => {
    const result = await run(["run", fixture("test/fixtures/run.ts"), "--input", JSON.stringify({ type: "request", amount: "9007199254740993.25", date: "2026-10-03" })]);
    expect(result.exitCode).toBe(0);
    expect(JSON.parse(stdoutOf(result))).toStrictEqual({
      result: { type: "invoice", amount: "9007199254740993.25", date: "2026-10-03" },
      effects: [{ type: "issued", date: "2026-10-03" }],
    });
  });

  it("runs a composition and passes through a departing case", async () => {
    const result = await run(["run", fixture("test/fixtures/composition.ts"), "--behavior", "見積もる", "--input", JSON.stringify({ 状態: "申込", 数量: 0 })]);
    expect(result.exitCode).toBe(0);
    expect(JSON.parse(stdoutOf(result))).toStrictEqual({ result: { 結果: "無効", 理由: "数量なし" }, effects: [] });
  });

  it("refuses a selected declaration with no implementation", async () => {
    const result = await run(["run", fixture("test/fixtures/run.ts"), "--behavior", "unimplemented", "--input", "{}"]);
    expect(result.exitCode).toBe(1);
    expect(result.error?.message).toContain("No implementation can run");
  });

  it.each([
    ["{", "valid JSON"],
    [JSON.stringify({ type: "request", amount: 10, date: "2026-10-03" }), "$.amount"],
    [JSON.stringify({ type: "request", amount: "1", date: "wrong" }), "$.date"],
    [JSON.stringify({ type: "request", amount: "1", date: "2026-10-03", extra: true }), "$.extra"],
  ])("refuses invalid input: %s", async (input, message) => {
    const result = await run(["run", fixture("test/fixtures/run.ts"), "--input", input]);
    expect(result.exitCode).toBe(1);
    expect(result.error?.message).toContain(message);
    expect(stdoutOf(result)).toBe("");
  });

  it("requires input JSON", async () => {
    const result = await run(["run", fixture("test/fixtures/run.ts")]);
    expect(result.exitCode).toBe(2);
  });

  it("refuses external implementations with their reason", async () => {
    const result = await run(["run", fixture("test/fixtures/external.ts"), "--input", JSON.stringify({ 種別: "商品", 商品ID: "A" })]);
    expect(result.exitCode).toBe(1);
    expect(result.error?.message).toContain("outside Chisel");
  });
});

it("runs an exported implementation even when its behavior is not exported separately", async () => {
  const result = await run(["run", fixture("test/fixtures/run-implementation-only.ts"), "--input", JSON.stringify({ type: "request", amount: "1.25", date: "2026-10-03" })]);
  expect(result.exitCode).toBe(0);
  expect(JSON.parse(stdoutOf(result)).result.amount).toBe("1.25");
});

it("refuses ambiguous execution and selects it by behavior name", async () => {
  const args = ["run", fixture("test/fixtures/run-ambiguous.ts"), "--input", JSON.stringify({ type: "request", amount: "1.25", date: "2026-10-03" })];
  const ambiguous = await run(args);
  expect(ambiguous.exitCode).toBe(1);
  expect(ambiguous.error?.message).toContain("Cannot choose a single implementation");
  expect((await run([...args, "--behavior", "invoice"])).exitCode).toBe(0);
});

it("refuses a CLI run that needs injected dependencies", async () => {
  const result = await run(["run", fixture("test/fixtures/run-dependency.ts"), "--input", '{"type":"query"}']);
  expect(result.exitCode).toBe(1);
  expect(result.error?.message).toContain("has dependencies");
  expect(stdoutOf(result)).toBe("");
});

describe("static guarantees", () => {
  it("accepts a fully inspected implementation in strict mode", async () => {
    const result = await run(["check", fixture("examples/verified.spec.ts"), "--strict"]);
    expect(result.exitCode).toBe(0);
    expect(stdoutOf(result)).toContain("constructions        verified");
  });
  it("provides a build gate for universal construction proofs", async () => {
    const result = await run(["verify", fixture("examples/verified.spec.ts"), "--json"]);
    expect(result.exitCode).toBe(0);
    expect(JSON.parse(stdoutOf(result))[0].status).toBe("verified");
  });
  it("rejects an opaque implementation with an editor-readable diagnostic", async () => {
    const result = await run(["verify", fixture("test/fixtures/run-implementation-only.ts")]);
    expect(result.exitCode).toBe(1);
    expect(stdoutOf(result)).toContain(": error CHISEL001:");
  });
});

describe("chisel equivalent", () => {
  const spec = fixture("examples/equivalent.spec.ts");
  const lean = process.env.CHISEL_LEAN ?? "lean";
  const hasLean = spawnSync(lean, ["--version"]).status === 0;
  const withLean = hasLean ? it : it.skip;

  it("refutes two models that differ with an input chisel ran, without asking Lean", async () => {
    const result = await run(["equivalent", spec, "--left", "maximum", "--right", "slipped", "--lean", "/nonexistent/lean", "--json"]);
    expect(result.exitCode).toBe(1);
    expect(JSON.parse(stdoutOf(result))).toMatchObject([{ case: "request", result: { status: "refuted", engine: "chisel", input: { a: 0, b: 7 } } }]);
  });

  it("is undetermined, and fails, where there is no lean to ask", async () => {
    const result = await run(["equivalent", spec, "--left", "maximum", "--right", "swapped", "--lean", "/nonexistent/lean"]);
    expect(result.exitCode).toBe(1);
    expect(stdoutOf(result)).toMatch(/error CHISEL002: maximum\/swapped\/request: undetermined: no lean executable was found/);
  });

  it("names an export that is not an implementation", async () => {
    const result = await run(["equivalent", spec, "--left", "maximum", "--right", "nothing"]);
    expect(result.exitCode).toBe(1);
    expect(String(result.error)).toContain("exports no implementation named nothing");
  });

  it("requires both implementations", async () => {
    expect((await run(["equivalent", spec, "--left", "maximum"])).exitCode).toBe(2);
  });

  withLean("proves two spellings equal and exits 0", async () => {
    const result = await run(["equivalent", spec, "--left", "maximum", "--right", "swapped", "--lean", lean, "--json"]);
    expect(result.exitCode).toBe(0);
    expect(JSON.parse(stdoutOf(result))).toMatchObject([{ case: "request", result: { status: "proved", engine: "lean", signedZero: "not told apart" } }]);
  }, 60_000);
});

describe("chisel prove-machine --backend lean", () => {
  const spec = fixture("examples/open-machine.spec.ts");
  const lean = process.env.CHISEL_LEAN ?? "lean";
  const withLean = spawnSync(lean, ["--version"]).status === 0 ? it : it.skip;

  it("fails with undetermined, and says why, where there is no lean to ask", async () => {
    const result = await run(["prove-machine", spec, "--backend", "lean", "--lean", "/nonexistent/lean"]);
    expect(result.exitCode).toBe(1);
    expect(stdoutOf(result)).toMatch(/open counter: undetermined\n.*no lean executable was found/);
    for (const name of ["initial", "state contract", "emitted commands", "nonnegative"]) expect(stdoutOf(result)).toMatch(new RegExp(`  ${name}: undetermined — .*no lean executable was found`));
  });

  withLean("proves the open machine for every integer and exits 0", async () => {
    const result = await run(["prove-machine", spec, "--backend", "lean", "--lean", lean, "--json"]);
    expect(result.exitCode).toBe(0);
    expect(JSON.parse(stdoutOf(result))).toMatchObject([{ name: "open counter", backend: "lean", status: "proved", obligations: expect.arrayContaining([expect.objectContaining({ name: "initial", status: "proved" })]) }]);
  }, 60_000);

  it("prints the counterexample to induction of an invariant that is not inductive", async () => {
    const file = fixture("examples/non-inductive-machine.spec.ts");
    const text = await run(["prove-machine", file, "--backend", "lean", "--lean", "/nonexistent/lean"]);
    expect(text.exitCode).toBe(1);
    expect(stdoutOf(text)).toMatch(/counterexample to induction: state 1, command false → 3 breaks never three \(state not reached\)/);
  }, 15_000);

  it("reports the counterexample to induction as JSON without Lean", async () => {
    const file = fixture("examples/non-inductive-machine.spec.ts");
    const json = await run(["prove-machine", file, "--backend", "lean", "--lean", "/nonexistent/lean", "--json"]);
    expect(json.exitCode).toBe(1);
    expect(JSON.parse(stdoutOf(json))).toMatchObject([{ status: "undetermined", induction: { invariant: "never three", state: 1, next: 3, reached: false } }]);
  }, 15_000);

  it("prints the counterexample to induction with the default backend, which asks the prover nothing", async () => {
    const file = fixture("examples/non-inductive-machine.spec.ts");
    const text = await run(["prove-machine", file]);
    expect(text.exitCode).toBe(1);
    expect(stdoutOf(text)).toMatch(/counterexample to induction: state 1, command false → 3 breaks never three \(state not reached\)/);
    expect(stdoutOf(text)).not.toContain("Invalid string length");
  }, 15_000);

  it("rejects a backend it does not have", async () => {
    expect((await run(["prove-machine", spec, "--backend", "coq"])).exitCode).toBe(2);
  });
});

describe("a machine written with functions of values", () => {
  const order = fixture("test/fixtures/plain-order.spec.ts"), stock = fixture("test/fixtures/plain-stock.spec.ts");

  it("is read as terms by the commands that need them, a helper that names no entry of chisel included", { timeout: 60_000 }, async () => {
    const checked = await run(["model-check", order]), held = await run(["model-check", order, "--engine", "tla", "--json"]), module = await run(["tla", order]);
    expect(stdoutOf(checked)).toContain("plain-order: held");
    expect(held.exitCode, held.error?.message).toBe(0);
    expect(JSON.parse(stdoutOf(held))).toMatchObject([{ name: "plain-order", status: "held", readAssumes: [], reached: [{ name: "shipped", status: "reached" }] }]);
    expect(stdoutOf(module)).toContain("LET RECURSIVE");
  });

  it("says what was assumed where the functions throw", { timeout: 60_000 }, async () => {
    const text = await run(["model-check", stock, "--engine", "tla"]), json = await run(["model-check", stock, "--engine", "tla", "--json"]);
    expect(text.exitCode, stdoutOf(text)).toBe(0);
    expect(stdoutOf(text)).toContain("read from its functions, which throw an error where one of these fails:");
    expect(stdoutOf(text)).toContain("    atMostThree: `for (const box of boxes) {` does not throw");
    expect(JSON.parse(stdoutOf(json))[0].readAssumes).toContainEqual({ in: "atMostThree", condition: "`for (const box of boxes) {` does not throw" });
  });

  it("changes its source one place at a time with --mutate, each named by its file and line", { timeout: 60_000 }, async () => {
    const result = await run(["model-check", order, "--mutate", "--json"]), [{ mutants }] = JSON.parse(stdoutOf(result)) as [{ mutants: { description: string; status: string }[] }];
    const described = mutants.map(mutant => mutant.description);
    expect(described.some(text => /^test\/fixtures\/plain-order\.spec\.ts:19: /.test(text))).toBe(true);
    expect(described.some(text => /^test\/fixtures\/plain-order\.helper\.ts:2: /.test(text))).toBe(true);
    expect(new Set(described).size).toBe(described.length);
    expect(mutants.some(mutant => mutant.status === "killed")).toBe(true);
    expect(stdoutOf(await run(["explain", order, "--mutate"]))).toMatch(/plain-order\.spec\.ts:\d+/);
  });

  it("is proved as terms, or said not to be", { timeout: 60_000 }, async () => {
    const [proved] = JSON.parse(stdoutOf(await run(["prove-machine", stock, "--json"]))) as [{ name: string; status: string; readAssumes: unknown[] }];
    expect(proved.name).toBe("plain-stock");
    expect(["proved", "undetermined"]).toContain(proved.status);
    expect(proved.readAssumes.length).toBeGreaterThan(0);
  });

  it("reads only the laws it was asked for, and says what it assumed in the JSON of explain", { timeout: 60_000 }, async () => {
    const directory = await mkdtemp(join(repoRoot, "test", "fixtures", "plain-"));
    try {
      const file = join(directory, "laws.spec.ts");
      await writeFile(file, `import * as c from "../../../src/index.js";
import { machine, specify } from "../../../src/plain.js";
const half = (n: number) => { if (n === 2) throw new Error("never"); return n; };
export const laws = specify(machine("laws", { state: c.object({ n: c.int().min(0).max(2) }), command: c.variants("type", { go: c.object({}) }), initial: [{ n: 0 }],
  update: state => ({ state: { n: half(state.n) === 0 ? 1 : 0 } }),
}), { invariants: { read: state => state.n < 2, unread: state => !/2/.test(JSON.stringify(state)) } });
`);
      expect((await run(["model-check", file, "--engine", "tla"])).error?.message).toMatch(/laws\.spec\.ts:6: /);
      const only = await run(["model-check", file, "--engine", "tla", "--only", "read", "--json"]), except = await run(["model-check", file, "--mutate", "--except", "unread", "--json"]);
      expect(JSON.parse(stdoutOf(only))).toMatchObject([{ status: "held", readAssumes: [{ in: "update" }] }]);
      // A change that only adds a throw is not called equivalent.
      const [{ mutants }] = JSON.parse(stdoutOf(except)) as [{ mutants: { description: string; status: string; reason?: string }[] }];
      expect(mutants.find(mutant => mutant.description.includes(":3: 2 becomes 3"))?.status).not.toBe("equivalent");
      expect(mutants.find(mutant => mutant.description.includes(":3: === becomes !=="))).toMatchObject({ status: "undetermined", reason: expect.stringContaining("may stop with an error") as string });
      await writeFile(file, (await readFile(file, "utf8")).replace(", unread: state => !/2/.test(JSON.stringify(state))", ""));
      expect(JSON.parse(stdoutOf(await run(["explain", file, "--mutate", "--json"])))).toMatchObject([{ machine: "laws", readAssumes: [{ in: "update" }] }]);
    } finally { await rm(directory, { recursive: true }); }
  });

  it("names the place no term says", { timeout: 60_000 }, async () => {
    const directory = await mkdtemp(join(repoRoot, "test", "fixtures", "plain-"));
    try {
      const file = join(directory, "text.spec.ts");
      await writeFile(file, `import * as c from "../../../src/index.js";
import { machine, specify } from "../../../src/plain.js";
export const text = specify(machine("text", { state: c.object({ on: c.boolean() }), command: c.variants("type", { go: c.object({}) }), initial: [{ on: false }],
  update: state => ({ state: { on: /t/.test(JSON.stringify(state)) } }),
}), {});
`);
      const refused = await run(["model-check", file, "--engine", "tla"]);
      expect(refused.exitCode).toBe(1);
      expect(refused.error?.message).toMatch(/text\.spec\.ts:4: /);
      expect((await run(["model-check", file])).exitCode).toBe(0);
    } finally { await rm(directory, { recursive: true }); }
  });
});
