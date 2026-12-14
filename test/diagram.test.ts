import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { describe, expect, it } from "vitest";
import { iterationsOf } from "../src/model.js";
import { deepestBoxes, dotCommentLines, dotPadded, dotWrapped } from "../src/diagram.js";
import { dotStyle } from "../src/diagram-dot-style.js";
import { dotAvailable, labelProblems } from "./support/dot-layout.js";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { orderMachine } from "../examples/order-machine.js";
import { orderSpecification } from "../examples/order-machine.spec.js";

type Order = typeof orderMachine.initial[number];

const byPhase = (state: Order) => state.phase;

// A label is broken into lines of at most the label width, each padded with a space, so a sentence is looked for with those breaks taken out.
const readable = (text: string): string => text.replace(/ *\\[nl] */g, " ");
const legendIds = (legend: string): string[] => [...legend.matchAll(/^ {8}(legend\w+)A \[label="A"/gm)].map(match => match[1]!);

function jobMachine() {
  const State = c.object({ label: c.enum(["none", "done"] as const) });
  const Command = c.variants("type", { run: c.object({}) });
  return c.machine("job", {
    state: State, command: Command, initial: [{ label: "none" }],
    update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
      run: () => ({ effects: [c.effect("script", { label: "done" as const }, { failure: state })] }),
    } as never),
  });
}

describe("dotCommentLines", () => {
  it("splits a comment longer than the width into comment lines, since dot refuses a line of tens of thousands of characters", () => {
    const lines = dotCommentLines("guard s0 --> s1: " + "a ".repeat(3000), 2000);
    expect(lines.length).toBeGreaterThan(1);
    for (const line of lines) {
      expect(line.startsWith("    // ")).toBe(true);
      expect(line.length).toBeLessThanOrEqual(2000 + 7);
    }
    expect(lines.map(line => line.slice(7)).join("")).toBe("guard s0 --> s1: " + "a ".repeat(3000));
    expect(dotCommentLines("guard s0 --> s1: advance", 2000)).toStrictEqual(["    // guard s0 --> s1: advance"]);
  });
});

describe("dotWrapped", () => {
  it("breaks a label at spaces into lines of at most the width, joined by a dot line break, indenting the lines after the first", () => {
    const text = "advance [how many migrations are already applied = 1 and migration 2 ships a script = false]";
    const wrapped = dotWrapped(text, 30, "");
    expect(wrapped.split("\\n").every(line => line.length <= 30)).toBe(true);
    expect(wrapped.split("\\n").join(" ")).toBe(text);
    expect(dotWrapped("short", 30, "")).toBe("short");
    const indented = dotWrapped("a ".repeat(40).trim(), 20, "  ");
    expect(indented.split("\\n").slice(1).every(line => line.startsWith("  "))).toBe(true);
  });

  it("never breaks inside a mark such as (effect failed)", () => {
    const wrapped = dotWrapped("preFailed, rollbackMigration failed (effect failed)", 30, "", ["(effect failed)"]);
    expect(wrapped).toContain("(effect failed)");
  });
});

function phasesMachine() {
  const State = c.object({ phase: c.enum(["first", "middle", "last"] as const) });
  const Command = c.variants("type", { next: c.object({}) });
  return c.machine("phases", {
    state: State, command: Command, initial: [{ phase: "first" }],
    update: (state: any) => ({ state: { phase: c.choose<"first" | "middle" | "last">(state.phase.$eq("first"), "middle", c.choose<"first" | "middle" | "last">(state.phase.$eq("middle"), "last", state.phase)) }, commands: [] }),
  } as never) as never;
}

function stagesMachine() {
  const State = c.object({ phase: c.enum(["a", "b", "broken"] as const) });
  const Command = c.variants("type", { next: c.object({}) });
  return c.machine("stages", {
    state: State, command: Command, initial: [{ phase: "a" }],
    update: (_state, command) => c.matchValue<typeof Command, never>(Command, command, {
      next: () => ({ effects: [c.effect("script", { phase: "b" as const }, { failure: { phase: "broken" as const } })] }),
    } as never),
  });
}

describe("diagramMachine DOT theme", () => {
  const drawn = (options: v.DiagramOptions<any>, specification: v.MachineSpecification<any, any> = orderSpecification) => {
    const diagram = v.diagramMachine(specification, { view: byPhase, ...options });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    return diagram;
  };
  const phased = (options: v.DiagramOptions<any> = {}) => drawn({ view: (state: { phase: string }) => state.phase, ...options }, v.specifyMachine(phasesMachine(), {}) as never);
  const lineOf = (text: string, id: string): string => text.split("\n").find(line => new RegExp(`^\\s*${id} \\[`).test(line))!;
  const fillOf = (line: string): string => /fillcolor="([^"]+)"/.exec(line)![1]!;

  it("colours a box by what the model says of it: where the machine starts, a state it passes through, and an end with no command leaving it", () => {
    const text = phased().text;
    const [first, middle, last] = ["s0", "s1", "s2"].map(id => lineOf(text, id));
    expect(first).toContain('label="first"');
    expect(fillOf(first!)).toBe(dotStyle.roles.initial.fill.join(":"));
    expect(fillOf(middle!)).toBe(dotStyle.roles.middle.fill.join(":"));
    expect(fillOf(last!)).toBe(dotStyle.roles.terminal.fill.join(":"));
    expect(first).toContain(`color="${dotStyle.roles.initial.border}"`);
    expect(last).toContain(`color="${dotStyle.roles.terminal.border}"`);
  });

  it("treats a box that only loops back to itself as an end, since no command moves the machine out of it", () => {
    const text = drawn({ showRefusals: true }).text;
    expect(fillOf(lineOf(text, "s0"))).toBe(dotStyle.roles.initial.fill.join(":"));
    expect(fillOf(lineOf(text, "s1"))).toBe(dotStyle.roles.terminal.fill.join(":"));
  });

  it("paints a box that breaks a law red whatever else it is", () => {
    const broken = v.specifyMachine(orderMachine, { invariants: [c.invariant<Order>("never issued", state => state.phase.$ne("issued"))] });
    const text = drawn({}, broken).text;
    const issued = lineOf(text, "s1");
    expect(fillOf(issued)).toBe(dotStyle.roles.violated.fill.join(":"));
    expect(issued).toContain(`color="${dotStyle.roles.violated.border}"`);
    expect(issued).toContain(`fontcolor="${dotStyle.roles.violated.text}"`);
  });

  it("draws a box the machine is also left in when a write fails with a dashed outline and keeps the colour of its role (here a box a command still leaves), and the arrow that leads there red", () => {
    const text = drawn({ view: (state: { phase: string }) => state.phase }, v.specifyMachine(stagesMachine(), {}) as never).text;
    const broken = lineOf(text, "s2");
    expect(broken).toContain('label="broken"');
    expect(broken).toContain('style="rounded,filled,dashed"');
    expect(fillOf(broken)).toBe(dotStyle.roles.middle.fill.join(":"));
    const failedArrow = text.split("\n").find(line => /^\s*s0 -> s2 /.test(line))!;
    expect(failedArrow).toContain(`color="${dotStyle.failed.line}"`);
  });

  it("starts the arrow from a dot in the colour of the initial box and writes every font as a list of monospaced fonts, the slab-footed one first, that ends in the generic monospace", () => {
    const text = phased().text;
    expect(lineOf(text, "start")).toContain(`fillcolor="${dotStyle.roles.initial.border}"`);
    expect(dotStyle.font).toBe("IBM Plex Mono, JetBrains Mono, SF Mono, Menlo, monospace");
    expect(text).toContain(`fontname="${dotStyle.font}"`);
    expect(text).toContain(`bgcolor="#ffffff"`);
    expect(text).not.toMatch(/fontname="(?!IBM Plex Mono, )/);
  });

  it("keeps every line of a label off the line it is drawn beside with a space on each side, since Graphviz has no padding for an edge label", () => {
    const text = drawn({ showRefusals: true }).text;
    const arrow = text.split("\n").find(line => /^\s*s0 -> s1 /.test(line))!;
    expect(arrow).toContain('label=" submit "');
    const loop = text.split("\n").find(line => /^\s*s0 -> s0 /.test(line))!;
    const lines = /label="([^"]*)"/.exec(loop)![1]!.split("\\l").filter(line => line !== "");
    expect(lines.length).toBeGreaterThan(1);
    for (const line of lines) expect(line.startsWith(" ")).toBe(true);
  });

  it("puts a loop on the east side of its box, one command to a line with the lines after the first indented", () => {
    const text = drawn({ showRefusals: true }).text;
    const loop = text.split("\n").find(line => /^\s*s0 -> s0 /.test(line))!;
    expect(loop).toContain("tailport=e");
    expect(loop).toContain("headport=e");
    expect(loop).toContain("\\l");
    expect(text).toMatch(/nodesep=1\.[0-9]/);
  });

  it("puts the loop of a box in the deepest rank below it, where nothing else comes in or leaves", () => {
    const text = drawn({ showRefusals: true }).text;
    const loop = text.split("\n").find(line => /^\s*s1 -> s1 /.test(line))!;
    expect(loop).toContain("tailport=s");
    expect(loop).toContain("headport=s");
  });

  it("draws the standalone legend as a key of samples in the same colours, one row for each colour the figure uses", () => {
    const legend = phased({ legend: "only" }).text;
    expect(legend.startsWith("digraph legend {")).toBe(true);
    expect(legend).toContain("rankdir=TB");
    expect(legend).toContain(`fontname="${dotStyle.font}"`);
    expect(fillOf(lineOf(legend, "legendBoxA"))).toBe(dotStyle.roles.middle.fill.join(":"));
    expect(fillOf(lineOf(legend, "legendInitialA"))).toBe(dotStyle.roles.initial.fill.join(":"));
    expect(fillOf(lineOf(legend, "legendTerminalA"))).toBe(dotStyle.roles.terminal.fill.join(":"));
    expect(legend).toContain(v.legendWords.initial.slice(0, 30));
    expect(legend).toContain(v.legendWords.terminal.slice(0, 30));
    expect(legend).toMatch(/legendArrowA -> legendArrowB \[label="command"/);
  });

  it("draws the legend of a figure with loops with the loop sample in the loop colour, and a row for the colour a violated box has", () => {
    const broken = v.specifyMachine(orderMachine, { invariants: [c.invariant<Order>("never issued", state => state.phase.$ne("issued"))] });
    const legend = drawn({ legend: "only", showRefusals: true }, broken).text;
    expect(legend).toMatch(/legendLoopA -> legendLoopA \[label=" command "/);
    expect(legend).toContain(`color="${dotStyle.loop.line}"`);
    expect(fillOf(lineOf(legend, "legendViolatedA"))).toBe(dotStyle.roles.violated.fill.join(":"));
  });

  it("leaves out the row of a colour the figure does not use", () => {
    const legend = drawn({ legend: "only" }, v.specifyMachine(jobMachine(), {}) as never).text;
    expect(legend).not.toContain("legendViolatedA");
    const plain = phased({ legend: "only" }).text;
    expect(plain).not.toContain("legendViolatedA");
    expect(plain).not.toContain("legendStoppedA");
  });
});

describe("dotPadded", () => {
  it("puts a space on each side of every line, whichever line break ends it", () => {
    expect(dotPadded("one\\ntwo")).toBe(" one \\n two ");
    expect(dotPadded("one\\l  two\\l")).toBe(" one \\l   two \\l");
  });

  it("keeps a doubled backslash, which writes one in the label, apart from the line break it may precede", () => {
    expect(dotPadded("C:\\\\new")).toBe(" C:\\\\new ");
    expect(dotPadded("C:\\\\logs")).toBe(" C:\\\\logs ");
    expect(dotPadded("C:\\\\temp")).toBe(" C:\\\\temp ");
  });

  it("still breaks at a line break written after a doubled backslash", () => {
    expect(dotPadded("a\\\\\\nb")).toBe(" a\\\\ \\n b ");
  });
});

describe("a double quote in a DOT label", () => {
  // What a reader sees: the escapes of a DOT string undone and the line breaks taken out.
  const shown = (label: string): string => label.replace(/\\(.)/g, (_, next: string) => (next === "n" || next === "l" ? " " : next)).replace(/\s+/g, " ");

  it("is written as it is in the condition, so an arrow's label and its // guard line say the same", () => {
    const diagram = v.diagramMachine(orderSpecification, { legend: "none" });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    const guards = [...diagram.text.matchAll(/^ {4}\/\/ guard (s\d+) --> (s\d+): (.*)$/gm)];
    expect(guards.length).toBeGreaterThan(0);
    for (const [, from, to, condition] of guards) {
      const labels = [...diagram.text.matchAll(new RegExp(`^ {4}${from} -> ${to} \\[label="((?:[^"\\\\]|\\\\.)*)"`, "gm"))].map(match => shown(match[1]!));
      expect(labels.some(label => label.includes(condition!.replace(/\s+/g, " ").trim()))).toBe(true);
    }
    expect(diagram.text).toContain('\\"issued\\"');
    expect(diagram.text).not.toMatch(/phase == 'issued'/);
  });

  it("gives a row of the standalone legend the height of the lines its escaped text wraps into", () => {
    const quoted = Array.from({ length: 30 }, (_, at) => `"field${at}"`).join(" ");
    const diagram = v.diagramMachine(v.specifyMachine(scriptMachine(), {}), { view: (state: { step: string }) => state.step, legend: "only", legendText: { guards: quoted } });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    const row = diagram.text.match(/legendGuardM \[[^\n]*height=([\d.]+)[^\n]*label="((?:[^"\\]|\\.)*)"/);
    expect(row).not.toBeNull();
    const lines = row![2]!.split("\\l").filter(line => line !== "").length;
    expect(Number(row![1])).toBeGreaterThanOrEqual(lines * 0.27 - 0.01);
  });

  it.skipIf(!dotAvailable)("goes through dot -Tsvg, beside a backslash in a command name", () => {
    const State = c.object({ step: c.enum(["start", "done"] as const) });
    const Command = c.variants("type", { 'C:\\new "x"': c.object({}) });
    const machine = c.machine("quoted", {
      state: State, command: Command, initial: [{ step: "start" }],
      update: (_state, command) => c.matchValue<typeof Command, never>(Command, command, {
        'C:\\new "x"': () => ({ state: { step: "done" as const } }),
      } as never),
    });
    const diagram = v.diagramMachine(v.specifyMachine(machine, {}), { legend: "inline", legendText: { guards: 'say "hi" \\ there' } });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    const run = spawnSync("dot", ["-Tsvg"], { input: diagram.text, encoding: "utf8" });
    expect(run.status).toBe(0);
    expect(run.stdout).toContain('C:\\new &quot;x&quot;');
  });
});

describe("deepestBoxes", () => {
  const arrows = (...pairs: [number, number][]) => pairs.map(([from, to]) => ({ from, to }));

  it("is the boxes in the last rank, ranked by the longest way from a start", () => {
    expect([...deepestBoxes(3, arrows([0, 1], [1, 2]), [0])]).toStrictEqual([2]);
    expect([...deepestBoxes(3, arrows([0, 1], [0, 2], [1, 2]), [0])]).toStrictEqual([2]);
  });

  it("ignores an arrow back to a box on the way to it, which Graphviz draws against the flow", () => {
    expect([...deepestBoxes(3, arrows([0, 1], [0, 2], [1, 2], [2, 1]), [0])]).toStrictEqual([2]);
  });

  it("names every box of the last rank", () => {
    expect([...deepestBoxes(3, arrows([0, 1], [0, 2]), [0])].sort()).toStrictEqual([1, 2]);
  });

  it("is empty where every box is in one rank, since a loop then has no rank to hang below", () => {
    expect([...deepestBoxes(2, [], [0, 1])]).toStrictEqual([]);
  });
});

describe.skipIf(!dotAvailable)("diagramMachine DOT layout", () => {
  const specifications: [string, v.MachineSpecification<any, any>, v.DiagramOptions<any>][] = [
    ["a machine with loops", orderSpecification, { view: byPhase, showRefusals: true }],
    ["a chain of phases", v.specifyMachine(phasesMachine(), {}) as never, { view: (state: { phase: string }) => state.phase }],
    ["a machine whose write can fail", v.specifyMachine(stagesMachine(), {}) as never, { view: (state: { phase: string }) => state.phase }],
    ["a machine without a view", orderSpecification, { showRefusals: true }],
  ];

  for (const [name, specification, options] of specifications) {
    it(`draws no label struck by an arrow or laid over a box or another label (${name})`, () => {
      const diagram = v.diagramMachine(specification, { ...options, legend: "none" });
      if (diagram.status !== "drawn") throw new Error("expected drawn");
      expect(labelProblems(diagram.text)).toStrictEqual([]);
    });
  }

  it("draws the standalone legend with no text laid over a box or another text", () => {
    const diagram = v.diagramMachine(orderSpecification, { view: byPhase, legend: "only", showRefusals: true });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(labelProblems(diagram.text)).toStrictEqual([]);
  });
});

describe("diagramMachine", () => {
  it("draws the commands that leave a box where it is as one loop arrow on that box in Graphviz DOT, never as a note box", () => {
    const diagram = v.diagramMachine(orderSpecification, { view: byPhase, showRefusals: true });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text.startsWith("digraph ")).toBe(true);
    expect(diagram.text).toContain('s0 [label="draft", ');
    expect(diagram.text).toContain('s1 [label="issued", ');
    expect(diagram.text).toContain("start -> s0");
    expect(diagram.text).toMatch(/s0 -> s1 \[label=" submit "\]/);
    // receive and the refused allocate both stay in issued: one loop arrow carries both, one command to a line.
    const loops = diagram.text.split("\n").filter(line => /^\s*s1 -> s1 /.test(line));
    expect(loops).toHaveLength(1);
    expect(loops[0]).toMatch(/receive /);
    expect(loops[0]).toMatch(/allocate [^\n]*\(no change\)/);
    expect(loops[0]).toContain("\\l");
    expect(loops[0]).not.toMatch(/\(no change\) \(no change\)/);
    expect(diagram.text).not.toContain("fillcolor=\"#ffc\"");
    expect(diagram.text).not.toContain("%% stays");
  });

  // A legend line is broken into lines of at most the legend width, each after the first indented, so a sentence is looked for with those breaks taken out.
  const unbroken = (text: string): string => text.replace(/\\l( {2})?/g, " ");
  const failingJob = (options: Parameters<typeof v.diagramMachine>[1] = {}) => v.diagramMachine(v.specifyMachine(jobMachine(), {}), { view: (state: { label: string }) => state.label, ...options });
  const neverIssued = () => v.specifyMachine(orderMachine, { invariants: [c.invariant<Order>("never issued", state => state.phase.$ne("issued"))] });

  it("takes the wording of the legend from the caller", () => {
    const diagram = v.diagramMachine(orderSpecification, { view: byPhase, legendText: { plain: "a reachable state", loop: "a loop lists the commands that stay in a box" } });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(unbroken(diagram.text)).toContain("a reachable state");
    expect(unbroken(diagram.text)).toContain("a loop lists the commands that stay in a box");
    expect(unbroken(diagram.text)).not.toContain("a box is a state the machine reaches");
  });

  it("replaces every line of the legend the caller words, whichever the diagram draws", () => {
    const words = { plain: "plain words", fields: "fields words", stopped: "stopped words", violated: "violated words", loop: "loop words", loopsFailed: "failed words" };
    const records = v.diagramMachine(orderSpecification, { legendText: words });
    const failing = failingJob({ legendText: words });
    const broken = v.diagramMachine(neverIssued(), { view: byPhase, legendText: words });
    if (records.status !== "drawn" || failing.status !== "drawn" || broken.status !== "drawn") throw new Error("expected drawn");
    expect(unbroken(records.text)).toContain("fields words");
    expect(unbroken(failing.text)).toContain("stopped words");
    expect(unbroken(failing.text)).toContain("failed words");
    expect(unbroken(failing.text)).toContain("loop words");
    expect(unbroken(broken.text)).toContain("violated words");
    for (const diagram of [records, failing, broken]) expect(unbroken(diagram.text)).toContain("plain words");
  });

  it("writes a command named end note as it is", () => {
    const State = c.object({ label: c.enum(["only"] as const), seen: c.int().min(0).max(1) });
    type Counted = c.Infer<typeof State>;
    const Command = c.variants("type", { "end note": c.object({}) });
    const machine = c.machine("counter", {
      state: State, command: Command, initial: [{ label: "only", seen: 0 }],
      update: (state: any) => ({ state: { label: state.label, seen: c.choose<Counted["seen"]>(state.seen.$eq(0), 1, state.seen) }, commands: [] }),
    } as never) as unknown as v.MachineSpecification<Counted, unknown>["machine"];
    const diagram = v.diagramMachine(v.specifyMachine(machine as never, {}) as never, { view: (state: Counted) => state.label });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text).toContain("end note");
  });

  it("leaves a command that changes nothing out, and draws it with showRefusals", () => {
    const quiet = v.diagramMachine(orderSpecification, { view: byPhase });
    const loud = v.diagramMachine(orderSpecification, { view: byPhase, showRefusals: true });
    if (quiet.status !== "drawn" || loud.status !== "drawn") throw new Error("expected both drawn");
    expect(quiet.text).not.toContain("allocate");
    expect(loud.text).toMatch(/allocate .*\(no change\)/);
  });

  it("draws each state as it is when there is no view and the machine is small", () => {
    const diagram = v.diagramMachine(orderSpecification);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.nodes).toBe(4);
    expect(diagram.text).toContain('label="issued, 2, 1"');
    expect(diagram.text).not.toContain("phase=");
  });

  it("draws one entry in the legend for each mark the diagram uses, and none for a mark it does not", () => {
    const plain = v.diagramMachine(orderSpecification, { view: byPhase });
    if (plain.status !== "drawn") throw new Error("expected drawn");
    expect(plain.text).toContain("subgraph cluster_legend {");
    expect(legendIds(plain.legend)).toStrictEqual(["legendBox", "legendInitial", "legendTerminal", "legendArrow", "legendLoop"]);
    expect(plain.legend).toContain('legendArrowA -> legendArrowB [label="command"]');
    const failing = failingJob();
    if (failing.status !== "drawn") throw new Error("expected drawn");
    expect(legendIds(failing.legend)).toContain("legendLoop");
    expect(legendIds(failing.legend)).toContain("legendStopped");
    expect(unbroken(failing.legend)).toContain("a dashed box is also reached when a write fails and the run stops there");
    expect(failing.legend).toContain('style="rounded,filled,dashed"');
    const broken = v.diagramMachine(neverIssued(), { view: byPhase });
    if (broken.status !== "drawn") throw new Error("expected drawn");
    expect(legendIds(broken.legend)).toContain("legendViolated");
    expect(legendIds(broken.legend)).toContain("legendCounterexample");
    expect(broken.legend).toContain('label="counterexample 1 - command"');
    expect(unbroken(broken.legend)).toContain("a red box breaks a law");
    const bare = v.diagramMachine(orderSpecification, { view: byPhase, legend: false });
    if (bare.status !== "drawn") throw new Error("expected drawn");
    expect(bare.text).not.toContain("legend");
  });

  it("has an entry for the arrow whenever the diagram draws one, and none when it draws none", () => {
    const withArrows = v.diagramMachine(orderSpecification, { view: byPhase });
    if (withArrows.status !== "drawn") throw new Error("expected drawn");
    expect(withArrows.edges).toBeGreaterThan(0);
    expect(legendIds(withArrows.legend)).toContain("legendArrow");
    const noArrow = v.diagramMachine(v.specifyMachine(c.machine("idle", {
      state: c.object({ label: c.enum(["only"] as const) }), command: c.variants("type", { idle: c.object({}) }), initial: [{ label: "only" }],
      update: (state: unknown) => ({ state, commands: [] }),
    } as never) as never, {}) as never, { showRefusals: true });
    if (noArrow.status !== "drawn") throw new Error("expected drawn");
    expect(legendIds(noArrow.legend)).toStrictEqual(["legendBox", "legendInitial", "legendLoop"]);
  });

  it("puts a sample of the condition and of the cut of a condition in the legend, with the meaning beside each, for the guards a diagram draws", () => {
    const guarded = v.diagramMachine(v.specifyMachine(scriptMachine(), {}), { view: (state: { step: string }) => state.step });
    if (guarded.status !== "drawn") throw new Error("expected drawn");
    expect(legendIds(guarded.legend)).toContain("legendGuard");
    expect(legendIds(guarded.legend)).not.toContain("legendCut");
    const cut = v.diagramMachine(v.specifyMachine(longMachine(), {}), { view: (state: { step: string }) => state.step, guardLimit: 40 });
    if (cut.status !== "drawn") throw new Error("expected drawn");
    expect(legendIds(cut.legend)).toContain("legendCut");
    expect(cut.legend).toContain('label="command all of a = b …"');
  });

  describe("the legend as a separate source", () => {
    it("gives the legend as a source of its own, whatever the legend option says, with the same entries the inline legend has", () => {
      for (const legend of [true, false, "inline", "none", "only"] as const) {
        const diagram = v.diagramMachine(orderSpecification, { view: byPhase, legend });
        if (diagram.status !== "drawn") throw new Error("expected drawn");
        expect(diagram.legend.startsWith("digraph legend {")).toBe(true);
        expect(legendIds(diagram.legend)).toStrictEqual(["legendBox", "legendInitial", "legendTerminal", "legendArrow", "legendLoop"]);
      }
    });

    it("leaves the legend out of the figure with `none` and the figure out of the text with `only`", () => {
      const none = v.diagramMachine(orderSpecification, { view: byPhase, legend: "none" });
      const only = v.diagramMachine(orderSpecification, { view: byPhase, legend: "only" });
      const inline = v.diagramMachine(orderSpecification, { view: byPhase, legend: "inline" });
      if (none.status !== "drawn" || only.status !== "drawn" || inline.status !== "drawn") throw new Error("expected drawn");
      expect(none.text).not.toContain("legend");
      const off = v.diagramMachine(orderSpecification, { view: byPhase, legend: false });
      if (off.status !== "drawn") throw new Error("expected drawn");
      expect(none.text).toBe(off.text);
      expect(only.text).toBe(only.legend);
      expect(only.text).not.toContain("s0 [");
      expect(inline.text).toContain("subgraph cluster_legend {");
      expect(inline.text).toBe((v.diagramMachine(orderSpecification, { view: byPhase }) as { text: string }).text);
    });

    it("draws each mark as a sample of the mark itself in a row of its own, the arrow with its command name between two boxes", () => {
      const legend = (v.diagramMachine(orderSpecification, { view: byPhase, legend: "only" }) as { legend: string }).legend;
      expect(legend).toContain('legendArrowA -> legendArrowB [label="command"]');
      expect(legend).toContain(`legendLoopA -> legendLoopA [label=" command ", tailport=e, headport=e, color="${dotStyle.loop.line}"`);
      expect(legend).toMatch(/legendArrowM \[[^\]]*label="running the command/);
    });

    it("puts the dashed box, the red box, the guards and the counterexample steps in the separate legend only where the figure draws them", () => {
      const failing = failingJob({ legend: "only" });
      if (failing.status !== "drawn") throw new Error("expected drawn");
      expect(legendIds(failing.legend)).toContain("legendStopped");
      expect(failing.legend).toMatch(/legendStoppedA \[[^\]]*style="rounded,filled,dashed"/);
      const broken = v.diagramMachine(neverIssued(), { view: byPhase, legend: "only" });
      if (broken.status !== "drawn") throw new Error("expected drawn");
      expect(legendIds(broken.legend)).toContain("legendViolated");
      expect(legendIds(broken.legend)).toContain("legendCounterexample");
      expect(broken.legend).toContain(`legendViolatedA [label="A", group=a, fillcolor="${dotStyle.roles.violated.fill.join(":")}"`);
      const guarded = v.diagramMachine(v.specifyMachine(scriptMachine(), {}), { view: (state: { step: string }) => state.step, legend: "only" });
      if (guarded.status !== "drawn") throw new Error("expected drawn");
      expect(legendIds(guarded.legend)).toContain("legendGuard");
      expect(guarded.legend).toContain('label="command [field = value]"');
    });

    it("words the separate legend with the caller's legendText", () => {
      const legend = (v.diagramMachine(orderSpecification, { view: byPhase, legend: "only", legendText: { plain: "a reachable state", arrow: "running the command moves the machine to the box the arrow points to", loop: "a command that returns to the same box" } }) as { legend: string }).legend;
      expect(unbroken(legend)).toContain("a reachable state");
      expect(unbroken(legend)).toContain("running the command moves the machine to the box the arrow points to");
      expect(unbroken(legend)).toContain("a command that returns to the same box");
      expect(unbroken(legend)).not.toContain("a box is a state");
    });
  });

  it("says in the legend what the values of a box are, with each field's description", () => {
    const diagram = v.diagramMachine(orderSpecification);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(unbroken(diagram.text)).toContain("the values in a box are phase, ordered, received, in that order");
    const one = v.diagramMachine(orderSpecification, { view: state => ({ phase: state.phase }) });
    if (one.status !== "drawn") throw new Error("expected drawn");
    expect(unbroken(one.text)).toContain("the values in a box are phase, in that order");
  });

  it("keeps two states apart whose labels read alike", () => {
    const State = c.object({ step: c.enum(["a", "b"] as const, { labels: { a: "same", b: "same" } }) });
    const Command = c.variants("type", { run: c.object({}) });
    const machine = c.machine("alike", {
      state: State, command: Command, initial: [{ step: "a" }],
      update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
        run: () => ({ state: { step: "b" as const } }),
      } as never),
    });
    const diagram = v.diagramMachine(v.specifyMachine(machine, {}));
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.nodes).toBe(2);
  });

  it("words the value of a state that is itself an enum", () => {
    const Command = c.variants("type", { run: c.object({}) });
    const machine = c.machine("scalar", {
      state: c.enum(["a", "b"] as const, { labels: { a: "first", b: "second" } }), command: Command, initial: ["a"],
      update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
        run: () => ({ state: "b" as const }),
      } as never),
    });
    const diagram = v.diagramMachine(v.specifyMachine(machine, {}));
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text).toContain('s0 [label="first"');
    expect(diagram.text).toContain('s1 [label="second"');
  });

  it("words a value by its enum label and a field by its description", () => {
    const State = c.object({
      step: c.enum(["Start", "Done"] as const, { labels: { Start: "not started", Done: "finished" } }),
      count: c.int().describe("how many ran"),
    });
    const Command = c.variants("type", { run: c.object({}) });
    const machine = c.machine("labelled", {
      state: State, command: Command, initial: [{ step: "Start", count: 0 }],
      update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
        run: () => ({ state: { step: "Done" as const, count: 1 } }),
      } as never),
    });
    const diagram = v.diagramMachine(v.specifyMachine(machine, {}));
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text).toContain('s0 [label="not started, 0"');
    expect(diagram.text).toContain('s1 [label="finished, 1"');
    expect(unbroken(diagram.text)).toContain("the values in a box are step, count (how many ran), in that order");
    const folded = v.diagramMachine(v.specifyMachine(machine, {}), { view: state => state.step });
    if (folded.status !== "drawn") throw new Error("expected drawn");
    expect(folded.text).toContain('s0 [label="not started"');
  });

  it("writes a field description into the legend as it is, dollar sequences included", () => {
    const State = c.object({
      step: c.enum(["Start", "Done"] as const, { labels: { Start: "not started", Done: "finished" } }),
      count: c.int().describe("price $&"),
    });
    const Command = c.variants("type", { run: c.object({}) });
    const machine = c.machine("labelled", {
      state: State, command: Command, initial: [{ step: "Start", count: 0 }],
      update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
        run: () => ({ state: { step: "Done" as const, count: 1 } }),
      } as never),
    });
    const diagram = v.diagramMachine(v.specifyMachine(machine, {}));
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(unbroken(diagram.text)).toContain("the values in a box are step, count (price $&), in that order");
  });
  it("refuses above the node limit and names the way out", () => {
    const diagram = v.diagramMachine(orderSpecification, { maxNodes: 3 });
    expect(diagram.status).toBe("refused");
    if (diagram.status !== "refused") return;
    expect(diagram.reason).toContain("4 states");
    expect(diagram.reason).toContain("3");
    expect(diagram.reason).toContain("view");
  });

  it("marks the state that breaks an invariant and the shortest path to it", () => {
    const spec = v.specifyMachine(orderMachine, { invariants: [c.invariant<Order>("never issued", state => state.phase.$ne("issued"))] });
    const diagram = v.diagramMachine(spec, { view: byPhase });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.violations).toStrictEqual(["Invariant never issued failed"]);
    expect(diagram.text).toMatch(new RegExp(`s1 \\[label="issued", fillcolor="${dotStyle.roles.violated.fill.join(":")}"`));
    expect(diagram.text).toContain('s0 -> s1 [label=" counterexample 1 - submit "');
  });

  it("keeps views apart that differ only in characters a label cannot hold", () => {
    const diagram = v.diagramMachine(orderSpecification, { view: state => state.phase === "draft" ? "a;b" : "a,b" });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.nodes).toBe(2);
  });

  it("refuses instead of drawing part of the machine when a limit cuts a command's outcomes", () => {
    const diagram = v.diagramMachine(v.specifyMachine(jobMachine(), {}), { maxOutcomes: 1 });
    expect(diagram.status).toBe("refused");
    if (diagram.status === "refused") expect(diagram.reason).toContain("maxOutcomes");
  });

  it("draws a failed effect as an arrow to a failed state", () => {
    const diagram = v.diagramMachine(v.specifyMachine(jobMachine(), {}), { view: (state: { label: string }) => state.label });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text).toContain('s0 [label="none"');
    expect(diagram.text).toContain('s1 [label="done"');
    expect(diagram.text).toContain('s0 -> s1 [label=" run "');
    expect(diagram.text).toMatch(/s0 -> s0 \[label=" run, script failed \(effect failed\)/);
  });
});

describe("diagramDecision", () => {
  it("draws each choose of a model as a diamond and each result as a box", async () => {
    const { implementation } = await import("../examples/verified.spec.js");
    const diagram = v.diagramDecision(implementation);
    expect(diagram.status).toBe("drawn");
    if (diagram.status !== "drawn") return;
    expect(diagram.text.startsWith("flowchart TD\n")).toBe(true);
    // Two independent chooses give four ways; the second choose is drawn under each outcome of the first.
    expect(diagram.ways).toBe(4);
    expect(diagram.text).toContain('{"$.first == true"}');
    expect(diagram.text).toContain('{"$.second == true"}');
    expect(diagram.text.match(/\{"\$\.second == true"\}/g)).toHaveLength(2);
    expect(diagram.text.match(/\["result=add\(/g)).toHaveLength(4);
    expect(diagram.text).toContain("-->|yes|");
    expect(diagram.text).toContain("-->|no|");
    expect(diagram.text).toContain("add(");
  });

  it("marks a way no row takes with a different style, from what check reports", async () => {
    const { implementation, specification } = await import("../examples/verified.spec.js");
    const report = await c.check(specification);
    if (report.measures.rules.status !== "complete") throw new Error("expected the ways measured");
    const whole = v.diagramDecision(implementation, { coverage: report.measures.rules.rules });
    if (whole.status !== "drawn") throw new Error("expected drawn");
    // Every way of this model has a row, so nothing is marked.
    expect(whole.coverage).toHaveLength(4);
    expect(whole.open).toBe(0);
    expect(whole.text).not.toContain("classDef");
    const [first, ...rest] = report.measures.rules.rules;
    const marked = v.diagramDecision(implementation, { coverage: [{ ...first!, status: "gap" }, ...rest] });
    if (marked.status !== "drawn") throw new Error("expected drawn");
    expect(marked.text).toContain("classDef open");
    expect(marked.text).toMatch(/class n\d+ open/);
    expect(marked.open).toBe(1);
  });

  it("refuses above the node limit", async () => {
    const { implementation } = await import("../examples/verified.spec.js");
    const diagram = v.diagramDecision(implementation, { maxNodes: 3 });
    expect(diagram.status).toBe("refused");
    if (diagram.status === "refused") expect(diagram.reason).toContain("maxNodes");
  });

  it("says which decisions it left out because they are not models", async () => {
    const { countFlags } = await import("../examples/verified.spec.js");
    const guarded = c.implement(countFlags, { cases: { request: c.action("fixed", { run: () => ({ result: 0, effects: [] }) }) } });
    const diagram = v.diagramDecision(guarded);
    expect(diagram.status).toBe("refused");
    if (diagram.status === "refused") expect(diagram.reason).toContain("not a model");
  });

  it("greys out a way no input can take", async () => {
    const { implementation, specification } = await import("../examples/verified.spec.js");
    const report = await c.check(specification);
    if (report.measures.rules.status !== "complete") throw new Error("expected the ways measured");
    const [first, ...rest] = report.measures.rules.rules;
    const diagram = v.diagramDecision(implementation, { coverage: [{ ...first!, status: "no row owed" }, ...rest] });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text).toContain("classDef impossible");
    expect(diagram.text).toMatch(/class n\d+ impossible/);
    expect(diagram.open).toBe(0);
  });

  it("draws a constructed record by its fields", () => {
    const Positive = c.data("Positive", c.object({ n: c.int().min(1) }));
    const behavior = c.behavior("positive", { input: c.variants("kind", { input: c.object({ big: c.boolean() }) }), result: Positive, effects: c.variants("kind", {}) });
    const made = c.implement(behavior, { constructs: [Positive], cases: { input: c.model("make", input => ({ result: c.construct(Positive, { n: c.choose(input.big.$eq(true), 2, 1) }), effects: [] })) } });
    const diagram = v.diagramDecision(made);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.ways).toBe(2);
    expect(diagram.text).toContain('{"$.big == true"}');
    expect(diagram.text).toContain('["result=n=2, effects=[]"]');
    expect(diagram.text).toContain('["result=n=1, effects=[]"]');
  });

  it("draws each independent part as a flow of its own, keyed as check keys its ways", () => {
    const Flags = c.variants("kind", { request: c.object({ a: c.int(), b: c.int() }) });
    const behavior = c.behavior("flags", { input: Flags, result: c.object({ left: c.int(), right: c.int() }), effects: c.variants("kind", {}) });
    const parted = c.implement(behavior, { cases: { request: c.model("flags", input => ({ result: { left: c.choose(input.a.$gt(0), 1, 0), right: c.choose(input.b.$gt(0), 1, 0) }, effects: [] })) } });
    const plain = v.diagramDecision(parted);
    if (plain.status !== "drawn") throw new Error("expected drawn");
    // Two parts of two ways each add up to four boxes, rather than the four combinations multiplying out.
    expect(plain.ways).toBe(4);
    expect(plain.text.match(/subgraph/g)).toHaveLength(2);
    const marked = v.diagramDecision(parted, { coverage: [{ decision: "flags", way: "result.left: $.a > 0 holds → otherwise", status: "gap" }] });
    if (marked.status !== "drawn") throw new Error("expected drawn");
    expect(marked.open).toBe(1);
  });

  it("draws the choices inside a fold's body", () => {
    const Lines = c.variants("kind", { request: c.object({ lines: c.array(c.object({ n: c.int() })) }) });
    const behavior = c.behavior("sum", { input: Lines, result: c.int(), effects: c.variants("kind", {}) });
    const summed = c.implement(behavior, { cases: { request: c.model("sum", input => ({ result: c.fold(c.object({ n: c.int() }), c.int(), input.lines, 0, (total, line) => c.choose(line.n.$gt(0), c.arithmetic("add", total, line.n), total)), effects: [] })) } });
    const diagram = v.diagramDecision(summed);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text).toContain("each of");
    // The way around the walk, as check lists it, and the two outcomes of the body's choice.
    expect(diagram.ways).toBe(3);
    expect(diagram.text).toMatch(/\{"[^"]*> 0"\}/);
  });

  it("names a guard-written case in a note when another case is a model", () => {
    const Two = c.variants("kind", { modelled: c.object({ flag: c.boolean() }), guarded: c.object({}) });
    const behavior = c.behavior("two", { input: Two, result: c.int(), effects: c.variants("kind", {}) });
    const mixed = c.implement(behavior, { cases: {
      modelled: c.model("modelled", input => ({ result: c.choose(input.flag.$eq(true), 1, 0), effects: [] })),
      guarded: c.action("fixed", { run: () => ({ result: 0, effects: [] }) }),
    } });
    const diagram = v.diagramDecision(mixed);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.notes.join("\n")).toContain("guarded: not a model");
  });

  it("leaves an iteration body with no choice out instead of drawing an empty flow", () => {
    const Input = c.variants("kind", { request: c.object({ lines: c.array(c.object({ n: c.int() })), flag: c.boolean() }) });
    const behavior = c.behavior("mixed", { input: Input, result: c.object({ total: c.int(), picked: c.int() }), effects: c.variants("kind", {}) });
    const mixed = c.implement(behavior, { cases: { request: c.model("mixed", input => ({
      result: { total: c.fold(c.object({ n: c.int() }), c.int(), input.lines, 0, (sum, line) => c.arithmetic("add", sum, line.n)), picked: c.choose(input.flag.$eq(true), 1, 0) },
      effects: [],
    })) } });
    const diagram = v.diagramDecision(mixed);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text.match(/subgraph/g)).toHaveLength(1);
    expect(diagram.ways).toBe(2);
  });

  it("draws a compound condition as one step per comparison so each way has its own path", () => {
    const Input = c.variants("kind", { request: c.object({ a: c.boolean(), b: c.boolean() }) });
    const behavior = c.behavior("both", { input: Input, result: c.int(), effects: c.variants("kind", {}) });
    const both = c.implement(behavior, { cases: { request: c.model("both", input => ({ result: c.choose(input.a.$eq(true).$and(input.b.$eq(true)), 1, 0), effects: [] })) } });
    const diagram = v.diagramDecision(both);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.ways).toBe(3);
    expect(diagram.text).toContain('{"$.a == true"}');
    expect(diagram.text).toContain('{"$.b == true"}');
    // The two ways that end in 0 leave different diamonds, so a missing one is told apart.
    expect(diagram.text.match(/\["result=0, effects=\[\]"\]/g)).toHaveLength(2);
  });

  it("draws the answer of a model whose record is bound first", () => {
    const Input = c.variants("kind", { request: c.object({ flag: c.boolean() }) });
    const behavior = c.behavior("bound", { input: Input, result: c.int(), effects: c.variants("kind", {}) });
    const bound = c.implement(behavior, { cases: { request: c.model("bound", input => c.bind(c.object({ n: c.int() }), { n: c.choose(input.flag.$eq(true), 2, 1) }, record => ({ result: record.n, effects: [] })) as never) } });
    const diagram = v.diagramDecision(bound);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    // The bound record is read through the local: each way shows the value its choice gave, not an empty payload.
    expect(diagram.text).toContain('["result=2, effects=[]"]');
    expect(diagram.text).toContain('["result=1, effects=[]"]');
  });

  it("leaves out an iteration body no input reaches", () => {
    const Input = c.variants("kind", { request: c.object({ flag: c.boolean(), lines: c.array(c.object({ n: c.int() })) }) });
    const behavior = c.behavior("unreached", { input: Input, result: c.int(), effects: c.variants("kind", {}) });
    const walk = (input: { readonly lines: never }) => c.fold(c.object({ n: c.int() }), c.int(), input.lines, 0, (total, line) => c.choose(line.n.$gt(0), c.arithmetic("add", total, line.n), total));
    const unreached = c.implement(behavior, { cases: { request: c.model("unreached", input => ({
      result: c.choose(input.flag.$eq(true), c.choose(input.flag.$eq(true), 0, walk(input as never)), 0),
      effects: [],
    })) } });
    const diagram = v.diagramDecision(unreached);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text).not.toContain("each of");
    expect(iterationsOf((unreached.cases.request as { expression: unknown }).expression)).toHaveLength(1);
  });

  it("keeps a tag holding a pipe inside the quoted diamond, away from the edge syntax", () => {
    const Choice = c.variants("type", { "a|b": c.object({}), other: c.object({}) });
    const Input = c.variants("kind", { request: c.object({ choice: Choice }) });
    const behavior = c.behavior("piped", { input: Input, result: c.int(), effects: c.variants("kind", {}) });
    const piped = c.implement(behavior, { cases: { request: c.model("piped", input => ({
      result: c.matchValue(Choice, input.choice as never, { "a|b": () => 1, other: () => 2 } as never),
      effects: [],
    }) as never) } });
    const diagram = v.diagramDecision(piped);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text).toContain(`{"$.choice.type == 'a|b'"}`);
    expect(diagram.text).toContain("-->|yes|");
  });
});

describe("diagramData", () => {
  const Customer = c.data("Customer", c.object({
    id: c.string().min(1).describe("the key"),
    tier: c.enum(["basic", "gold"] as const, { labels: { basic: "default", gold: "10 percent off" } }),
    note: c.string().optional(),
  }));

  it("draws an object as an entity whose fields carry their constraint in words", () => {
    const diagram = v.diagramData({ Customer });
    expect(diagram.status).toBe("drawn");
    if (diagram.status !== "drawn") return;
    expect(diagram.text.startsWith("erDiagram\n")).toBe(true);
    expect(diagram.nodes).toBe(1);
    expect(diagram.text).toContain('"Customer" {');
    expect(diagram.text).toContain('string id "the key; length($) >= 1"');
    expect(diagram.text).toContain(`enum tier "one of 'basic' (default), 'gold' (10 percent off)"`);
    expect(diagram.text).toContain('string note "may be left out"');
  });

  it("draws a sum as one entity per case, each carrying the tag it is told apart by", () => {
    const Payment = c.variants("kind", {
      card: c.object({ number: c.string() }),
      cash: c.object({ change: c.int().min(0) }),
    });
    const diagram = v.diagramData({ Payment });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.nodes).toBe(2);
    expect(diagram.text).toContain('"Payment@card" {');
    expect(diagram.text).toContain('"Payment@cash" {');
    expect(diagram.text).toContain(`literal kind "'card'"`);
    expect(diagram.text).toContain(`literal kind "'cash'"`);
    expect(diagram.text).toContain('integer change "$ >= 0"');
  });

  it("draws a nested object, an optional one, a list of objects and a sum field as edges", () => {
    const Address = c.data("Address", c.object({ city: c.string() }));
    const Line = c.object({ sku: c.string(), quantity: c.int().min(1) });
    const Payment = c.variants("kind", { card: c.object({ number: c.string() }), cash: c.object({}) });
    const Order = c.object({
      shipTo: Address,
      billTo: (Address as unknown as { optional(): c.AnySchema }).optional(),
      lines: c.array(Line).min(1),
      payment: Payment,
      tags: c.array(c.string()),
    });
    const diagram = v.diagramData({ Order });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    // Address is one entity, however many fields hold it.
    expect(diagram.text.match(/"Address" \{/g)).toHaveLength(1);
    expect(diagram.text).toContain('"Order" ||--|| "Address" : "shipTo"');
    expect(diagram.text).toContain('"Order" ||--o| "Address" : "billTo, may be left out"');
    expect(diagram.text).toMatch(/"Order" \|\|--o\{ "Order\.lines\[\]" : "lines.*>= 1.*"/);
    expect(diagram.text).toContain('"Order" ||--o| "Order.payment@card" : "payment"');
    expect(diagram.text).toContain('"Order" ||--o| "Order.payment@cash" : "payment"');
    // A list of plain values is an attribute, not an entity.
    expect(diagram.text).toMatch(/array tags ".*of string.*"/);
    expect(diagram.text).not.toContain('"Order.tags[]"');
    // Order, Address, the lines and the two cases of the payment.
    expect(diagram.nodes).toBe(5);
    expect(diagram.edges).toBe(5);
  });

  it("draws a record of objects as an entity the record points to", () => {
    const Seat = c.object({ row: c.int() });
    const Room = c.object({ seats: c.record(Seat) });
    const diagram = v.diagramData({ Room });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text).toMatch(/"Room" \|\|--o\{ "Room\.seats\{\}" : "seats"/);
  });

  it("draws an entity of an object another root holds once, under the key of the root", () => {
    const Address = c.object({ city: c.string() });
    const Shop = c.object({ place: Address });
    const diagram = v.diagramData({ Address, Shop });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.nodes).toBe(2);
    expect(diagram.text).toContain('"Shop" ||--|| "Address" : "place"');
  });

  it("draws an anonymous object held by two fields once, and keeps the description of a field that is an edge", () => {
    const Place = c.object({ city: c.string() });
    const Trip = c.object({ from: Place, to: Place, via: c.object({ stop: c.string() }).describe("the stop on the way") });
    const diagram = v.diagramData({ Trip });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.nodes).toBe(3);
    expect(diagram.text).toContain('"Trip" ||--|| "Trip.from" : "to"');
    expect(diagram.text).toContain('"Trip" ||--|| "Trip.via" : "via, the stop on the way"');
  });

  it("lists an invariant relating several fields as a note, since an entity has no place for it", () => {
    const Stay = c.object({ start: c.int(), end: c.int() }).refine(s => s.start.$lt(s.end));
    const diagram = v.diagramData({ Stay });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.notes).toStrictEqual([expect.stringContaining("Stay")]);
    expect(diagram.notes[0]).toContain("start < $.end");
  });

  it("keeps characters Mermaid cannot read out of what it writes", () => {
    const Odd = c.object({ "my key": c.string().describe('say "hi"; then leave') });
    const diagram = v.diagramData({ Odd });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text).toContain("my_key");
    expect(diagram.text).toContain("say 'hi', then leave");
  });

  it("refuses past the node limit and names the ways out", () => {
    const schemas = Object.fromEntries(Array.from({ length: 5 }, (_, index) => [`T${index}`, c.object({ a: c.int() })]));
    expect(v.diagramData(schemas, { maxNodes: 5 }).status).toBe("drawn");
    const refused = v.diagramData(schemas, { maxNodes: 4 });
    expect(refused.status).toBe("refused");
    if (refused.status !== "refused") return;
    expect(refused.reason).toContain("5 entities");
    expect(refused.reason).toContain("maxNodes");
    expect(refused.reason).toContain("fewer schemas");
    expect(refused.reason).toContain("--behavior");
  });

  it("refuses a node limit that is not a positive integer", () => {
    expect(() => v.diagramData({ Customer }, { maxNodes: 0 })).toThrow(/maxNodes/);
  });
});

describe("diagramTrace", () => {
  const State = c.object({ reserved: c.boolean(), charged: c.boolean() });
  type Checkout = c.Infer<typeof State>;
  const none: Checkout = { reserved: false, charged: false };
  const checkout = c.machine("checkout", {
    state: State, command: c.enum(["checkout"] as const), initial: [none],
    update: state => ({
      effects: [
        c.effect<Checkout>("reserve", { reserved: true, charged: state.charged }, { failure: state }),
        c.effect<Checkout>("charge", { reserved: true, charged: true }, { failure: state }),
      ],
    }),
  });
  const leak = c.invariant<Checkout>("a reservation is never left unpaid", state => state.reserved.$eq(false).$or(state.charged.$eq(true)));
  const broken = () => {
    const report = v.checkMachine(v.specifyMachine(checkout, { invariants: [leak], crashes: true }));
    if (report.status !== "broken" || report.counterexample === undefined) throw new Error("expected a counterexample");
    return report.counterexample;
  };

  it("tells a counterexample as a sequence: the command, each effect, what changed and the law that broke", () => {
    const diagram = v.diagramTrace(broken(), { name: "checkout" });
    expect(diagram.status).toBe("drawn");
    if (diagram.status !== "drawn") return;
    expect(diagram.text.startsWith("sequenceDiagram\n")).toBe(true);
    expect(diagram.text).toContain("participant p0 as checkout");
    expect(diagram.text).toContain("as reserve");
    expect(diagram.text).toContain("p0->>p1: run");
    expect(diagram.text).toContain("p1-->>p0: succeeded");
    // The process died after reserve, so charge never ran and is not a participant.
    expect(diagram.text).not.toContain("as charge");
    expect(diagram.text).toMatch(/caller->>p0: checkout/);
    expect(diagram.text).toContain("started with reserved=false, charged=false");
    expect(diagram.text).toContain("reserved: false → true");
    expect(diagram.text).toContain("the process died after 1 effect");
    expect(diagram.text.trimEnd().split("\n").at(-1)).toContain("a reservation is never left unpaid");
    expect(diagram.steps).toBe(1);
  });

  it("marks an effect that failed", () => {
    const failing = c.machine("failing", {
      state: State, command: c.enum(["go"] as const), initial: [none],
      update: () => ({ effects: [c.effect<Checkout>("reserve", none, { failure: { reserved: true, charged: false } })] }),
    });
    const report = v.checkMachine(v.specifyMachine(failing, { invariants: [leak] }));
    if (report.status !== "broken" || report.counterexample === undefined) throw new Error("expected a counterexample");
    const diagram = v.diagramTrace(report.counterexample, { name: "failing" });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text).toContain("p1--xp0: failed");
  });

  it("keeps characters Mermaid cannot read out of what it writes", () => {
    const diagram = v.diagramTrace({ start: { note: "a;b #1" }, commands: ["go"], steps: [{ command: "go", before: { note: "a;b #1" }, after: { note: "c" } }], reason: 'law "x" broke' } as never, { name: "odd" });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text).not.toMatch(/a;b/);
    expect(diagram.text).not.toContain("#1");
    expect(diagram.text).toContain("#35;1");
    expect(diagram.text).toContain("law 'x' broke");
  });

  it("keeps an effect named like the machine a participant of its own, and writes a value that is no record whole", () => {
    const trace = { start: { at: new Date(0) }, commands: ["go"], steps: [{ command: "go", before: { at: new Date(0) }, after: { at: new Date(1) }, performed: [{ name: "m", outcome: "succeeded" }] }], reason: "x" } as never;
    const diagram = v.diagramTrace(trace, { name: "m" });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.participants).toStrictEqual(["m", "m"]);
    expect(diagram.text).toContain("p0->>p1: run");
    expect(diagram.text).toContain("at: '1970-01-01T00:00:00.000Z' → '1970-01-01T00:00:00.001Z'");
    const looping = v.diagramTrace({ start: 0, commands: ["a"], steps: [{ command: "a", before: 0, after: 1 }], reason: "x", loop: 0 } as never);
    if (looping.status !== "drawn") throw new Error("expected drawn");
    expect(looping.text).toContain("repeats from command 1");
  });

  it("refuses a run longer than the step limit and names the way out", () => {
    const trace = { start: { n: 0 }, commands: Array(5).fill("go"), steps: Array.from({ length: 5 }, (_, index) => ({ command: "go", before: { n: index }, after: { n: index + 1 } })), reason: "too far" } as never;
    expect(v.diagramTrace(trace, { name: "m", maxSteps: 5 }).status).toBe("drawn");
    const refused = v.diagramTrace(trace, { name: "m", maxSteps: 4 });
    expect(refused.status).toBe("refused");
    if (refused.status === "refused") expect(refused.reason).toContain("maxSteps");
    expect(() => v.diagramTrace(trace, { name: "m", maxSteps: 0 })).toThrow(/maxSteps/);
  });
});

function bothMachine() {
  const State = c.object({ step: c.enum(["start", "done", "held"] as const), a: c.boolean(), b: c.boolean() });
  type S = c.Infer<typeof State>;
  const Command = c.variants("type", { advance: c.object({}) });
  return c.machine("both", {
    state: State, command: Command,
    initial: [true, false].flatMap(a => [true, false].map(b => ({ step: "start" as const, a, b }))),
    update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
      advance: () => ({
        state: {
          step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(state.a.$eq(true).$and(state.b.$eq(true)), "done", "held"), state.step),
          a: state.a, b: state.b,
        },
        commands: [],
      }),
    } as never),
  });
}

function longMachine() {
  const names = ["theFirstRequirementOfTheLongConditionIsMet", "theSecondRequirementOfTheLongConditionIsMet", "theThirdRequirementOfTheLongConditionIsMet"] as const;
  const State = c.object({ step: c.enum(["start", "done", "held"] as const), [names[0]]: c.boolean(), [names[1]]: c.boolean(), [names[2]]: c.boolean() });
  type S = c.Infer<typeof State>;
  const Command = c.variants("type", { advance: c.object({}) });
  const flags = [true, false];
  return c.machine("long", {
    state: State, command: Command,
    initial: flags.flatMap(x => flags.flatMap(y => flags.map(z => ({ step: "start" as const, [names[0]]: x, [names[1]]: y, [names[2]]: z })))),
    update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
      advance: () => ({
        state: {
          step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(state[names[0]].$eq(true).$or(state[names[1]].$eq(true)).$or(state[names[2]].$eq(true)), "done", "held"), state.step),
          [names[0]]: state[names[0]], [names[1]]: state[names[1]], [names[2]]: state[names[2]],
        },
        commands: [],
      }),
    } as never),
  });
}

function noteMachine() {
  const State = c.object({ step: c.enum(["start", "done", "held"] as const), note: c.string().optional() });
  type S = c.Infer<typeof State>;
  const Command = c.variants("type", { advance: c.object({}) });
  return c.machine("note", {
    state: State, command: Command,
    initial: [{ step: "start" as const }, { step: "start" as const, note: "" }],
    update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
      advance: () => ({
        state: { step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(state.note.$eq("x"), "done", "held"), state.step), note: state.note },
        commands: [],
      }),
    } as never),
  });
}

function scriptMachine() {
  const State = c.object({ step: c.enum(["start", "script", "done"] as const), hasScript: c.boolean() });
  type S = c.Infer<typeof State>;
  const Command = c.variants("type", { advance: c.object({}) });
  return c.machine("script", {
    state: State, command: Command,
    initial: [{ step: "start", hasScript: true }, { step: "start", hasScript: false }],
    update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
      advance: () => ({
        state: {
          step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(state.hasScript.$eq(true), "script", "done"), state.step),
          hasScript: state.hasScript,
        },
        commands: [],
      }),
    } as never),
  });
}

function chainMachine() {
  const names = ["everyLineOfTheOrderHasBeenPriced", "theCustomerHasPaidTheWholeAmount", "theWarehouseHasConfirmedTheStock", "noDeliveryRestrictionApplies"] as const;
  const State = c.object({ step: c.enum(["start", "done", "held"] as const), [names[0]]: c.boolean(), [names[1]]: c.boolean(), [names[2]]: c.boolean(), [names[3]]: c.boolean() });
  type S = c.Infer<typeof State>;
  const Command = c.variants("type", { advance: c.object({}) });
  const flags = [true, false];
  return c.machine("chain", {
    state: State, command: Command,
    initial: flags.flatMap(w => flags.flatMap(x => flags.flatMap(y => flags.map(z => ({ step: "start" as const, [names[0]]: w, [names[1]]: x, [names[2]]: y, [names[3]]: z }))))),
    update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
      advance: () => ({
        state: {
          step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(state[names[0]].$eq(true).$and(state[names[1]].$eq(true)).$and(state[names[2]].$eq(true)).$and(state[names[3]].$eq(true)), "done", "held"), state.step),
          [names[0]]: state[names[0]], [names[1]]: state[names[1]], [names[2]]: state[names[2]], [names[3]]: state[names[3]],
        },
        commands: [],
      }),
    } as never),
  });
}

function toggleMachine() {
  const State = c.object({ step: c.enum(["a", "b", "c"] as const) });
  type S = c.Infer<typeof State>;
  const Command = c.variants("type", { stay: c.object({}), flip: c.object({}) });
  return c.machine("toggle", {
    state: State, command: Command,
    initial: [{ step: "a" as const }],
    update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
      stay: () => ({ state: { step: state.step }, commands: [] }),
      flip: () => ({ state: { step: c.choose<S["step"]>(state.step.$eq("a"), "b", c.choose<S["step"]>(state.step.$eq("b"), "c", "a")) }, commands: [] }),
    } as never),
  });
}

describe("boxes that leave the same command where it is", () => {
  it("each have one loop arrow of their own, which lists the command", () => {
    const diagram = v.diagramMachine(v.specifyMachine(toggleMachine(), {}), { view: (state: { step: string }) => state.step, showRefusals: true });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    for (const box of ["s0", "s1", "s2"]) {
      const loops = diagram.text.split("\n").filter(line => new RegExp(`^\\s*${box} -> ${box} `).test(line));
      expect(loops).toHaveLength(1);
      expect(loops[0]).toContain("stay");
    }
  });
});

describe("diagramMachine guards", () => {
  it("tells arrows with one command and one source box apart by the state field the view hides", () => {
    const diagram = v.diagramMachine(v.specifyMachine(scriptMachine(), {}), { view: (state: { step: string }) => state.step });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).toContain("advance [hasScript = true]");
    expect(readable(diagram.text)).toContain("advance [hasScript = false]");
    expect(diagram.legend).toContain('label="command [field = value]"');
  });

  it("writes the fields together when no single field decides, and says when it cuts a long condition", () => {
    const diagram = v.diagramMachine(v.specifyMachine(bothMachine(), {}), { view: (state: { step: string }) => state.step });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).toMatch(/ -> s\d \[label=" advance all of a = true b = true /);
    expect(readable(diagram.text)).toMatch(/ -> s\d \[label=" advance any of (a = false b = false|b = false a = false) /);
  });

  it("cuts a condition longer than the limit to its shortest case and marks the other cases with a … member of the any of group", () => {
    const diagram = v.diagramMachine(v.specifyMachine(longMachine(), {}), { view: (state: { step: string }) => state.step, guardLimit: 40 });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).toMatch(/ -> s\d \[label=" advance any of theThirdRequirementOfTheLongConditionIsMet = true … "/);
    expect(diagram.text).toMatch(/ {4}\/\/ guard s\d --> s\d: advance\n {4}\/\/ {3}any of\n {4}\/\/ {5}theThirdRequirementOfTheLongConditionIsMet = true\n {4}\/\/ {5}theFirst/);
    expect(readable(diagram.text)).not.toMatch(/ more\]/);
  });

  it("keeps the first field of one long condition and marks the rest of it with a … member of the all of group", () => {
    const diagram = v.diagramMachine(v.specifyMachine(chainMachine(), {}), { view: (state: { step: string }) => state.step, guardLimit: 40 });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).toMatch(/advance all of everyLineOfTheOrderHasBeenPriced = true … "/);
  });

  it("words a guard by the field's description and the enum's label where the model gives them", () => {
    const State = c.object({
      step: c.enum(["start", "script", "done"] as const),
      hasScript: c.boolean().describe("the migration ships a script"),
      mode: c.enum(["off", "held"] as const, { labels: { off: "not restricted", held: "restricted until the deploy ends" } }).describe("how long the namespace is restricted"),
    });
    type S = c.Infer<typeof State>;
    const Command = c.variants("type", { advance: c.object({}) });
    const machine = c.machine("worded", {
      state: State, command: Command,
      initial: [{ step: "start", hasScript: true, mode: "off" }, { step: "start", hasScript: false, mode: "off" }],
      update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
        advance: () => ({
          state: { step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(state.hasScript.$eq(true), "script", "done"), state.step), hasScript: state.hasScript, mode: state.mode },
          commands: [],
        }),
      } as never),
    });
    const diagram = v.diagramMachine(v.specifyMachine(machine, {}), { view: (state: { step: string }) => state.step });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).toContain("advance [the migration ships a script = true]");
    expect(readable(diagram.text)).toContain("advance [the migration ships a script = false]");
    expect(readable(diagram.text)).not.toContain("hasScript");
  });

  it("writes a labelled value alone as the condition", () => {
    const State = c.object({ step: c.enum(["start", "script", "done"] as const), mode: c.enum(["off", "held"] as const, { labels: { off: "not restricted", held: "held until the deploy ends" } }) });
    type S = c.Infer<typeof State>;
    const Command = c.variants("type", { advance: c.object({}) });
    const machine = c.machine("labelled", {
      state: State, command: Command,
      initial: [{ step: "start", mode: "off" }, { step: "start", mode: "held" }],
      update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
        advance: () => ({ state: { step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(state.mode.$eq("off"), "done", "script"), state.step), mode: state.mode }, commands: [] }),
      } as never),
    });
    const diagram = v.diagramMachine(v.specifyMachine(machine, {}), { view: (state: { step: string }) => state.step });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).toContain("advance [not restricted]");
    expect(readable(diagram.text)).toContain("advance [held until the deploy ends]");
    expect(readable(diagram.text)).toContain("// guard s0 --> s1: advance [not restricted [off]]");
    expect(readable(diagram.text)).toContain("// guard s0 --> s2: advance [held until the deploy ends [held]]");
  });

  describe("a nested field", () => {
    const nestedMachine = (history: c.Schema<unknown>, values: readonly { slot: unknown }[]) => {
      const State = c.object({ step: c.enum(["start", "script", "done"] as const), history });
      type S = c.Infer<typeof State>;
      const Command = c.variants("type", { advance: c.object({}) });
      return c.machine("nested", {
        state: State, command: Command,
        initial: values.map(value => ({ step: "start", history: value })) as never,
        update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
          advance: () => ({ state: { step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>((state as never as { history: { slot: { $eq: (value: unknown) => never } } }).history.slot.$eq(values[0]!.slot), "done", "script"), state.step), history: (state as never as { history: unknown }).history }, commands: [] }),
        } as never),
      });
    };
    const draw = (machine: ReturnType<typeof nestedMachine>) => {
      const diagram = v.diagramMachine(v.specifyMachine(machine, {}), { view: (state: { step: string }) => state.step });
      if (diagram.status !== "drawn") throw new Error("expected drawn");
      return diagram.text;
    };

    it("is worded by its enum's labels in the arrow and in the guard line", () => {
      const Slot = c.enum(["a", "b"] as const, { labels: { a: "no field", b: "field (unique)" } }).describe("table shape at checkpoint 0");
      const text = draw(nestedMachine(c.object({ slot: Slot }), [{ slot: "a" }, { slot: "b" }]));
      expect(readable(text)).toContain("advance [table shape at checkpoint 0 = no field]");
      expect(readable(text)).toContain("advance [table shape at checkpoint 0 = field (unique)]");
      expect(readable(text)).toContain("// guard s0 --> s1: advance [table shape at checkpoint 0 = no field [a]]");
      expect(readable(text)).toContain("// guard s0 --> s2: advance [table shape at checkpoint 0 = field (unique) [b]]");
      expect(readable(text)).not.toContain("history.slot");
    });

    it("keeps the raw value out of the arrow and gives it after the label in the guard line only", () => {
      const Slot = c.enum(["a", "b"] as const, { labels: { a: "no field", b: "field (unique)" } }).describe("table shape at checkpoint 0");
      const text = draw(nestedMachine(c.object({ slot: Slot }), [{ slot: "a" }, { slot: "b" }]));
      const arrows = text.split("\n").filter(line => /^\s+s\d+ -> s\d+ \[label=/.test(line)).join("\n");
      expect(arrows).not.toMatch(/\[a\]|\[b\]/);
    });

    it("writes a value without a label as it is in the guard line", () => {
      const Slot = c.enum(["a", "b"] as const).describe("table shape at checkpoint 0");
      const text = draw(nestedMachine(c.object({ slot: Slot }), [{ slot: "a" }, { slot: "b" }]));
      expect(readable(text)).toContain("// guard s0 --> s1: advance [table shape at checkpoint 0 = a]");
    });

    it("gives the raw value after each label of a condition that holds for several values", () => {
      const Slot = c.enum(["a", "b", "c"] as const, { labels: { a: "none", b: "one", c: "two" } }).describe("count");
      const text = draw(nestedMachine(c.object({ slot: Slot }), [{ slot: "a" }, { slot: "b" }, { slot: "c" }]));
      expect(readable(text)).toMatch(/\/\/ guard s0 --> s\d: advance \[count = (one \[b\] \| two \[c\]|two \[c\] \| one \[b\])\]/);
    });

    it("is named by its description where its values have no labels", () => {
      const Slot = c.boolean().describe("the table exists at checkpoint 0");
      const text = draw(nestedMachine(c.object({ slot: Slot }), [{ slot: true }, { slot: false }]));
      expect(readable(text)).toContain("advance [the table exists at checkpoint 0 = true]");
      expect(readable(text)).toContain("advance [the table exists at checkpoint 0 = false]");
    });

    it("is named through its described parent where it has no description of its own", () => {
      const text = draw(nestedMachine(c.object({ slot: c.boolean() }).describe("the history"), [{ slot: true }, { slot: false }]));
      expect(readable(text)).toContain("advance [the history (slot) = true]");
    });

    it("keeps its path where nothing describes it", () => {
      const text = draw(nestedMachine(c.object({ slot: c.boolean() }), [{ slot: true }, { slot: false }]));
      expect(readable(text)).toContain("advance [history.slot = true]");
    });
  });

  it("writes a double quote in the wording of the guard legend as the escape a DOT string holds, not as a single quote", () => {
    const diagram = v.diagramMachine(v.specifyMachine(scriptMachine(), {}), { view: (state: { step: string }) => state.step, legendText: { guards: 'the "bracket" says what must hold' } });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.legend)).toContain('the \\"bracket\\" says what must hold');
    expect(diagram.legend).not.toContain("'bracket'");
  });

  it("takes the wording of the guard legend from the caller", () => {
    const diagram = v.diagramMachine(v.specifyMachine(scriptMachine(), {}), { view: (state: { step: string }) => state.step, legendText: { guards: "the condition of an arrow" } });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).toContain("the condition of an arrow");
    expect(readable(diagram.text)).not.toContain("the bracket says");
  });

  it("tells a field left out from an empty string", () => {
    const diagram = v.diagramMachine(v.specifyMachine(noteMachine(), {}), { view: (state: { step: string }) => state.step });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).toMatch(/advance \[note = absent\]/);
  });

  it("writes no guard where a command has one way out of a box", () => {
    const diagram = v.diagramMachine(orderSpecification, { view: byPhase });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).not.toMatch(/\[[^\]]* = /);
    expect(readable(diagram.text)).not.toContain("is the condition");
  });
});

describe("what the skill ships", () => {
  const shipped = (name: string): string => readFileSync(new URL(`../skills/chisel-explain/${name}`, import.meta.url), "utf8");

  it("ships the Mermaid configuration the diagrams are drawn with, as the file the skill hands to mmdc", () => {
    expect(JSON.parse(shipped("mermaid.json"))).toStrictEqual(JSON.parse(JSON.stringify(v.diagramStyle)));
    expect(v.diagramStyle.htmlLabels).toBe(false);
    expect(v.diagramStyle.themeVariables.edgeLabelBackground).toBe("#ffffff");
  });

  it("tells the agent to say what each condition means in words, decoding codes from the specification instead of copying them", () => {
    const steps = shipped("SKILL.md");
    expect(steps).toContain("**Say what each condition means.**");
    const step = steps.slice(steps.indexOf("**Say what each condition means.**"), steps.indexOf("**Draw both with Graphviz.**"));
    expect(step).toContain("count of the alternatives");
    expect(step).toContain("describe");
    expect(step).toContain("is not copied into the sentences");
    expect(step).toContain("do not replace the whole condition");
    expect(step).toContain("an arrow with a precondition and no branch condition has no `// guard` comment, and its label is the whole condition");
    expect(step).toContain("an arrow that also has a branch condition has a `// guard` comment holding both the `[when …]` and the branch condition");
    expect(step).not.toContain("has no such line");
    expect(step).toContain("what must hold for the arrow, not as enough to take it");
  });

  it("has the agent draw the figure and its legend as chisel prints them, with the summaries beside the figure and not on the arrows", () => {
    const steps = shipped("SKILL.md");
    expect(steps).toContain("**The language of the figure comes from the specification, not from you.**");
    expect(steps).toContain("Do not translate, shorten or reword anything in the figure or its legend");
    expect(steps).toContain("overlapping or ambiguous");
    expect(steps).toContain("**Draw `figure.dot` as chisel wrote it.**");
    expect(steps).toContain("do not translate it yourself");
    expect(steps).not.toMatch(/Translate the values|replace the text in the brackets|summary of about 20 characters|Edit a copy of the raw output/);
    expect(steps).not.toContain("--format mermaid");
    expect(steps).toContain("dot -Tsvg figure.dot -o figure.svg");
    expect(steps).toContain("an amber arrow from the box back to itself");
    expect(steps).toContain("mmdc -i figure.mmd");
    expect(steps).toContain("save the lines between the fences of each block as its own `.mmd` file");
    expect(steps).not.toContain("legend.mmd");
    expect(steps).toContain("**A hover on the SVG (optional, yours to add).**");
    expect(steps).toContain("replace that `<title>`");
    expect(steps).toContain("pointer-events: stroke");
    expect(steps).toContain("Several arrows can share one `s0->s1` title");
    expect(steps).toContain("look an arrow up by the `<text>` label of its `g.edge`");
    expect(steps).toContain("not by the order of the `g.edge` elements");
    expect(steps).not.toContain("look each one up by the title Graphviz wrote");
    expect(steps).toContain("a box's title is its node id (`s0`), an arrow's is `s0->s1`, and a loop arrow's carries its ports (`s1:s->s1:s`, since chisel sets `tailport` and `headport`");
    expect(steps).toContain("read titles through the DOM `textContent`, not the file text, where `->` is written `&#45;&gt;`");
    expect(steps).toContain("Draw a PNG to look at");
    expect(steps).toContain("`dot -Tpng -Gdpi=130 figure.dot -o figure.png`");
    expect(steps).toContain("only the hover says it was written by an AI");
    expect(steps).toContain("Join them with nothing between, after removing the leading `// ` of each");
    expect(steps).toContain("Then look at the image as in \"Look at the images before showing them\".");
    expect(steps).not.toMatch(/step [0-9]/);
    expect(steps).not.toContain("`loopsFailed`, `loopsDied`, `loopsUnchanged`, `stopped`, `violated`). Translate");
    const legendKeys = steps.slice(steps.indexOf("The legend wording is English"), steps.indexOf("A drawing the person has to decode alone"));
    expect(legendKeys).toContain("(`plain`, `initial`, `terminal`, `fields`, `arrow`, `guards`, `cut`, `counterexample`, `loop`, `loopsFailed`, `loopsDied`, `loopsUnchanged`, `stopped`, `violated`)");
    expect(legendKeys).not.toContain("`loops`,");
    expect(steps).toContain("join them before you show the condition");
    const step = steps.slice(steps.indexOf("**Say what each condition means.**"), steps.indexOf("**Draw both with Graphviz.**"));
    expect(step).toContain("They go beside the figure, not on the arrows");
    expect(step).toContain("do not coin a domain term it does not use");
  });

  it("does not tell the agent to announce that its plain wording is its own", () => {
    const steps = shipped("SKILL.md");
    expect(steps).not.toMatch(/say which words are yours|say that the rewording is yours|in my words|your own wording|say which wording is yours|say the wording is yours|say it is yours/i);
    expect(steps).toContain("**Read the definition before rewording it.**");
    expect(steps).toContain("do not replace the whole condition");
  });

  it("prints the English legend wording under exactly the keys legendText takes, and the legend is the same when it is passed back", () => {
    const keys = ["plain", "initial", "terminal", "fields", "arrow", "guards", "groups", "definitions", "cut", "counterexample", "loop", "loopsFailed", "loopsDied", "loopsUnchanged", "stopped", "violated"];
    expect(Object.keys(v.legendWords).sort()).toStrictEqual([...keys].sort());
    const options = { view: byPhase, legend: "only" as const, showRefusals: true };
    const machine = v.specifyMachine(orderMachine, { invariants: [c.invariant<Order>("never issued", state => state.phase.$ne("issued"))] });
    const plain = v.diagramMachine(machine, options);
    const echoed = v.diagramMachine(machine, { ...options, legendText: v.legendWords });
    if (plain.status !== "drawn" || echoed.status !== "drawn") throw new Error("expected drawn");
    expect(echoed.legend).toStrictEqual(plain.legend);
    const translated = v.diagramMachine(machine, { ...options, legendText: { ...v.legendWords, plain: "XYZ-plain" } });
    if (translated.status !== "drawn") throw new Error("expected drawn");
    expect(translated.legend).toContain("XYZ-plain");
  });
});

function tiersMachine() {
  const State = c.object({ step: c.enum(["start", "done", "held", "blocked", "pending"] as const), paid: c.boolean(), stocked: c.boolean(), unrestricted: c.boolean(), note: c.boolean() });
  type S = c.Infer<typeof State>;
  const Command = c.variants("type", { advance: c.object({}) });
  const flags = [true, false];
  return c.machine("tiers", {
    state: State, command: Command,
    initial: flags.flatMap(a => flags.flatMap(b => flags.flatMap(d => flags.map(n => ({ step: "start" as const, paid: a, stocked: b, unrestricted: d, note: n }))))),
    update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
      advance: () => ({
        state: {
          step: c.choose<S["step"]>(state.step.$eq("start"),
            c.choose<S["step"]>(state.stocked.$eq(false), "blocked",
              c.choose<S["step"]>(state.paid.$eq(false), "held",
                c.choose<S["step"]>(state.unrestricted.$eq(false), "pending", "done"))), state.step),
          paid: state.paid, stocked: state.stocked, unrestricted: state.unrestricted, note: state.note,
        },
        commands: [],
      }),
    } as never),
  });
}

describe("what a cut condition hides is written in the marker", () => {
  function eitherMachine() {
    const names = ["theOrderIsPriced", "theCustomerHasPaid", "theStockIsConfirmed", "theParcelIsPacked", "theCourierIsBooked", "theLabelIsPrinted"] as const;
    const State = c.object({ step: c.enum(["start", "done", "held"] as const), ...Object.fromEntries(names.map(name => [name, c.boolean()])) } as never);
    type S = { step: "start" | "done" | "held" } & Record<(typeof names)[number], boolean>;
    const Command = c.variants("type", { advance: c.object({}) });
    const flags = [true, false];
    const initial = flags.flatMap(a => flags.flatMap(b => flags.flatMap(d => flags.flatMap(e => flags.flatMap(f => flags.flatMap(g => [{ step: "start" as const, [names[0]]: a, [names[1]]: b, [names[2]]: d, [names[3]]: e, [names[4]]: f, [names[5]]: g }]))))));
    return c.machine("either", {
      state: State as never, command: Command,
      initial: initial as never,
      update: ((state: Record<string, any>, command: never) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
        advance: () => ({
          state: {
            step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(
              state[names[0]].$eq(true).$and(state[names[1]].$eq(true)).$and(state[names[2]].$eq(true)).$or(state[names[3]].$eq(true).$and(state[names[4]].$eq(true)).$and(state[names[5]].$eq(true))), "done", "held"), state.step),
            ...Object.fromEntries(names.map(name => [name, state[name]])),
          },
          commands: [],
        }),
      } as never)) as never,
    });
  }
  const byStep = (state: { step: string }) => state.step;

  function twoArrowsMachine() {
    const State = c.object({ step: c.enum(["start", "done", "held"] as const), stage: c.enum(["a", "b", "c", "d"] as const), shipsAScript: c.boolean() });
    type S = c.Infer<typeof State>;
    const Command = c.variants("type", { advance: c.object({}) });
    const stages = ["a", "b", "c", "d"] as const;
    return c.machine("twoArrows", {
      state: State, command: Command,
      initial: stages.flatMap(stage => [true, false].map(shipsAScript => ({ step: "start" as const, stage, shipsAScript }))),
      update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
        advance: () => ({
          state: {
            step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(state.shipsAScript.$eq(true).$or(state.stage.$ne("d")), "done", "held"), state.step),
            stage: state.stage, shipsAScript: state.shipsAScript,
          },
          commands: [],
        }),
      } as never),
    });
  }

  it("keeps on an arrow the field with the fewest values when several fields rule out the other arrows alike", () => {
    const diagram = v.diagramMachine(v.specifyMachine(twoArrowsMachine(), {}), { view: byStep, guardLimit: 5 });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).toMatch(/^ {4}s\d+ -> s\d+ \[label=" advance all of shipsAScript = false … "/m);
    expect(diagram.text).toMatch(/ {4}\/\/ guard s\d+ --> s\d+: advance\n {4}\/\/ {3}all of\n {4}\/\/ {5}stage = d\n {4}\/\/ {5}shipsAScript = false\n/);
  });

  it("puts the … in the all of group of a case cut inside, and in the any of group of cases left out", () => {
    const diagram = v.diagramMachine(v.specifyMachine(eitherMachine() as never, {}) as never, { view: byStep, guardLimit: 30 });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).toMatch(/ -> s\d+ \[label=" advance any of /);
    expect(diagram.text).toMatch(/ {4}\/\/ guard s\d+ --> s\d+: advance\n {4}\/\/ {3}any of\n {4}\/\/ {5}all of\n/);
  });

  it("marks a cut with a … member of the group that lost members: any of where other cases were left out, all of where fields of the case were", () => {
    const diagram = v.diagramMachine(v.specifyMachine(bothMachine(), {}), { view: (state: { step: string }) => state.step, guardLimit: 5 });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).toMatch(/^ {4}s\d+ -> s\d+ \[label=" advance all of a = true … "/m);
    expect(readable(diagram.text)).toMatch(/^ {4}s\d+ -> s\d+ \[label=" advance any of b = false … "/m);
  });

  it("draws the legend row only for a figure that has a cut, with both forms in the sample", () => {
    const whole = v.diagramMachine(v.specifyMachine(bothMachine(), {}), { view: (state: { step: string }) => state.step, guardLimit: 5 });
    if (whole.status !== "drawn") throw new Error("expected drawn");
    expect(whole.legend).toContain("command all of a = b …");
    const none = v.diagramMachine(v.specifyMachine(bothMachine(), {}), { view: (state: { step: string }) => state.step });
    if (none.status !== "drawn") throw new Error("expected drawn");
    expect(none.legend).not.toContain("legendCut");
  });

});

describe("the legend is a key that depends on no machine", () => {
  it("writes the legend in general words, with no name of the machine's commands, effects or fields", () => {
    const diagram = v.diagramMachine(v.specifyMachine(jobMachine(), {}), { view: (state: { label: string }) => state.label, legend: "only" });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.legend).toContain("(effect failed)");
    const words = [...diagram.legend.matchAll(/label="([^"]*)"/g)].map(match => match[1]!).join(" ");
    for (const name of ["script", "label", "done"]) expect(words).not.toMatch(new RegExp(`\\b${name}\\b`));
  });

});

describe("diagramMachine full guards", () => {
  const byStep = (state: { step: string }) => state.step;
  const arrowTo = (text: string, line: RegExp): string => text.match(line)?.[0] ?? "";

  it("writes the whole condition on the arrow by default, and keeps no field that does not tell the arrow from the others", () => {
    const diagram = v.diagramMachine(v.specifyMachine(tiersMachine(), {}), { view: byStep });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).not.toContain("…");
    expect(readable(diagram.text)).not.toContain("note");
    expect(arrowTo(readable(diagram.text), /advance all of stocked = true paid = true unrestricted = true /)).not.toBe("");
  });

  it("writes one // guard line, with the whole condition, for every guarded arrow", () => {
    const diagram = v.diagramMachine(v.specifyMachine(tiersMachine(), {}), { view: byStep });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    const arrows = diagram.text.split("\n").filter(line => /^ {4}s\d+ -> s\d+ \[label=" advance/.test(line));
    const comments = diagram.text.split("\n").filter(line => line.startsWith("    // guard "));
    expect(arrows.length).toBeGreaterThan(0);
    expect(comments).toHaveLength(arrows.length);
    expect(diagram.text).toContain("    //   all of\n    //     stocked = true\n    //     paid = true\n    //     unrestricted = true\n");
  });

  it("cuts a condition only where guardLimit is given, marks the cut, and still keeps the whole condition in the // guard line", () => {
    const diagram = v.diagramMachine(v.specifyMachine(tiersMachine(), {}), { view: byStep, guardLimit: 20 });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(readable(diagram.text)).toMatch(/ -> s\d+ \[label=" advance all of stocked = true … "/);
    expect(readable(diagram.text)).toContain("// guard");
    expect(diagram.text).toContain("    //   all of\n    //     stocked = true\n    //     paid = true\n    //     unrestricted = true\n");
    expect(legendIds(diagram.legend)).toContain("legendCut");
    const whole = v.diagramMachine(v.specifyMachine(tiersMachine(), {}), { view: byStep });
    if (whole.status !== "drawn") throw new Error("expected drawn");
    expect(legendIds(whole.legend)).not.toContain("legendCut");
  });

  it("keeps the field that tells the arrow from the others, and not a field the condition names first", () => {
    const diagram = v.diagramMachine(v.specifyMachine(tiersMachine(), {}), { view: byStep, guardLimit: 20 });
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    const done = arrowTo(readable(diagram.text), / -> s\d+ \[label=" advance all of stocked = true … /);
    expect(done).not.toBe("");
    expect(done).not.toContain("note");
  });
});
