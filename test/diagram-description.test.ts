import { describe, expect, it } from "vitest";
import { diagramMachine } from "../src/diagram.js";
import { explainMachine, renderExplanation } from "../src/explain.js";
import { machineDocs } from "../src/machine-docs.js";
import { orderMachine } from "../examples/order-machine.js";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { notesOf } from "../src/world.js";

function jobSpecification(described: { machine?: string; state?: string; run?: string; stop?: string } = {}) {
  const base = c.object({ label: c.enum(["none", "done"] as const) });
  const State = described.state === undefined ? base : base.describe(described.state);
  const run = c.object({});
  const stop = c.object({});
  const Command = c.variants("type", {
    run: described.run === undefined ? run : run.describe(described.run),
    stop: described.stop === undefined ? stop : stop.describe(described.stop),
  });
  const machine = c.machine("job", {
    ...described.machine === undefined ? {} : { description: described.machine },
    state: State, command: Command, initial: [{ label: "none" }],
    update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
      run: () => ({ state: { label: "done" as const }, commands: [] }),
      stop: () => ({ state, commands: [] }),
    } as never),
  });
  return v.specifyMachine(machine, {});
}

const drawn = (specification: ReturnType<typeof jobSpecification>, options: v.DiagramOptions<any> = {}) => {
  const diagram = diagramMachine(specification as never, options);
  if (diagram.status !== "drawn") throw new Error(diagram.reason);
  return diagram;
};

describe("a machine's description", () => {
  it("is kept on the machine", () => {
    expect(jobSpecification({ machine: "Runs one job." }).machine.description).toBe("Runs one job.");
  });

  it("refuses an empty description, as a law does", () => {
    expect(() => jobSpecification({ machine: "  " })).toThrow("description must be a non-empty string");
  });

  it("leaves the machine without a description key when none is given", () => {
    expect(Object.hasOwn(jobSpecification().machine, "description")).toBe(false);
  });

  it("is the title of the state diagram, under the machine's name", () => {
    const text = drawn(jobSpecification({ machine: "Runs one job." })).text;
    expect(text).toContain(`label="job\\lRuns one job.\\l"; labelloc=t; labeljust=l;`);
  });

  it("stays in the figure when the legend is left out", () => {
    expect(drawn(jobSpecification({ machine: "Runs one job." }), { legend: "none" }).text).toContain("Runs one job.");
  });

  it("adds no title to a machine without a description", () => {
    expect(drawn(jobSpecification()).text).not.toContain("labelloc=t");
  });

  it("is written under the heading of chisel docs", () => {
    expect(machineDocs(jobSpecification({ machine: "Runs one job." }) as never)).toContain("# job\n\nRuns one job.\n");
  });
});

describe("the state object's description", () => {
  it("is the first line of the legend's box row, ahead of the wording of the box values", () => {
    const text = drawn(jobSpecification({ state: "Where one job stands." })).text;
    expect(text.indexOf("Where one job stands.")).toBeGreaterThan(text.indexOf("cluster_legend"));
    expect(text.indexOf("Where one job stands.")).toBeLessThan(text.indexOf("a box is a state"));
  });

  it("is in the standalone legend too", () => {
    expect(drawn(jobSpecification({ state: "Where one job stands." }), { legend: "only" }).text).toContain("Where one job stands.");
  });
});

describe("the commands' descriptions", () => {
  it("are listed in a block of the figure, one line for each described command", () => {
    const text = drawn(jobSpecification({ run: "Starts the job." })).text;
    expect(text).toContain("cluster_commands");
    expect(text).toContain("run: Starts the job.");
    expect(text).not.toContain("stop: ");
  });

  it("stay in the figure when the legend is left out", () => {
    expect(drawn(jobSpecification({ run: "Starts the job." }), { legend: "none" }).text).toContain("run: Starts the job.");
  });

  it("are matched by the command's tag, so a tag with a space or a bracket keeps its line", () => {
    const State = c.object({ label: c.enum(["none", "done"] as const) });
    const Command = c.variants("type", { "start job": c.object({}).describe("Starts the job."), "stop[all]": c.object({}).describe("Stops everything.") });
    const machine = c.machine("job", {
      state: State, command: Command, initial: [{ label: "none" }],
      update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
        "start job": () => ({ state: { label: "done" as const }, commands: [] }),
        "stop[all]": () => ({ state: { label: "none" as const }, commands: [] }),
      } as never),
    });
    const text = drawn(v.specifyMachine(machine, {}) as never).text;
    expect(text).toContain("start job: Starts the job.");
    expect(text).toContain("stop[all]: Stops everything.");
  });

  it("keep their line for a command that has a precondition, which the arrow words as `command [when ...]`", () => {
    const spec = jobSpecification({ run: "Starts the job." });
    const guarded = v.specifyMachine(spec.machine, { requires: { run: (state: any) => state.label.$eq("none") } } as never);
    expect(drawn(guarded as never).text).toContain("run: Starts the job.");
  });

  it("leave out a described command that changes nothing, since the figure draws no arrow for it", () => {
    const text = drawn(jobSpecification({ run: "Starts the job.", stop: "Stops the job." })).text;
    expect(text).toContain("run: Starts the job.");
    expect(text).not.toContain("Stops the job.");
  });

  const NAMED_LIKE_RUN = 'run [when $.state.label == "none"]';
  it("keep both lines when two commands are drawn under the same arrow name between the same states", () => {
    const State = c.object({ label: c.enum(["none", "done"] as const) });
    const Command = c.variants("type", {
      run: c.object({}).describe("Starts the job."),
      [NAMED_LIKE_RUN]: c.object({}).describe("Other."),
    });
    const machine = c.machine("job", {
      state: State, command: Command, initial: [{ label: "none" }],
      update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
        run: () => ({ state: { label: "done" as const }, commands: [] }),
        [NAMED_LIKE_RUN]: () => ({ state: { label: "done" as const }, commands: [] }),
      } as never),
    });
    const specification = v.specifyMachine(machine, { requires: { run: (state: any) => state.label.$eq("none") } } as never);
    const text = drawn(specification as never).text;
    expect(text).toContain("run: Starts the job.");
    expect(text).toContain("Other.");
    expect(text).not.toContain("command.type =");
  });

  it("does not weigh the arrows of a command against a staying command that only reads alike", () => {
    const State = c.object({ label: c.enum(["none", "done"] as const) });
    const Command = c.variants("type", { run: c.object({}), [NAMED_LIKE_RUN]: c.object({}) });
    const machine = c.machine("job", {
      state: State, command: Command, initial: [{ label: "none" }],
      update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
        run: () => ({ state: { label: "done" as const }, commands: [] }),
        [NAMED_LIKE_RUN]: () => ({ state, commands: [] }),
      } as never),
    });
    const specification = v.specifyMachine(machine, { requires: { run: (state: any) => state.label.$eq("none") } } as never);
    const diagram = drawn(specification as never, { showRefusals: true });
    expect(diagram.checks.flatMap(check => check.status === "not checked" ? [] : [check.overlap.count])).toStrictEqual([]);
  });

  it("add no block when no command is described", () => {
    expect(drawn(jobSpecification()).text).not.toContain("cluster_commands");
  });
});

describe("a law's description", () => {
  const onState = (state: { label: unknown }) => (state as never as { label: { $eq: (value: string) => unknown } }).label.$eq("done");

  it("is kept by an invariant, a transition and a reach goal", () => {
    expect(v.invariant("held", onState as never, { description: "The job never goes back." }).description).toBe("The job never goes back.");
    expect(v.transition("moves", (() => true) as never, { description: "A step moves forward." }).description).toBe("A step moves forward.");
    expect(v.reach("done", onState as never, { description: "Some run finishes." }).description).toBe("Some run finishes.");
  });

  it("is carried by notesOf, so a counterexample and a reach goal report it beside authority and limits", () => {
    const law = v.invariant("held", onState as never, { description: "The job never goes back.", authority: "ADR-1" });
    expect(notesOf(law)).toStrictEqual({ description: "The job never goes back.", authority: "ADR-1" });
  });

  it("is refused when it is empty", () => {
    expect(() => v.invariant("held", onState as never, { description: " " })).toThrow("held: description must be a non-empty string");
  });

  it("is named among the notes a law carries when another note is refused", () => {
    expect(() => v.invariant("held", onState as never, { reason: "x" } as never)).toThrow("a law carries description, authority and limits");
  });

  it("is written first under the law in chisel docs", () => {
    const law = v.invariant("held", onState as never, { description: "The job never goes back.", limits: "Not about retries." });
    const docs = machineDocs(v.specifyMachine(jobSpecification().machine, { invariants: [law] }) as never);
    expect(docs).toMatch(/- `held`: .*\n {2}- Description: The job never goes back\.\n {2}- Limits: Not about retries\.\n/);
  });
});

describe("a behavior's description in the flowchart of its model", () => {
  const withDescription = async (description?: string) => {
    const { implementation } = await import("../examples/verified.spec.js");
    return description === undefined ? implementation : { ...implementation, behavior: { ...implementation.behavior, description } };
  };

  it("is the title of the flowchart, kept in front matter so the figure starts as it did", async () => {
    const diagram = v.diagramDecision(await withDescription('Decides what a "big" order costs;  by line.') as never);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text.startsWith(`---\ntitle: "Decides what a \\"big\\" order costs; by line."\n---\nflowchart TD\n`)).toBe(true);
  });

  it("writes the title as a YAML string, so a backslash in the description stays valid YAML", async () => {
    const diagram = v.diagramDecision(await withDescription("Matches \\d+ lines.") as never);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text.startsWith(`---\ntitle: "Matches \\\\d+ lines."\n---\n`)).toBe(true);
  });

  it("adds no front matter to a behavior without a description", async () => {
    const diagram = v.diagramDecision(await withDescription() as never);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.text.startsWith("flowchart TD\n")).toBe(true);
  });
});

describe("a law's description in an explanation", () => {
  const explained = () => {
    const specification = v.specifyMachine(orderMachine, {
      invariants: [v.invariant("received within ordered", (state: any) => state.received.$lte(state.ordered), { description: "Nothing is received beyond what was ordered." })],
    } as never);
    return explainMachine(specification as never, v.checkMachine(specification as never));
  };

  it("is carried on the claim of the law", () => {
    const claim = explained().claims.find(item => item.name === "received within ordered")!;
    expect(claim.description).toBe("Nothing is received beyond what was ordered.");
  });

  it("is written first under the claim", () => {
    const lines = renderExplanation(explained()).split("\n");
    const at = lines.findIndex(line => line.startsWith("- received within ordered:"));
    expect(lines[at + 1]).toBe("  - description: Nothing is received beyond what was ordered.");
  });
});
