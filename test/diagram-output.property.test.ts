// @vitest-environment jsdom
import fc from "fast-check";
import mermaid from "mermaid";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { runMachineOutcomes } from "../src/machine.js";
import { orderSpecification } from "../examples/order-machine.spec.js";

const mermaidMachine: typeof v.diagramMachine = (specification, options = {}) => v.diagramMachine(specification, { ...options, format: "mermaid" });

const STEPS = ["a", "b", "c"] as const;
type Step = typeof STEPS[number];

// One command whose target depends on two flags the view hides: the table says where each assignment of the flags goes.
function flagMachine(table: readonly [Step, Step, Step, Step]) {
  const State = c.object({ step: c.enum(["start", ...STEPS] as const), f1: c.boolean(), f2: c.boolean() });
  type S = c.Infer<typeof State>;
  const Command = c.variants("type", { advance: c.object({}) });
  const [t00, t01, t10, t11] = table;
  return c.machine("flags", {
    state: State, command: Command,
    initial: [false, true].flatMap(f1 => [false, true].map(f2 => ({ step: "start" as const, f1, f2 }))),
    update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
      advance: () => ({
        state: {
          step: c.choose<S["step"]>(
            state.step.$eq("start"),
            c.choose<S["step"]>(
              state.f1.$eq(true),
              c.choose<S["step"]>(state.f2.$eq(true), t11, t10),
              c.choose<S["step"]>(state.f2.$eq(true), t01, t00),
            ),
            state.step,
          ),
          f1: state.f1,
          f2: state.f2,
        },
        commands: [],
      }),
    } as never),
  });
}

interface Arrow { readonly from: string; readonly to: string; readonly label: string }

function readDiagram(text: string): { boxes: Map<string, string>; arrows: Arrow[] } {
  const boxes = new Map<string, string>();
  const arrows: Arrow[] = [];
  for (const line of text.split("\n")) {
    const box = line.match(/^\s*state "(.*)" as (s\d+)$/);
    if (box !== null) boxes.set(box[2]!, box[1]!);
    const arrow = line.match(/^\s*(s\d+) --> (s\d+): (.*)$/);
    if (arrow !== null) arrows.push({ from: arrow[1]!, to: arrow[2]!, label: arrow[3]! });
  }
  return { boxes, arrows };
}

// `[f1 = true and f2 = false or f1 = false]` read against the values a state and command hold; undefined where the guard is cut (`…`), which says no more than its first fields.
function guardHolds(label: string, values: Readonly<Record<string, string>>): boolean | undefined {
  const guard = label.match(/ \[(.*)\]$/)?.[1];
  if (guard === undefined) return true;
  if (guard.endsWith("…")) return undefined;
  return guard.split(" or ").some(clause => clause.split(" and ").every(literal => {
    const [name, shown] = literal.split(" = ") as [string, string];
    return shown.split(" | ").includes(values[name]!);
  }));
}

const table = fc.tuple(fc.constantFrom(...STEPS), fc.constantFrom(...STEPS), fc.constantFrom(...STEPS), fc.constantFrom(...STEPS));

describe("diagramMachine arrows and guards against the runner", () => {
  it("takes, for every state the runner can start from, exactly the arrow whose guard holds, to the box the runner reaches", () => {
    fc.assert(fc.property(table, rows => {
      const machine = flagMachine(rows);
      const diagram = mermaidMachine(v.specifyMachine(machine, {}), { view: (state: { step: string }) => state.step });
      if (diagram.status !== "drawn") throw new Error("expected drawn");
      const { boxes, arrows } = readDiagram(diagram.text);
      const startBox = [...boxes].find(([, text]) => text === "start")![0];
      const out = arrows.filter(arrow => arrow.from === startBox);
      const reached = new Set<string>();
      for (const f1 of [false, true]) {
        for (const f2 of [false, true]) {
          const state = { step: "start" as const, f1, f2 };
          const outcomes = [...runMachineOutcomes(machine, state, { type: "advance" } as never, {})];
          expect(outcomes).toHaveLength(1);
          const target = (outcomes[0]!.result!.state as { step: string }).step;
          const values = { f1: String(f1), f2: String(f2) };
          const holding = out.filter(arrow => guardHolds(arrow.label, values) !== false);
          expect(holding, `flags ${JSON.stringify(values)} in ${diagram.text}`).toHaveLength(1);
          expect(boxes.get(holding[0]!.to)).toBe(target);
          reached.add(holding[0]!.to);
        }
      }
      // No arrow is drawn that no state takes.
      expect(new Set(out.map(arrow => arrow.to))).toStrictEqual(reached);
    }), { numRuns: 80 });
  });
});

describe("emitted Mermaid parses", () => {
  const parses = async (text: string): Promise<void> => {
    await expect(mermaid.parse(text)).resolves.toBeTruthy();
  };

  it("parses the state diagram of a machine with guards, loops and the guard legend", async () => {
    await fc.assert(fc.asyncProperty(table, async rows => {
      const diagram = mermaidMachine(v.specifyMachine(flagMachine(rows), {}), { view: (state: { step: string }) => state.step, showRefusals: true });
      if (diagram.status !== "drawn") throw new Error("expected drawn");
      await parses(diagram.text);
    }), { numRuns: 30 });
  });

  it("parses the legend lines for a stopped box and a violated box", async () => {
    const State = c.object({ label: c.enum(["none", "done"] as const) });
    const Command = c.variants("type", { run: c.object({}) });
    const failing = c.machine("job", {
      state: State, command: Command, initial: [{ label: "none" }],
      update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
        run: () => ({ effects: [c.effect("script", { label: "done" as const }, { failure: state })] }),
      } as never),
    });
    const stopped = mermaidMachine(v.specifyMachine(failing, {}), { view: (state: { label: string }) => state.label });
    const violated = mermaidMachine(v.specifyMachine(failing, { invariants: [c.invariant<{ label: string }>("never done", state => state.label.$ne("done"))] }), { view: (state: { label: string }) => state.label });
    if (stopped.status !== "drawn" || violated.status !== "drawn") throw new Error("expected drawn");
    expect(violated.violations.length).toBeGreaterThan(0);
    await parses(stopped.text);
    await parses(violated.text);
  });

  it("parses the standalone legend of every machine, whatever words the caller gives it", async () => {
    const words = { plain: '`phase` is a "quoted"; state', arrow: "矢印の先へ移る。これは、とても長い説明で、折り返しが必要になるほどの長さがあります。", guards: "when a = b; and c", cut: "…", loops: "same", stopped: "dashed", violated: "red", counterexample: "N" };
    await fc.assert(fc.asyncProperty(table, async rows => {
      for (const legendText of [undefined, words]) {
        const diagram = mermaidMachine(v.specifyMachine(flagMachine(rows), {}), { view: (state: { step: string }) => state.step, showRefusals: true, legend: "only", ...legendText === undefined ? {} : { legendText } });
        if (diagram.status !== "drawn") throw new Error("expected drawn");
        await parses(diagram.legend);
      }
    }), { numRuns: 20 });
  });

  it("parses the order machine's diagram, with and without its legend", async () => {
    for (const legend of [true, false]) {
      const diagram = mermaidMachine(orderSpecification, { view: (state: { phase: string }) => state.phase, legend, showRefusals: true });
      if (diagram.status !== "drawn") throw new Error("expected drawn");
      await parses(diagram.text);
    }
  });

  it("parses the decision flowchart, the data diagram and the trace sequence", async () => {
    const { implementation } = await import("../examples/verified.spec.js");
    const decision = v.diagramDecision(implementation);
    if (decision.status !== "drawn") throw new Error("expected drawn");
    await parses(decision.text);

    const Customer = c.data("Customer", c.object({ id: c.string().min(1).describe("the key"), tier: c.enum(["basic", "gold"] as const, { labels: { basic: "default", gold: "10 percent off" } }), note: c.string().optional() }));
    const data = v.diagramData({ Customer });
    if (data.status !== "drawn") throw new Error("expected drawn");
    await parses(data.text);

    const State = c.object({ reserved: c.boolean(), charged: c.boolean() });
    type Checkout = c.Infer<typeof State>;
    const checkout = c.machine("checkout", {
      state: State, command: c.enum(["checkout"] as const), initial: [{ reserved: false, charged: false }],
      update: state => ({ effects: [c.effect<Checkout>("reserve", { reserved: true, charged: state.charged }, { failure: state }), c.effect<Checkout>("charge", { reserved: true, charged: true }, { failure: state })] }),
    });
    const leak = c.invariant<Checkout>("a reservation is never left unpaid", state => state.reserved.$eq(false).$or(state.charged.$eq(true)));
    const report = v.checkMachine(v.specifyMachine(checkout, { invariants: [leak], crashes: true }));
    if (report.status !== "broken" || report.counterexample === undefined) throw new Error("expected a counterexample");
    const trace = v.diagramTrace(report.counterexample, { name: "checkout" });
    if (trace.status !== "drawn") throw new Error("expected drawn");
    await parses(trace.text);
  });

  it("refuses a legend line holding a double quote, the defect 0.4.22 shipped", async () => {
    await expect(mermaid.parse('stateDiagram-v2\n  state "a \\"or N more\\" b" as legend\n')).rejects.toThrow();
  });
});
