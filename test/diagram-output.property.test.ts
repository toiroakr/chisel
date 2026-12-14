// @vitest-environment jsdom
import fc from "fast-check";
import mermaid from "mermaid";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { runMachineOutcomes } from "../src/machine.js";
import { orderSpecification } from "../examples/order-machine.spec.js";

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

interface Arrow { readonly from: string; readonly to: string; readonly label: string; readonly raw: string }

// A label Graphviz is told to break is written with \n between its lines, and each line of an edge label is padded with a space, so the text is read back by joining the lines with one space.
const unbroken = (label: string): string => label.replace(/\s*\\[nl]\s*/g, " ").trim();

function readDiagram(text: string): { boxes: Map<string, string>; arrows: Arrow[] } {
  const boxes = new Map<string, string>();
  const arrows: Arrow[] = [];
  for (const line of text.split("\n")) {
    const box = line.match(/^\s*(s\d+) \[label="((?:[^"\\]|\\.)*)", fillcolor=/);
    if (box !== null) boxes.set(box[1]!, unbroken(box[2]!));
    const arrow = line.match(/^\s*(s\d+) -> (s\d+) \[label="((?:[^"\\]|\\.)*)"/);
    if (arrow !== null && arrow[1] !== arrow[2]) arrows.push({ from: arrow[1]!, to: arrow[2]!, label: unbroken(arrow[3]!), raw: arrow[3]! });
  }
  return { boxes, arrows };
}

// The condition on a label read against the values a state and command hold: `[f1 = true]` on the command's line, or the lines of a group (`all of`, `any of`, each member on a line, a group inside a group indented) after it. Undefined where the guard is cut (`…`), which says no more than its first members.
type Group = { readonly kind: "all" | "any"; readonly members: readonly (string | Group)[] };
interface Line { readonly indent: number; readonly text: string }
function parseAt(lines: readonly Line[], at: { index: number }): string | Group {
  const { indent, text } = lines[at.index++]!;
  const heading = text.match(/^(all|any) of$/);
  if (heading === null) return text;
  const members: (string | Group)[] = [];
  while (at.index < lines.length && lines[at.index]!.indent > indent) members.push(parseAt(lines, at));
  return { kind: heading[1] as "all" | "any", members };
}
function groupHolds(group: string | Group, values: Readonly<Record<string, string>>): boolean | undefined {
  if (typeof group === "string") {
    if (group === "…") return undefined;
    const [name, shown] = group.split(" = ") as [string, string];
    return shown.split(" | ").includes(values[name]!);
  }
  const results = group.members.map(member => groupHolds(member, values));
  if (group.kind === "all") return results.includes(false) ? false : results.includes(undefined) ? undefined : true;
  return results.includes(true) ? true : results.includes(undefined) ? undefined : false;
}
function guardHolds(raw: string, values: Readonly<Record<string, string>>): boolean | undefined {
  const inline = unbroken(raw).match(/ \[(.*)\]$/)?.[1];
  if (inline !== undefined) return groupHolds(inline, values);
  const [, ...rest] = raw.split(/\\[nl]/).filter(line => line.trim() !== "");
  if (rest.length === 0) return true;
  const lines = rest.map(line => ({ indent: line.length - line.trimStart().length, text: line.trim() }));
  return groupHolds(parseAt(lines, { index: 0 }), values);
}

const table = fc.tuple(fc.constantFrom(...STEPS), fc.constantFrom(...STEPS), fc.constantFrom(...STEPS), fc.constantFrom(...STEPS));

describe("diagramMachine arrows and guards against the runner", () => {
  it("takes, for every state the runner can start from, exactly the arrow whose guard holds, to the box the runner reaches", () => {
    fc.assert(fc.property(table, rows => {
      const machine = flagMachine(rows);
      const diagram = v.diagramMachine(v.specifyMachine(machine, {}), { view: (state: { step: string }) => state.step });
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
          const holding = out.filter(arrow => guardHolds(arrow.raw, values) !== false);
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
