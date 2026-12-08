import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { orderMachine } from "../examples/order-machine.js";
import { orderSpecification } from "../examples/order-machine.spec.js";

type Order = typeof orderMachine.initial[number];

const byPhase = (state: Order) => state.phase;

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

describe("diagramMachine", () => {
  it("draws the reachable states folded by a view as a Mermaid state diagram", () => {
    const diagram = v.diagramMachine(orderSpecification, { view: byPhase });
    expect(diagram.status).toBe("drawn");
    if (diagram.status !== "drawn") return;
    expect(diagram.text.startsWith("stateDiagram-v2\n")).toBe(true);
    expect(diagram.nodes).toBe(2);
    expect(diagram.text).toContain('state "draft" as s0');
    expect(diagram.text).toContain('state "issued" as s1');
    expect(diagram.text).toContain("[*] --> s0");
    // submit emits allocate, so the run ends in issued; its precondition is not declared, so the label is the command alone.
    expect(diagram.text).toContain("s0 --> s1: submit");
    // receive keeps the phase but changes the received count: it is a loop on issued, labelled with its precondition in words.
    expect(diagram.text).toMatch(/s1 --> s1: receive .*phase == ['"]issued/);
  });

  it("leaves a command that changes nothing out, and draws it with showRefusals", () => {
    const quiet = v.diagramMachine(orderSpecification, { view: byPhase });
    const loud = v.diagramMachine(orderSpecification, { view: byPhase, showRefusals: true });
    if (quiet.status !== "drawn" || loud.status !== "drawn") throw new Error("expected both drawn");
    expect(quiet.text).not.toContain("s0 --> s0");
    expect(loud.text).toContain("s0 --> s0: allocate");
    expect(loud.text).toContain("no change");
  });

  it("draws each state as it is when there is no view and the machine is small", () => {
    const diagram = v.diagramMachine(orderSpecification);
    if (diagram.status !== "drawn") throw new Error("expected drawn");
    expect(diagram.nodes).toBe(4);
    expect(diagram.text).toContain('state "phase=issued, ordered=2, received=1" as');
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
    expect(diagram.text).toContain("classDef violated");
    expect(diagram.text).toContain("class s1 violated");
    expect(diagram.text).toContain("s0 --> s1: counterexample 1: submit");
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
    expect(diagram.text).toContain('state "none" as s0');
    expect(diagram.text).toContain('state "done" as s1');
    expect(diagram.text).toContain("s0 --> s1: run");
    expect(diagram.text).toContain("s0 --> s0: run, script failed");
  });
});
