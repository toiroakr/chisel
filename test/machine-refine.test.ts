import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

type Phase = "draft" | "firstDone" | "secondWaiting" | "approved" | "rejected";
const Phases = ["draft", "firstDone", "secondWaiting", "approved", "rejected"] as const;

// The approval alone: two approvals in a row, a rejection at any time before the end, and a count of comments left while it is open.
const ApprovalCommand = c.variants("kind", { approveFirst: c.object({}), requestSecond: c.object({}), approveSecond: c.object({}), reject: c.object({}), comment: c.object({}), reopen: c.object({}) });
const approvalState = c.object({ phase: c.enum(Phases), comments: c.int().min(0).max(2) });
const open = (phase: any) => phase.$eq("draft").$or(phase.$eq("firstDone")).$or(phase.$eq("secondWaiting"));
const nextPhase = (state: any, command: any, reopen: boolean) => c.choose<Phase>(command.kind.$eq("approveFirst").$and(state.phase.$eq("draft")), "firstDone",
  c.choose<Phase>(command.kind.$eq("requestSecond").$and(state.phase.$eq("firstDone")), "secondWaiting",
    c.choose<Phase>(command.kind.$eq("approveSecond").$and(state.phase.$eq("secondWaiting")), "approved",
      c.choose<Phase>(command.kind.$eq("reject").$and(open(state.phase)), "rejected",
        c.choose<Phase>(command.kind.$eq("reopen").$and(state.phase.$eq("rejected")).$and(reopen ? state.comments.$gte(0) : state.comments.$gte(9)), "draft", state.phase)))));
const approval = (reopen = false) => c.machine("Approval", {
  state: approvalState, command: ApprovalCommand, initial: [{ phase: "draft", comments: 0 }],
  update: (state: any, command: any) => ({ state: {
    phase: nextPhase(state, command, reopen),
    comments: c.choose<number>(command.kind.$eq("comment").$and(open(state.phase)).$and(state.comments.$lt(2)), state.comments.$plus(1), state.comments) } }),
});

// What the purchase side needs: pending, approved or rejected.
const Outcome = c.enum(["pending", "approved", "rejected"] as const);
const OutcomeCommand = c.variants("kind", { approve: c.object({}), reject: c.object({}) });
const outcomeState = c.object({ outcome: Outcome });
const coarseApproval = c.machine("ApprovalOutcome", {
  state: outcomeState, command: OutcomeCommand, initial: [{ outcome: "pending" }],
  update: (state: any, command: any) => ({ state: { outcome:
    c.choose<"pending" | "approved" | "rejected">(command.kind.$eq("approve").$and(state.outcome.$eq("pending")), "approved",
      c.choose<"pending" | "approved" | "rejected">(command.kind.$eq("reject").$and(state.outcome.$eq("pending")), "rejected", state.outcome)) } }),
});
const coarseSpec = v.specifyMachine(coarseApproval, { terminal: (state: any) => state.outcome.$ne("pending") });

const outcomeOf = (state: any) => ({ outcome: c.choose<"pending" | "approved" | "rejected">(state.phase.$eq("approved"), "approved", c.choose<"pending" | "approved" | "rejected">(state.phase.$eq("rejected"), "rejected", "pending")) });
const refinement = (detailed = approval(), map: (state: any) => any = outcomeOf) => v.abstracts("Approval refines ApprovalOutcome", detailed as never, coarseSpec as never, { map: map as never });

// The purchase over the whole approval machine, and over the coarse one in its place.
const PurchaseCommand = c.variants("kind", { approveFirst: c.object({}), requestSecond: c.object({}), approveSecond: c.object({}), reject: c.object({}), comment: c.object({}), place: c.object({}), cancel: c.object({}) });
const Order = c.enum(["cart", "ordered", "cancelled"] as const);
const combined = (bug = false) => c.machine("Purchase", {
  state: c.object({ order: Order, phase: c.enum(Phases), comments: c.int().min(0).max(2) }), command: PurchaseCommand, initial: [{ order: "cart", phase: "draft", comments: 0 }],
  update: (state: any, command: any) => ({ state: {
    order: c.choose<"cart" | "ordered" | "cancelled">(command.kind.$eq("place").$and(state.order.$eq("cart")).$and(bug ? state.phase.$ne("rejected") : state.phase.$eq("approved")), "ordered",
      c.choose<"cart" | "ordered" | "cancelled">(command.kind.$eq("cancel").$and(state.order.$eq("cart")), "cancelled", state.order)),
    phase: nextPhase(state, command, false),
    comments: c.choose<number>(command.kind.$eq("comment").$and(open(state.phase)).$and(state.comments.$lt(2)), state.comments.$plus(1), state.comments) } }),
});
const PurchaseOverOutcome = c.variants("kind", { approve: c.object({}), reject: c.object({}), place: c.object({}), cancel: c.object({}) });
const overOutcome = (bug = false) => c.machine("PurchaseOverOutcome", {
  state: c.object({ order: Order, approval: outcomeState }), command: PurchaseOverOutcome, initial: [{ order: "cart", approval: { outcome: "pending" } }],
  update: (state: any, command: any) => ({ state: {
    order: c.choose<"cart" | "ordered" | "cancelled">(command.kind.$eq("place").$and(state.order.$eq("cart")).$and(bug ? state.approval.outcome.$ne("rejected") : state.approval.outcome.$eq("approved")), "ordered",
      c.choose<"cart" | "ordered" | "cancelled">(command.kind.$eq("cancel").$and(state.order.$eq("cart")), "cancelled", state.order)),
    approval: { outcome: c.choose<"pending" | "approved" | "rejected">(command.kind.$eq("approve").$and(state.approval.outcome.$eq("pending")), "approved",
      c.choose<"pending" | "approved" | "rejected">(command.kind.$eq("reject").$and(state.approval.outcome.$eq("pending")), "rejected", state.approval.outcome)) } } }),
});
const orderedNeedsApproval = v.invariant("ordered needs approval", (state: any) => state.order.$eq("ordered").$not().$or(state.phase.$eq("approved")));
const orderedNeedsOutcome = v.invariant("ordered needs approval", (state: any) => state.order.$eq("ordered").$not().$or(state.approval.outcome.$eq("approved")));

describe("a detailed machine checked against a coarse one", () => {
  it("held: the approval refines the outcome machine, which every terminal outcome is reached in", () => {
    const report = v.checkRefinement(refinement());
    expect(report.status).toBe("held");
    expect(report.states).toBe(15);
    expect(report.coarseStates).toBe(3);
    expect(report.unreached).toBeUndefined();
  });

  it("broken: a step the coarse machine does not allow (rejected back to pending), with the trace and the step", () => {
    const report = v.checkRefinement(refinement(approval(true)));
    expect(report.status).toBe("broken");
    expect(report.failure).toBe("unsound step");
    expect(report.counterexample!.commands).toStrictEqual([{ kind: "reject" }, { kind: "reopen" }]);
    expect(report.counterexample!.steps.at(-1)).toMatchObject({ before: { phase: "rejected" }, after: { phase: "draft" } });
    expect(report.counterexample!.coarse).toStrictEqual({ before: { outcome: "rejected" }, after: { outcome: "pending" } });
    expect(report.reason).toContain("no command of ApprovalOutcome does");
  });

  it("broken as not total: a reachable detailed state the map takes to no coarse state", () => {
    const partial = (state: any) => ({ outcome: c.choose<string>(state.phase.$eq("approved"), "approved", c.choose<string>(state.phase.$eq("rejected"), "rejected", c.choose<string>(state.phase.$eq("secondWaiting"), "waiting", "pending"))) });
    const report = v.checkRefinement(refinement(approval(), partial));
    expect(report.status).toBe("broken");
    expect(report.failure).toBe("not total");
    expect(report.counterexample!.commands.map(command => (command as { kind: string }).kind)).toStrictEqual(["approveFirst", "requestSecond"]);
    expect(report.reason).toContain("maps to no coarse state");
  });

  it("broken at a start the coarse machine does not start from", () => {
    const shifted = (state: any) => ({ outcome: c.choose<"pending" | "approved" | "rejected">(state.phase.$eq("draft"), "approved", "pending") });
    const report = v.checkRefinement(refinement(approval(), shifted));
    expect(report.status).toBe("broken");
    expect(report.failure).toBe("start");
    expect(report.counterexample!.commands).toStrictEqual([]);
  });

  it("broken: a terminal outcome of the coarse machine no reachable detailed state maps to", () => {
    const unrejectable = c.machine("NoReject", {
      state: approvalState, command: ApprovalCommand, initial: [{ phase: "draft", comments: 0 }],
      update: (state: any, command: any) => ({ state: { phase: c.choose<Phase>(command.kind.$eq("approveFirst").$and(state.phase.$eq("draft")), "firstDone", c.choose<Phase>(command.kind.$eq("requestSecond").$and(state.phase.$eq("firstDone")), "secondWaiting",
        c.choose<Phase>(command.kind.$eq("approveSecond").$and(state.phase.$eq("secondWaiting")), "approved", state.phase))), comments: state.comments } }),
    });
    const report = v.checkRefinement(refinement(unrejectable as never));
    expect(report.status).toBe("broken");
    expect(report.failure).toBe("outcome");
    expect(report.unreached).toStrictEqual([{ outcome: "rejected" }]);
  });

  it("explores the process dying where the specification says crashes, so a state reached only by a death is mapped", () => {
    const Half = c.enum(["start", "half", "done"] as const);
    const twoWrites = c.machine("TwoWrites", {
      state: c.object({ at: Half }), command: c.variants("kind", { go: c.object({}) }), initial: [{ at: "start" }],
      update: (state: any) => c.choose<any>(state.at.$eq("start"), { effects: [c.effect("a", { at: "half" }), c.effect("b", { at: "done" }, { failure: { at: "start" } })] }, { state: { at: state.at } }),
    } as never);
    const coarse = c.machine("Two", { state: c.object({ at: c.enum(["start", "done"] as const) }), command: c.variants("kind", { go: c.object({}) }), initial: [{ at: "start" }], update: () => ({ state: { at: "done" } }) } as never);
    const map = (state: any) => ({ at: c.choose<string>(state.at.$eq("done"), "done", c.choose<string>(state.at.$eq("start"), "start", "unmapped")) });
    const without = v.checkRefinement(v.abstracts("plain", v.specifyMachine(twoWrites as never) as never, coarse as never, { map: map as never }));
    const crashing = v.checkRefinement(v.abstracts("crashing", v.specifyMachine(twoWrites as never, { crashes: true }) as never, coarse as never, { map: map as never }));
    expect(without.reason).toBeUndefined();
    expect(without.status).toBe("held");
    expect(crashing.status).toBe("broken");
    expect(crashing.failure).toBe("not total");
  });

  it("holds a start past the state budget to the start obligations too", () => {
    const base = approval();
    const twoStarts = { ...base, initial: [{ phase: "draft", comments: 0 }, { phase: "approved", comments: 0 }] };
    const report = v.checkRefinement(refinement(twoStarts as never), { maxStates: 1 });
    expect(report.status).toBe("broken");
    expect(report.failure).toBe("start");
  });

  it("is undetermined, never held, where a limit cuts the search", () => {
    const report = v.checkRefinement(refinement(), { maxStates: 5 });
    expect(report.status).toBe("undetermined");
    expect(report.reason).toContain("maxStates");
    expect(v.checkRefinement(refinement(), { maxDepth: 2 }).status).toBe("undetermined");
  });

  it("is undetermined where the commands were not all enumerated", () => {
    const wide = c.machine("Counter", {
      state: c.object({ n: c.int().min(0).max(2) }), command: c.variants("kind", { add: c.object({ by: c.int().min(0).max(1000000) }) }), initial: [{ n: 0 }],
      update: (state: any) => ({ state: { n: state.n } }),
    });
    const trivial = v.abstracts("Counter is a point", wide as never, wide as never, { map: ((state: any) => ({ n: state.n })) as never });
    const report = v.checkRefinement(trivial, { domainLimit: 8 });
    expect(report.status).toBe("undetermined");
    expect(report.reason).toContain("not all enumerated");
  });
});

describe("a larger machine over the coarse machine", () => {
  const options = { maxStates: 1000 };
  const assumption = () => v.assumes("approval", refinement());
  const overSpec = (bug = false, assumed: readonly ReturnType<typeof v.assumes>[] = [assumption()]) =>
    v.specifyMachine(overOutcome(bug) as never, { invariants: [orderedNeedsOutcome], assumes: assumed as never });

  it("gives the same answer as the combined machine with fewer states, held and broken", () => {
    const whole = v.checkMachine(v.specifyMachine(combined() as never, { invariants: [orderedNeedsApproval] }), options);
    const coarse = v.checkMachine(overSpec(), options);
    expect(whole.status).toBe("held");
    expect(coarse.status).toBe("held");
    expect(whole.states).toBe(33);
    expect(coarse.states).toBe(7);
    const wholeBug = v.checkMachine(v.specifyMachine(combined(true) as never, { invariants: [orderedNeedsApproval] }), options);
    const coarseBug = v.checkMachine(overSpec(true), options);
    expect(wholeBug.status).toBe("broken");
    expect(coarseBug.status).toBe("broken");
    expect(wholeBug.counterexample!.reason).toBe(coarseBug.counterexample!.reason);
  });

  it("carries the refinement answer, so a held is never unconditional", () => {
    const report = v.checkMachine(overSpec(), options);
    expect(report.assumes).toStrictEqual([{ field: "approval", name: "Approval refines ApprovalOutcome", detailed: "Approval", coarse: "ApprovalOutcome", status: "held", states: 15 }]);
  });

  it("turns a held into undetermined where the approval does not refine the coarse machine", () => {
    const report = v.checkMachine(overSpec(false, [v.assumes("approval", refinement(approval(true)))]), options);
    expect(report.status).toBe("undetermined");
    expect(report.reason).toContain("held only if Approval refines ApprovalOutcome");
    expect(report.reason).toContain("answered broken");
    expect(report.assumes![0]!.status).toBe("broken");
    expect(report.assumes![0]!.counterexample!.commands).toStrictEqual([{ kind: "reject" }, { kind: "reopen" }]);
  });

  it("turns a held into undetermined where the refinement was left out, and says it was not run", () => {
    const report = v.checkMachine(overSpec(), { ...options, refinements: false });
    expect(report.status).toBe("undetermined");
    expect(report.assumes![0]!.status).toBe("not run");
    expect(report.reason).toContain("was not checked");
  });

  it("leaves a broken as it is, with the answer beside it", () => {
    const report = v.checkMachine(overSpec(true, [v.assumes("approval", refinement(approval(true)))]), options);
    expect(report.status).toBe("broken");
    expect(report.assumes![0]!.status).toBe("broken");
  });

  it("carries it through sampled starts and mutants too", () => {
    const mutated = v.checkMachine(overSpec(), { ...options, mutate: true });
    expect(mutated.assumes![0]!.status).toBe("held");
    expect(mutated.mutants!.length).toBeGreaterThan(0);
  });

  it("is refused where the field is not in the state", () => {
    expect(() => v.specifyMachine(overOutcome() as never, { assumes: [v.assumes("sign-off", refinement())] as never })).toThrow("no state field sign-off");
  });

  it("is refused where the field cannot hold the coarse machine's states", () => {
    const wrong = c.machine("Wrong", { state: c.object({ order: Order, approval: c.object({ outcome: c.enum(["open", "done"] as const) }) }), command: PurchaseOverOutcome, initial: [{ order: "cart", approval: { outcome: "open" } }],
      update: (state: any) => ({ state: { order: state.order, approval: state.approval } }) });
    expect(() => v.specifyMachine(wrong as never, { assumes: [assumption()] as never })).toThrow("does not hold a state of ApprovalOutcome");
  });

  it("still finds a broken step on the boundary of a limit", () => {
    const report = v.checkRefinement(refinement(approval(true)), { maxDepth: 2 });
    expect(report.status).toBe("broken");
    expect(report.failure).toBe("unsound step");
  });

  it("accepts a field every case of a sum state declares", () => {
    const Sum = c.variants("phase", { open: c.object({ approval: outcomeState }), closed: c.object({ approval: outcomeState }) });
    const sum = c.machine("Sum", { state: Sum, command: PurchaseOverOutcome, initial: [{ phase: "open", approval: { outcome: "pending" } }], update: (state: any) => ({ state }) } as never);
    expect(() => v.specifyMachine(sum as never, { assumes: [assumption()] as never })).not.toThrow();
  });

  it("is refused by the engines that would report a result without it", async () => {
    const spec = overSpec();
    expect(() => v.checkInterleavings(spec, { copies: [{ kind: "cancel" }] as never })).toThrow("does not check the refinement");
    expect(() => v.toTla(spec)).toThrow("does not check the refinement");
    await expect(v.checkMachineTla(spec)).rejects.toThrow("does not check the refinement");
    await expect(v.proveMachine(spec)).rejects.toThrow("does not check the refinement");
  });

  it("changes nothing for a machine that does not use it", () => {
    const report = v.checkMachine(v.specifyMachine(combined() as never, { invariants: [orderedNeedsApproval] }), options);
    expect(report.assumes).toBeUndefined();
    expect(report.states).toBe(33);
  });
});
