import { Decimal } from "decimal.js";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { fromItf, toItf } from "../src/itf.js";

const Status = c.enum(["created", "paid", "shipped"] as const);
const State = c.object({ status: Status, charged: c.boolean() });
const Command = c.variants("type", { pay: c.object({}), ship: c.object({}) });
type Order = c.Infer<typeof State>;
type OrderCommand = c.Infer<typeof Command>;

const pay: OrderCommand = { type: "pay" };
const ship: OrderCommand = { type: "ship" };
const created: Order = { status: "created", charged: false };

// paying charges the card and then marks the order paid, so a failure in between leaves a charged order that is still created
const orders = c.machine("order flow", {
  state: State, command: Command, initial: [created],
  update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
    pay: () => ({
      effects: [
        c.effect("charge", { status: state.status, charged: true }),
        c.effect("markPaid", { status: c.choose<Order["status"]>(state.status.$eq("created"), "paid", state.status), charged: true }),
      ],
    }),
    ship: () => ({ state: { status: c.choose<Order["status"]>(state.status.$eq("paid"), "shipped", state.status), charged: state.charged } }),
  } as never),
});

const flow = v.specifyMachine(orders, {
  requires: { pay: state => state.status.$eq("created"), ship: state => state.status.$eq("paid") },
});

// The production code: a service over a store, with the store's failures and the process dying injected by the test
class OrderService {
  status: Order["status"];
  charged: boolean;
  completed = 0;
  failing: string | undefined;
  diesAfter: number | undefined;
  constructor(state: Order, private readonly rules: { readonly shipsBeforePayment?: boolean; readonly paysAnyOrder?: boolean; readonly forgetsChargeOnFailure?: boolean } = {}) {
    this.status = state.status;
    this.charged = state.charged;
  }
  private write(name: string, apply: () => void) {
    if (this.failing === name) throw new Error(`${name} failed`);
    apply();
    this.completed++;
    this.dieIfDue();
  }
  private dieIfDue() { if (this.diesAfter === this.completed) throw new Error("process died"); }
  async pay() {
    if (this.status !== "created" && !this.rules.paysAnyOrder) throw new Error("order is not awaiting payment");
    this.dieIfDue();
    try {
      this.write("charge", () => { this.charged = true; });
      this.write("markPaid", () => { if (this.status === "created" || this.rules.paysAnyOrder) this.status = "paid"; });
    } catch (error) {
      if (this.rules.forgetsChargeOnFailure) this.charged = false;
      throw error;
    }
  }
  async ship() {
    if (this.status !== "paid" && !this.rules.shipsBeforePayment) throw new Error("order is not paid");
    this.status = "shipped";
  }
  snapshot(): Order { return { status: this.status, charged: this.charged }; }
}

function subjectOf(rules: ConstructorParameters<typeof OrderService>[1] = {}) {
  const log: { resets: Order[]; sequences: OrderCommand[][]; runs: { command: OrderCommand; faults: readonly v.ReplayFault<OrderCommand>[] }[] } = { resets: [], sequences: [], runs: [] };
  let service = new OrderService(created, rules);
  const subject: v.MachineSubject<Order, OrderCommand> = {
    reset: state => { log.resets.push(state); log.sequences.push([]); service = new OrderService(state, rules); },
    run: async (command, faults) => {
      log.runs.push({ command, faults }); log.sequences.at(-1)!.push(command);
      service.failing = undefined;
      service.diesAfter = undefined;
      service.completed = 0;
      for (const fault of faults) {
        if (fault.kind === "fails") service.failing = fault.effect;
        else service.diesAfter = fault.after;
      }
      await (command.type === "pay" ? service.pay() : service.ship());
    },
    read: () => service.snapshot(),
  };
  return { subject, log };
}

describe("replaying a machine against the production code", () => {
  it("replays a command containing negative zero", async () => {
    const machine = c.machine("signed zero command", {
      state: c.literal(false),
      command: c.int().min(0).max(0),
      initial: [false],
      update: state => ({ state }),
    });
    const issued: number[] = [];
    expect(await v.replayMachine(machine, {
      reset: () => undefined,
      run: command => { issued.push(command); },
      read: () => false as const,
    }, { faults: false })).toMatchObject({ status: "passed" });
    expect(issued.some(command => Object.is(command, -0))).toBe(true);
  });

  it("retains an initialFrom schema containing only negative zero", async () => {
    const schema = c.literal(-0);
    const machine = c.machine("signed zero start", {
      state: schema, initialFrom: { schema }, command: c.literal("noop"),
      update: state => ({ state }),
    });
    const seen: number[] = [];
    let state: 0 = 0;
    expect(await v.replayMachine(machine, {
      reset: start => { state = start; seen.push(start); }, run: () => {}, read: () => state,
    })).toMatchObject({ status: "passed", states: 1 });
    expect(seen.some(start => Object.is(start, -0))).toBe(true);
  });

  it("passes when the service agrees with the machine after every command in every state", async () => {
    const { subject, log } = subjectOf();
    const report = await v.replayMachine(flow, subject, { faults: false });
    expect(report).toMatchObject({ status: "passed", states: 3, replayed: 6 });
    expect(log.resets).toHaveLength(6);
  });

  it("replays every command after the shortest way to each state, including the ones that only come back to a state already seen", async () => {
    const { subject, log } = subjectOf();
    await v.replayMachine(flow, subject, { faults: false });
    expect(log.sequences).toStrictEqual([
      [pay], [ship],
      [pay, pay], [pay, ship],
      [pay, ship, pay], [pay, ship, ship],
    ]);
  });

  it("reports the shortest sequence after which the service and the machine disagree, with both states", async () => {
    const { subject } = subjectOf({ shipsBeforePayment: true });
    expect(await v.replayMachine(flow, subject, { faults: false })).toMatchObject({
      status: "failed", replayed: 2,
      failure: {
        start: created,
        steps: [{ command: ship, expected: created, actual: { status: "shipped", charged: false } }],
        reason: 'After ship the machine reaches {"status":"created","charged":false} but the subject reads {"status":"shipped","charged":false}',
      },
    });
  });

  it("finds a disagreement that only shows when a command is replayed from a state where the machine leaves it as it is", async () => {
    const { subject } = subjectOf({ paysAnyOrder: true });
    expect(await v.replayMachine(flow, subject, { faults: false })).toMatchObject({
      status: "failed",
      failure: { steps: [{ command: pay }, { command: ship }, { command: pay, expected: { status: "shipped", charged: true }, actual: { status: "paid", charged: true } }] },
    });
  });

  it("accepts a service that refuses a command with a throw or with no change where the precondition is false", async () => {
    const throwing = subjectOf().subject;
    expect((await v.replayMachine(flow, throwing, { faults: false })).status).toBe("passed");
    const quiet: v.MachineSubject<Order, OrderCommand> = { ...throwing, run: async (command, faults) => { try { await throwing.run(command, faults); } catch { /* refused without a throw */ } } };
    expect((await v.replayMachine(flow, quiet, { faults: false })).status).toBe("passed");
  });

  it("fails when the service throws although the precondition of the command holds", async () => {
    const { subject } = subjectOf();
    const broken: v.MachineSubject<Order, OrderCommand> = { ...subject, run: async command => { if (command.type === "pay") throw new Error("store unavailable"); } };
    expect(await v.replayMachine(flow, broken, { faults: false })).toMatchObject({
      status: "failed",
      failure: { steps: [{ command: pay, threw: "store unavailable" }], reason: 'pay threw "store unavailable" although the machine runs it' },
    });
  });

  it("fails when the state read back is not a state of the machine", async () => {
    const { subject } = subjectOf();
    const odd: v.MachineSubject<Order, OrderCommand> = { ...subject, read: () => ({ status: "lost", charged: false }) as never };
    const report = await v.replayMachine(flow, odd, { faults: false });
    expect(report.status).toBe("failed");
    expect(report.failure?.reason).toContain("After pay the subject reads a state the machine does not allow");
  });

  it("tells the service which effect to fail, and replays the state a failed effect leaves behind", async () => {
    const { subject, log } = subjectOf();
    const report = await v.replayMachine(flow, subject);
    expect(report).toMatchObject({ status: "passed", states: 4 });
    expect(log.runs.map(run => run.faults).filter(faults => faults.length > 0)).toContainEqual([{ kind: "fails", effect: "markPaid", index: 1, command: pay, step: 0 }]);
    expect(log.resets).toContainEqual(created);
  });

  it("replays only the runs where every effect succeeds when asked not to inject faults", async () => {
    const { subject, log } = subjectOf();
    expect(await v.replayMachine(flow, subject, { faults: false })).toMatchObject({ states: 3 });
    expect(log.runs.every(run => run.faults.length === 0)).toBe(true);
  });

  it("finds the drift a failed effect exposes", async () => {
    const { subject } = subjectOf({ forgetsChargeOnFailure: true });
    expect(await v.replayMachine(flow, subject)).toMatchObject({
      status: "failed",
      failure: { steps: [{
        command: pay, faults: [{ kind: "fails", effect: "markPaid" }],
        expected: { status: "created", charged: true }, actual: { status: "created", charged: false },
      }] },
    });
  });

  it("accepts a throw from a run in which a command the machine emitted has a false precondition", async () => {
    const Phase = c.enum(["draft", "approved", "issued"] as const);
    const Flow = c.object({ phase: Phase });
    type Phased = c.Infer<typeof Flow>;
    const Steps = c.variants("type", { submit: c.object({}), allocate: c.object({}) });
    const fulfilment = c.machine("fulfilment", {
      state: Flow, command: Steps, initial: [{ phase: "draft" as const }],
      update: (state, command) => c.matchValue<typeof Steps, never>(Steps, command, {
        submit: () => ({ state: { phase: c.choose<Phased["phase"]>(state.phase.$eq("draft"), "approved", state.phase) }, commands: [{ type: "allocate" as const }] }),
        allocate: () => ({ state: { phase: c.choose<Phased["phase"]>(state.phase.$eq("approved"), "issued", state.phase) } }),
      } as never),
    });
    const specification = v.specifyMachine(fulfilment, { requires: { allocate: state => state.phase.$eq("approved") } });
    let phase: Phased["phase"] = "draft";
    const subject: v.MachineSubject<Phased, c.Infer<typeof Steps>> = {
      reset: state => { phase = state.phase; },
      run: command => {
        if (command.type === "allocate") { if (phase === "approved") phase = "issued"; return; }
        if (phase === "issued") throw new Error("nothing left to allocate");
        if (phase === "draft") phase = "approved";
        phase = "issued";
      },
      read: () => ({ phase }),
    };
    expect(await v.replayMachine(specification, subject, { faults: false })).toMatchObject({ status: "passed" });
  });

  it("tells the service when the process dies, after how many effects, and replays the state it leaves", async () => {
    const { subject, log } = subjectOf();
    const crashing = v.specifyMachine(orders, {
      requires: { pay: state => state.status.$eq("created"), ship: state => state.status.$eq("paid") }, crashes: true,
    });
    expect(await v.replayMachine(crashing, subject)).toMatchObject({ status: "passed" });
    expect(log.runs.flatMap(run => run.faults)).toContainEqual({ kind: "dies", after: 1, command: pay, step: 0 });
  });

  it("tells apart the occurrences of an emitted command that fail, by the step each belongs to", async () => {
    const Count = c.object({ n: c.int().min(0).max(2) });
    const Steps = c.variants("type", { start: c.object({}), bump: c.object({}) });
    type Counted = c.Infer<typeof Count>;
    const counting = c.machine("counting", {
      state: Count, command: Steps, initial: [{ n: 0 }],
      update: (state, command) => c.matchValue<typeof Steps, never>(Steps, command, {
        start: () => ({ state: { n: state.n }, commands: [{ type: "bump" as const }, { type: "bump" as const }] }),
        bump: () => ({ effects: [c.effect<Counted>("write", { n: c.choose<number>(state.n.$lt(2), state.n.$plus(1), state.n) }, { failure: { n: 0 } })] }),
      } as never),
    });
    let current: Counted = { n: 0 };
    const seen: (readonly v.ReplayFault<c.Infer<typeof Steps>>[])[] = [];
    const subject: v.MachineSubject<Counted, c.Infer<typeof Steps>> = {
      reset: state => { current = state; },
      run: (command, faults) => {
        seen.push(faults);
        // only `bump` writes, and `start` is step 0, so its first emitted bump is step 1
        let step = command.type === "start" ? 1 : 0;
        current = c.runMachine(counting, current, command, { fails: () => { const here = step++; return faults.some(fault => fault.kind === "fails" && fault.step === here); } }).state;
      },
      read: () => current,
    };
    expect(await v.replayMachine(counting, subject)).toMatchObject({ status: "passed" });
    expect(seen.filter(faults => faults.length === 1).map(faults => faults[0]!.kind === "fails" ? faults[0]!.step : -1).sort()).toContain(1);
    expect(seen.some(faults => faults.some(fault => fault.kind === "fails" && fault.step === 2))).toBe(true);
  });

  it("gives reset a state of its own, so a subject that changes it in place cannot corrupt the starts of later replays", async () => {
    const { subject } = subjectOf();
    const inPlace: v.MachineSubject<Order, OrderCommand> = {
      ...subject,
      reset: async state => { await subject.reset(state); (state as { charged: boolean }).charged = true; },
    };
    expect(await v.replayMachine(flow, inPlace, { faults: false })).toMatchObject({ status: "passed", states: 3 });
  });

  it("gives reset its own copy of a decimal too, since its digits can be changed in place", async () => {
    const Balance = c.object({ amount: c.decimal(2) });
    const Touch = c.variants("type", { touch: c.object({}) });
    type Held = c.Infer<typeof Balance>;
    const balance = c.machine("balance", {
      state: Balance, command: Touch, initial: [{ amount: new Decimal("1.5") }],
      update: state => ({ state: { amount: state.amount } }),
    });
    let held: Held = { amount: new Decimal(0) };
    const subject: v.MachineSubject<Held, c.Infer<typeof Touch>> = {
      reset: state => { held = { amount: new Decimal(state.amount) }; (state.amount as unknown as { d: number[] }).d[0] = 7; },
      run: () => undefined,
      read: () => held,
    };
    expect(await v.replayMachine(balance, subject)).toMatchObject({ status: "passed", replayed: 1 });
  });

  it("does not enumerate failure outcomes when faults are off, so an outcomes limit of one is enough", async () => {
    const { subject } = subjectOf();
    expect(await v.replayMachine(flow, subject, { faults: false, maxOutcomes: 1 })).toMatchObject({ status: "passed" });
  });

  it("takes two states with the same fields in another order as one state", async () => {
    const Tags = c.object({ tags: c.record(c.int().min(0).max(2)) });
    const Reorder = c.variants("type", { reorder: c.object({}) });
    const tagged = c.machine("tagged", {
      state: Tags, command: Reorder, initial: [{ tags: { a: 1, b: 2 } }],
      update: () => ({ state: { tags: { b: 2, a: 1 } } }),
    });
    let current: c.Infer<typeof Tags> = { tags: {} };
    const subject: v.MachineSubject<c.Infer<typeof Tags>, c.Infer<typeof Reorder>> = { reset: state => { current = state; }, run: () => undefined, read: () => current };
    expect(await v.replayMachine(tagged, subject, { maxStates: 1 })).toMatchObject({ status: "passed", states: 1 });
  });

  it("accepts a machine in place of its specification", async () => {
    const { subject } = subjectOf();
    const quiet: v.MachineSubject<Order, OrderCommand> = { ...subject, run: async (command, faults) => { try { await subject.run(command, faults); } catch { /* no precondition says it must throw */ } } };
    expect((await v.replayMachine(orders, quiet, { faults: false })).status).toBe("passed");
  });

  it("is undetermined when the replays exceed the limit", async () => {
    const { subject } = subjectOf();
    expect(await v.replayMachine(flow, subject, { maxReplays: 2 })).toMatchObject({
      status: "undetermined", replayed: 2, reason: "Reached maxReplays (2) before replaying every sequence",
    });
  });

  it("is undetermined when the exploration reaches its own limit", async () => {
    const { subject } = subjectOf();
    expect(await v.replayMachine(flow, subject, { maxStates: 1, faults: false })).toMatchObject({
      status: "undetermined", reason: "Reached maxStates (1) before exploring every reachable state",
    });
  });

  it("leaves a throw from reset or read to the caller, since the harness and not the service is broken", async () => {
    const { subject } = subjectOf();
    await expect(v.replayMachine(flow, { ...subject, reset: () => { throw new Error("fake store unavailable"); } })).rejects.toThrow("fake store unavailable");
    await expect(v.replayMachine(flow, { ...subject, read: () => { throw new Error("cannot read"); } })).rejects.toThrow("cannot read");
  });

  it("refuses a subject without reset, run or read", async () => {
    const { subject } = subjectOf();
    for (const name of ["reset", "run", "read"] as const) {
      await expect(v.replayMachine(flow, { ...subject, [name]: undefined } as never)).rejects.toThrow(`The subject has no ${name} function`);
    }
  });

  it("answers undetermined, with the reason checkMachine gives, when initialFrom holds more starts than domainLimit", async () => {
    const level = c.int().min(0).max(2);
    const threeStarts = c.machine("three starts", {
      state: level,
      initialFrom: { schema: level },
      command: c.literal("noop"),
      update: previous => ({ state: previous }),
    });
    let current = 0;
    const subject = { reset: (start: number) => { current = start; }, run: () => {}, read: () => current };
    const checked = v.checkMachine(v.specifyMachine(threeStarts, {}), { domainLimit: 2 });
    expect(checked.status).toBe("undetermined");
    expect(await v.replayMachine(threeStarts, subject, { domainLimit: 4 })).toStrictEqual({ status: "passed", replayed: 4, states: 4 });
    const replayed = await v.replayMachine(threeStarts, subject, { domainLimit: 2 });
    expect(replayed).toStrictEqual({ status: "undetermined", replayed: 0, states: 0, reason: checked.reason });
    expect(replayed.reason).toContain("more than domainLimit (2)");
  });

  it("refuses a limit that is not a positive safe integer and a faults option that is not a boolean", async () => {
    const { subject } = subjectOf();
    for (const name of ["maxReplays", "maxStates", "maxCommands", "maxOutcomes", "domainLimit"] as const) {
      for (const bad of [0, -1, 1.5, Number.NaN]) {
        await expect(v.replayMachine(flow, subject, { [name]: bad })).rejects.toThrow(`${name} must be a positive safe integer`);
      }
    }
    await expect(v.replayMachine(flow, subject, { faults: "no" as never })).rejects.toThrow("faults must be a boolean");
  });
});

describe("replaying recorded ITF traces against the production code", () => {
  const paid: Order = { status: "paid", charged: true };
  const shipped: Order = { status: "shipped", charged: true };
  const traceOf = (states: Order[]) => toItf({ start: states[0], steps: states.slice(1).map(after => ({ after })) });
  // Quint's --mbt writes the action into the state reached by it
  const named = (document: ReturnType<typeof traceOf>, actions: (string | undefined)[]) => ({
    ...document, vars: [...document.vars, "mbt::actionTaken"],
    states: document.states.map((state, index) => actions[index] === undefined ? state : { ...state, "mbt::actionTaken": actions[index] }),
  });

  it("passes a recorded run of the machine", async () => {
    const { subject, log } = subjectOf();
    const report = await v.replayMachine(flow, subject, { traces: [fromItf(named(traceOf([created, paid, shipped]), [undefined, "pay", "ship"]))] });
    expect(report).toStrictEqual({ status: "passed", replayed: 1, states: 3 });
    expect(log.sequences).toStrictEqual([[pay, ship]]);
  });

  it("reads the text of a document and the command the state names, with the variables Quint adds left out of the state", async () => {
    const { subject, log } = subjectOf();
    const text = JSON.stringify(named(traceOf([created, paid, shipped]), [undefined, "pay", "ship"]));
    expect(await v.replayMachine(flow, subject, { traces: [fromItf(text)] })).toMatchObject({ status: "passed" });
    expect(log.sequences).toStrictEqual([[pay, ship]]);
  });

  it("fails against a subject with a bug, naming the step", async () => {
    const { subject } = subjectOf({ shipsBeforePayment: true });
    const report = await v.replayMachine(flow, subject, { traces: [fromItf(named(traceOf([created, created]), [undefined, "ship"]))] });
    expect(report).toMatchObject({ status: "failed", failure: { trace: 0, start: created,
      reason: 'After ship the machine reaches {"status":"created","charged":false} but the subject reads {"status":"shipped","charged":false}' } });
  });

  it("fails when a state of the trace is not what the machine's update gives", async () => {
    const { subject, log } = subjectOf();
    const report = await v.replayMachine(flow, subject, { traces: [fromItf(named(traceOf([created, shipped]), [undefined, "pay"]))] });
    expect(report).toMatchObject({ status: "failed", failure: { reason: expect.stringContaining("Trace 0, step 1: the machine does not reach") } });
    expect(log.runs).toHaveLength(0);
  });

  it("is undetermined for a command or a state the machine does not have", async () => {
    const { subject } = subjectOf();
    expect(await v.replayMachine(flow, subject, { traces: [fromItf(named(traceOf([created, paid]), [undefined, "refund"]))] }))
      .toMatchObject({ status: "undetermined", reason: expect.stringContaining('"refund" is not of the machine') });
    expect(await v.replayMachine(flow, subject, { traces: [fromItf(named(traceOf([created, paid]), [undefined, ""]))] }))
      .toMatchObject({ status: "undetermined", reason: expect.stringContaining('"" is not of the machine') });
    expect(await v.replayMachine(flow, subject, { traces: [fromItf(traceOf([created, paid]))] })).toMatchObject({ status: "undetermined" });
    const lost = toItf({ start: created, steps: [{ after: { status: "lost", charged: false } }] });
    expect(await v.replayMachine(flow, subject, { traces: [fromItf(lost)] })).toMatchObject({ status: "undetermined", reason: expect.stringContaining("state is not of the machine") });
  });


  it("names the trace that fails and counts the traces replayed", async () => {
    const good = fromItf(named(traceOf([created, paid]), [undefined, "pay"]));
    const bad = fromItf(named(traceOf([created, created]), [undefined, "ship"]));
    const report = await v.replayMachine(flow, subjectOf({ shipsBeforePayment: true }).subject, { traces: [good, bad] });
    expect(report).toMatchObject({ status: "failed", replayed: 2, failure: { trace: 1, reason: expect.stringContaining("After ship") } });
  });

  it("fails where the subject throws although the machine runs the command, and keeps what it threw", async () => {
    const subject = { ...subjectOf().subject, run: async () => { throw new Error("boom"); } };
    const report = await v.replayMachine(flow, subject, { traces: [fromItf(named(traceOf([created, paid]), [undefined, "pay"]))] });
    expect(report).toMatchObject({ status: "failed", failure: { steps: [{ threw: "boom" }], reason: expect.stringContaining("pay threw") } });
  });

  it("replays a trace from any state of the machine, not only an initial one", async () => {
    const { subject, log } = subjectOf();
    const report = await v.replayMachine(flow, subject, { traces: [fromItf(named(traceOf([paid, shipped]), [undefined, "ship"]))] });
    expect(report).toMatchObject({ status: "passed" });
    expect(log.resets).toStrictEqual([paid]);
  });

  it("is undetermined for an empty list of traces, since nothing was replayed", async () => {
    expect(await v.replayMachine(flow, subjectOf().subject, { traces: [] })).toMatchObject({ status: "undetermined", reason: "no traces" });
  });
});

describe("calibrating the replay of recorded traces", () => {
  const paid: Order = { status: "paid", charged: true };
  const shipped: Order = { status: "shipped", charged: true };
  const named = () => {
    const document = toItf({ start: created, steps: [{ after: paid }, { after: shipped }] });
    return fromItf({ ...document, vars: [...document.vars, "mbt::actionTaken"],
      states: document.states.map((state, index) => index === 0 ? state : { ...state, "mbt::actionTaken": index === 1 ? "pay" : "ship" }) });
  };

  it("is rejected for every change when the subject reads every field back, and the report holds no gap", async () => {
    const report = await v.replayMachine(flow, subjectOf().subject, { traces: [named()], calibrate: true });
    expect(report).toMatchObject({ status: "passed", calibration: { status: "calibrated", gaps: [], skipped: [] } });
    expect(report.calibration!.checked).toBeGreaterThan(0);
  });

  it("names the field, the trace and the step where the subject reads one field back as a constant", async () => {
    const { subject } = subjectOf();
    const blind: v.MachineSubject<Order, OrderCommand> = { ...subject, read: async () => ({ ...(await subject.read()), charged: true }) };
    const { status, calibration } = await v.replayMachine(flow, blind, { traces: [named()], calibrate: true });
    expect(status).toBe("passed");
    expect(calibration!.status).toBe("gaps");
    expect(calibration!.checked).toBe(9);
    expect(calibration!.gaps.map(gap => [gap.trace, gap.step, gap.path, gap.from, gap.to])).toStrictEqual([[0, 1, "charged", true, false], [0, 2, "charged", true, false]]);
  });

  it("keeps the report of a replay without the option exactly as before", async () => {
    expect(await v.replayMachine(flow, subjectOf().subject, { traces: [named()] })).toStrictEqual({ status: "passed", replayed: 1, states: 3 });
  });

  it("does not calibrate a trace that is undetermined, and says why", async () => {
    const lost = fromItf(toItf({ start: created, steps: [{ after: paid }] }));
    const { status, calibration } = await v.replayMachine(flow, subjectOf().subject, { traces: [lost, named()], calibrate: true });
    expect(status).toBe("undetermined");
    expect(calibration).toMatchObject({ status: "undetermined", skipped: [{ trace: 0, reason: expect.stringContaining("Trace 0, step 1") }] });
    expect(calibration!.skipped).toHaveLength(1);
    expect(calibration!.checked).toBeGreaterThan(0);
  });

  it("keeps the status undetermined where a trace is skipped although another trace shows a gap, and skips a trace whose first state is invalid", async () => {
    const { subject } = subjectOf();
    const blind: v.MachineSubject<Order, OrderCommand> = { ...subject, read: async () => ({ ...(await subject.read()), charged: true }) };
    const lost = fromItf(toItf({ start: created, steps: [{ after: paid }] }));
    const noStart = fromItf({ ...toItf({ start: created, steps: [] }), states: [{ status: "bogus", charged: false }] });
    const { calibration } = await v.replayMachine(flow, blind, { traces: [lost, noStart, named()], calibrate: true });
    expect(calibration!.status).toBe("undetermined");
    expect(calibration!.gaps.length).toBeGreaterThan(0);
    expect(calibration!.skipped.map(item => item.trace)).toStrictEqual([0, 1]);
    expect(calibration!.skipped[1]!.reason).toBe("Trace 1 starts at no state");
  });

  it("is not run where the replay failed, and needs traces", async () => {
    const report = await v.replayMachine(flow, subjectOf({ shipsBeforePayment: true }).subject, { traces: [fromItf({ ...toItf({ start: created, steps: [{ after: created }] }), vars: ["status", "charged", "mbt::actionTaken"],
      states: [toItf({ start: created, steps: [] }).states[0]!, { ...toItf({ start: created, steps: [{ after: created }] }).states[1]!, "mbt::actionTaken": "ship" }] })], calibrate: true });
    expect(report.status).toBe("failed");
    expect(report.calibration).toBeUndefined();
    await expect(v.replayMachine(flow, subjectOf().subject, { calibrate: true })).rejects.toThrow("calibrate needs traces");
    await expect(v.replayMachine(flow, subjectOf().subject, { traces: [], calibrate: "yes" as never })).rejects.toThrow("calibrate must be a boolean");
  });
});

describe("reporting which reach goals the real implementation entered", () => {
  const paid: Order = { status: "paid", charged: true };
  const shipped: Order = { status: "shipped", charged: true };
  const goals = v.specifyMachine(orders, {
    requires: { pay: state => state.status.$eq("created"), ship: state => state.status.$eq("paid") },
    reaches: [v.reach<Order>("shipped", state => state.status.$eq("shipped")), v.reach<Order>("charged but created", state => state.charged.$eq(true).$and(state.status.$eq("created")))],
  });
  const trace = (states: Order[], actions: string[]) => {
    const document = toItf({ start: states[0], steps: states.slice(1).map(after => ({ after })) });
    return fromItf({ ...document, vars: [...document.vars, "mbt::actionTaken"],
      states: document.states.map((state, index) => index === 0 ? state : { ...state, "mbt::actionTaken": actions[index - 1] }) });
  };
  const toPaid = trace([created, paid], ["pay"]);
  const toShipped = trace([created, paid, shipped], ["pay", "ship"]);

  it("uses the state depth and checks answers for individual commands with effects", async () => {
    const { subject, log } = subjectOf();
    const report = await v.replayMachine(goals, {
      ...subject,
      run: async (command, faults) => {
        try { await subject.run(command, faults); }
        catch { return faults[0]?.kind ?? "refused"; }
        return "ok";
      },
    }, {
      resetTo: "state",
      where: ({ state, command }) => command.type !== "pay" || state.status === "created",
      answers: ({ state, command, faults }) => faults[0]?.kind ?? (command.type === "ship" && state.status !== "paid" ? "refused" : "ok"),
    });
    expect(report.status, report.failure?.reason).toBe("passed");
    expect(report.reached).toStrictEqual([{ name: "shipped", status: "reached", step: 2 }, { name: "charged but created", status: "reached", step: 1 }]);
    expect(log.sequences.every(sequence => sequence.length === 1)).toBe(true);
    expect(log.runs.some(({ faults }) => faults.some(fault => fault.kind === "fails"))).toBe(true);
  });

  it("can explicitly reset to the start of a trace", async () => {
    const report = await v.replayMachine(goals, subjectOf().subject, { traces: [toShipped], resetTo: "start" });
    expect(report).toMatchObject({ status: "passed", reached: [{ name: "shipped", step: 2 }, { status: "unreached" }] });
  });

  it("asks mayThrow even when requires already permits a refusal", async () => {
    const { subject } = subjectOf();
    await expect(v.replayMachine(goals, subject, {
      resetTo: "state",
      faults: false,
      where: ({ command }) => command.type === "ship",
      mayThrow: () => undefined as never,
    })).rejects.toThrow("mayThrow must answer a boolean");
  });

  it("names the trace and step where a goal first held, and leaves the other unreached when the replay ran to its end", async () => {
    const report = await v.replayMachine(goals, subjectOf().subject, { traces: [toPaid, toShipped] });
    expect(report.status).toBe("passed");
    expect(report.reached).toStrictEqual([{ name: "shipped", status: "reached", trace: 1, step: 2 }, { name: "charged but created", status: "unreached" }]);
  });

  it("reports the goal unreached when only the trace that does not enter it is replayed", async () => {
    const report = await v.replayMachine(goals, subjectOf().subject, { traces: [toPaid] });
    expect(report.reached![0]).toStrictEqual({ name: "shipped", status: "unreached" });
  });

  it("reads the states the subject answers, not the states the trace holds", async () => {
    const { subject } = subjectOf();
    const stuck: v.MachineSubject<Order, OrderCommand> = { ...subject, read: async () => ({ ...(await subject.read()), status: "paid" }) };
    const report = await v.replayMachine(goals, stuck, { traces: [toShipped] });
    expect(report.status).toBe("failed");
    expect(report.reached![0]).toStrictEqual({ name: "shipped", status: "undetermined" });
  });

  it("does not count a goal that holds only in the state the subject was reset to", async () => {
    const atStart = v.specifyMachine(orders, { reaches: [v.reach<Order>("created", state => state.status.$eq("created"))] });
    const report = await v.replayMachine(atStart, subjectOf().subject, { traces: [toPaid] });
    expect(report.reached).toStrictEqual([{ name: "created", status: "unreached" }]);
  });

  it("never changes the status: a goal no trace entered leaves a passed replay passed", async () => {
    const report = await v.replayMachine(goals, subjectOf().subject, { traces: [toPaid] });
    expect(report.status).toBe("passed");
  });

  it("leaves an unfound goal undetermined where the replay is undetermined", async () => {
    const report = await v.replayMachine(goals, subjectOf().subject, { traces: [toPaid, fromItf(toItf({ start: created, steps: [{ after: paid }] }))] });
    expect(report.status).toBe("undetermined");
    expect(report.reached![0]!.status).toBe("undetermined");
  });

  it("reads the explored sequences too, with the step as the number of commands and no trace", async () => {
    const report = await v.replayMachine(goals, subjectOf().subject, {});
    expect(report.reached).toStrictEqual([{ name: "shipped", status: "reached", step: 2 }, { name: "charged but created", status: "reached", step: 1 }]);
  });

  it("adds nothing for a machine that declares no goal", async () => {
    expect(await v.replayMachine(flow, subjectOf().subject, { traces: [toShipped] })).toStrictEqual({ status: "passed", replayed: 1, states: 3 });
  });
});
