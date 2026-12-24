// Runs a command that writes to the outside world again after its process died at any of its writes, and again after that run died,
// to find a state it does not recover from. The code itself is run, so there is no model to write: where the uninterrupted run ends is what a
// rerun is held to.
import { SpecificationError } from "./behavior.js";
import type { Carrying } from "./carrying.js";
import { deepEqual } from "./equal.js";
import { positiveLimit } from "./machine.js";
import { bucketOf, show } from "./replay.js";
import { copyOf, isDecimal } from "./rule.js";

export interface RecoverySubject<State> {
  // Puts the outside world, faked, in `state`, and forgets what a process holds in memory.
  readonly reset: (state: State) => void | Promise<void>;
  // Runs the whole command. The fakes call `wrote` right after each write they apply, with a name for it.
  readonly run: (wrote: (name: string) => void) => unknown;
  // The outside world, as plain data. It answers at once, since it is read between two writes.
  readonly read: () => State;
}

// How a rerun ended other than where the uninterrupted run does.
export interface RecoveryStop<State> {
  // The writes of each run that died, in order: the last one of each is the write it died after.
  readonly interrupted: readonly (readonly string[])[];
  // The writes of the rerun, which nothing interrupted.
  readonly rerun: readonly string[];
  // The state the rerun started from, and the one it ended in.
  readonly state: State;
  readonly actual: State;
  readonly threw?: unknown;
}

export interface RecoveryFailure<State> extends RecoveryStop<State> {
  readonly reason: string;
}

export type RecoveryReport<State> = Carrying<RecoveryReportFields<State>, "failed", "failure" | "failures">;
export interface RecoveryReportFields<State> {
  readonly status: "passed" | "failed" | "undetermined";
  // The states a run was started from: the start, and each state a death leaves, however many deaths led to it.
  readonly states: number;
  // The deaths tried: one after each write of each run.
  readonly interruptions: number;
  // The states whose rerun ended elsewhere and `accepts` took as intended.
  readonly accepted: number;
  // Where the uninterrupted run ends.
  readonly settled: State;
  readonly reason?: string;
  // `failure` is the first of `failures`, after the fewest deaths.
  readonly failure?: RecoveryFailure<State>;
  readonly failures?: readonly RecoveryFailure<State>[];
}

function assertData(value: unknown, path: string): void {
  if (typeof value === "function") throw new SpecificationError(`${path} of the state is a function: read answers plain data, which reset can put back`);
  if (value === null || typeof value !== "object" || value instanceof Date || isDecimal(value)) return;
  const symbol = Object.getOwnPropertySymbols(value)[0];
  if (symbol !== undefined) throw new SpecificationError(`${path} of the state has a field keyed by ${String(symbol)}, which is not copied: read answers plain data`);
  if (Array.isArray(value)) return value.forEach((item, index) => assertData(item, `${path}[${index}]`));
  const prototype: unknown = Object.getPrototypeOf(value);
  if (prototype === Object.prototype || prototype === null) {
    for (const [key, item] of Object.entries(value)) assertData(item, `${path}.${key}`);
    return;
  }
  const tag = (value as { [Symbol.toStringTag]?: unknown })[Symbol.toStringTag];
  if (typeof tag === "string" && tag.startsWith("Temporal.")) return;
  // A Map or an instance would be shared by every state kept, so a later write would change the earlier states too.
  throw new SpecificationError(`${path} of the state is a ${(value as object).constructor?.name ?? "value"}, which is not copied: read answers plain data, such as Object.fromEntries(map)`);
}

// A run that died after its write number `last`, and the one that died before it. A run's names are held once, not once for each death in it.
interface Death { readonly names: readonly string[]; readonly last: number; readonly before?: Death }
function writesOf(death: Death | undefined): string[][] {
  const runs: string[][] = [];
  for (let at = death; at !== undefined; at = at.before) runs.unshift(at.names.slice(0, at.last + 1));
  return runs;
}

const messageOf = (error: unknown) => error instanceof Error ? error.message : String(error);

// Every state a death can leave is rerun once, however many deaths and whichever writes lead to it, so the search ends for a command whose
// reruns only ever reach finitely many states, and "passed" then holds for any number of deaths in a row.
export async function checkRecovery<State>(subject: RecoverySubject<State>, options: {
  readonly start: NoInfer<State>;
  // Whether a rerun that ends elsewhere is meant to, such as one that refuses to go on until a person has looked.
  readonly accepts?: (stop: RecoveryStop<NoInfer<State>>) => boolean;
  readonly maxStates?: number;
  // Go on after a state a rerun does not recover from until this many are found. What its rerun wrote is not interrupted.
  readonly maxFailures?: number;
}): Promise<RecoveryReport<State>> {
  for (const name of ["reset", "run", "read"] as const) {
    if (typeof subject[name] !== "function") throw new SpecificationError(`The subject has no ${name} function`);
  }
  if (options.accepts !== undefined && typeof options.accepts !== "function") throw new SpecificationError("accepts must be a function of a stop that answers a boolean");
  const maxStates = positiveLimit(options.maxStates, 10000, "maxStates");
  const maxFailures = positiveLimit(options.maxFailures, 1, "maxFailures");

  const read = (): State => {
    const state = subject.read();
    assertData(state, "$");
    return copyOf(state);
  };
  // Outlives the run that raised it, and is thrown from here, since the command may catch what its late write throws.
  let late: SpecificationError | undefined;
  const execute = async (from: State) => {
    await subject.reset(copyOf(from));
    const before = read();
    if (!deepEqual(before, from)) throw new SpecificationError(`reset did not put back the state it was given: read answers ${show(before)}, not ${show(from)}`);
    const writes: { name: string; state: State }[] = [];
    let threw: { error: unknown } | undefined;
    let over = false;
    // Kept apart from what the run throws, since the run may catch an error a fake raises.
    let misread: { error: unknown } | undefined;
    try {
      await subject.run(name => {
        if (over) throw late ??= new SpecificationError(`${name} was written after the run ended: run must wait for its writes`);
        try { writes.push({ name, state: read() }); }
        catch (error) { misread ??= { error }; }
      });
    } catch (error) { threw = { error }; }
    over = true;
    if (misread) throw misread.error;
    if (late) throw late;
    const end = read();
    const last = writes.at(-1);
    if (!deepEqual(end, last ? last.state : from)) {
      throw new SpecificationError(`The state changed after ${last?.name ?? "the reset"} without a call of wrote, so a death there would not be tried`);
    }
    return { writes, end, threw };
  };

  assertData(options.start, "$");
  const queue: { state: State; death?: Death }[] = [];
  const known = new Map<string, State[]>();
  const visit = (state: State, death?: Death) => {
    const bucket = known.get(bucketOf(state)) ?? [];
    if (bucket.some(other => deepEqual(other, state))) return;
    known.set(bucketOf(state), [...bucket, state]);
    queue.push({ state, ...(death ? { death } : {}) });
  };
  visit(copyOf(options.start));

  let settled: { state: State } | undefined;
  let states = 0;
  let interruptions = 0;
  let accepted = 0;
  const failures: RecoveryFailure<State>[] = [];
  let truncated = false;
  for (const { state, death } of queue) {
    if (states === maxStates) { truncated = true; break; }
    states++;
    const { writes, end, threw } = await execute(state);
    const rerun = writes.map(write => write.name);
    if (settled === undefined) {
      if (threw) throw Object.assign(new SpecificationError(`The run threw ${show(messageOf(threw.error))} without an interruption, so nothing says where a rerun should end`), { cause: threw.error });
      settled = { state: end };
    } else if (threw || !deepEqual(end, settled.state)) {
      const interrupted = writesOf(death);
      const stop: RecoveryStop<State> = { interrupted, rerun, state, actual: end, ...(threw ? { threw: threw.error } : {}) };
      const answer: unknown = options.accepts === undefined ? false : options.accepts(copyOf(stop));
      if (typeof answer !== "boolean") throw new SpecificationError(`accepts must answer a boolean, but answered ${show(answer)}`);
      if (!answer) {
        const after = interrupted.map(names => names.at(-1)).join(", then after ");
        failures.push({ ...stop, reason: `Interrupted after ${after}, the rerun ${threw ? `threw ${show(messageOf(threw.error))}`
          : `ends in ${show(end)}, not in ${show(settled.state)}`}` });
        if (failures.length === maxFailures) break;
        continue;
      }
      accepted++;
    }
    interruptions += writes.length;
    writes.forEach((write, index) => visit(write.state, { names: rerun, last: index, ...(death ? { before: death } : {}) }));
  }
  const found = { states, interruptions, accepted, settled: settled!.state };
  const limit = truncated ? { reason: `maxStates (${maxStates}) was reached with states left to rerun from` } : {};
  if (failures.length > 0) return { status: "failed", ...found, ...limit, failure: failures[0]!, failures };
  return { status: truncated ? "undetermined" : "passed", ...found, ...limit };
}
