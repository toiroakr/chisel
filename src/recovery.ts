// Runs a command that writes to the outside world again after its process died at any of its writes, and again after that run died,
// to find a state it does not recover from; and, when asked, with one of its writes failing while the process lives on. The code itself is run, so there is no model to write: where the uninterrupted run ends is what a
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
  // Runs the whole command, and throws where the command failed. The fakes call `wrote` right after each write they apply, with a name for it,
  // and, for `writeErrors`, `writing` right before it, letting what either throws reach the command.
  readonly run: (wrote: (name: string) => void, writing: (name: string) => void) => unknown;
  // The outside world, as plain data. It answers at once, since it is read between two writes.
  readonly read: () => State;
}

// A write that failed while the process lived on.
export interface FailedWrite {
  readonly name: string;
  // Refused and not applied, or applied with its answer lost.
  readonly kind: "refused" | "lost";
  // The run it failed in, counted from 0 in `interrupted`; the length of `interrupted` is the rerun itself.
  readonly run: number;
  // How many writes that run had applied before it.
  readonly after: number;
}

// The error a fake throws for a write of this name, or undefined for a write that does not fail so.
export interface WriteErrors {
  readonly refused?: (name: string) => unknown;
  readonly lost?: (name: string) => unknown;
}

// How a rerun ended other than where the uninterrupted run does.
export interface RecoveryStop<State> {
  // The writes of each run that died, in order: the last one of each is the write it died after.
  readonly interrupted: readonly (readonly string[])[];
  // The writes of the rerun, which nothing interrupted.
  readonly rerun: readonly string[];
  // With `writeErrors`, where a write failed in one of these runs: at most one in each.
  readonly failedWrites?: readonly FailedWrite[];
  // The state the rerun started from, and the one it ended in.
  readonly state: State;
  readonly actual: State;
  readonly threw?: unknown;
}

export interface RecoveryFailure<State> extends RecoveryStop<State> {
  readonly reason: string;
  // With `groupBy`, the group it is the first of, and how many more of the group were found.
  readonly group?: string;
  readonly alike?: number;
}

export type RecoveryReport<State> = Carrying<RecoveryReportFields<State>, "failed", "failure" | "failures">;
export interface RecoveryReportFields<State> {
  readonly status: "passed" | "failed" | "undetermined";
  // The states a run was started from: the start, and each state a death leaves, however many deaths led to it.
  readonly states: number;
  // The deaths tried: one after each write of each run.
  readonly interruptions: number;
  // With `writeErrors`, the runs in which one write failed.
  readonly writeFailures?: number;
  // The reruns that ended elsewhere and `accepts` took as intended.
  readonly accepted: number;
  // Where the uninterrupted run ends.
  readonly settled: State;
  readonly reason?: string;
  // `failure` is the first of `failures`, after the fewest deaths.
  readonly failure?: RecoveryFailure<State>;
  readonly failures?: readonly RecoveryFailure<State>[];
}

export function assertData(value: unknown, path: string, of = "the state", from = "read"): void {
  if (typeof value === "function") throw new SpecificationError(`${path} of ${of} is a function: ${from} answers plain data${from === "read" ? ", which reset can put back" : ""}`);
  if (value === null || typeof value !== "object" || value instanceof Date || isDecimal(value)) return;
  const symbol = Object.getOwnPropertySymbols(value)[0];
  if (symbol !== undefined) throw new SpecificationError(`${path} of ${of} has a field keyed by ${String(symbol)}, which is not copied: ${from} answers plain data`);
  if (Array.isArray(value)) return value.forEach((item, index) => assertData(item, `${path}[${index}]`, of, from));
  const prototype: unknown = Object.getPrototypeOf(value);
  if (prototype === Object.prototype || prototype === null) {
    for (const [key, item] of Object.entries(value)) assertData(item, `${path}.${key}`, of, from);
    return;
  }
  const tag = (value as { [Symbol.toStringTag]?: unknown })[Symbol.toStringTag];
  if (typeof tag === "string" && tag.startsWith("Temporal.")) return;
  // A Map or an instance would be shared by every state kept, so a later write would change the earlier states too.
  throw new SpecificationError(`${path} of ${of} is a ${(value as object).constructor?.name ?? "value"}, which is not copied: ${from} answers plain data, such as Object.fromEntries(map)`);
}

// A run that died after its write number `last`, and the one that died before it. A run's names are held once, not once for each death in it.
interface Death { readonly names: readonly string[]; readonly last: number; readonly failed?: Failed; readonly before?: Death }
type Failed = Omit<FailedWrite, "run">;
function writesOf(death: Death | undefined): string[][] {
  const runs: string[][] = [];
  for (let at = death; at !== undefined; at = at.before) runs.unshift(at.names.slice(0, at.last + 1));
  return runs;
}

function failedWritesOf(death: Death | undefined, own: Failed | undefined): FailedWrite[] {
  const runs: (Failed | undefined)[] = [own];
  for (let at = death; at !== undefined; at = at.before) runs.unshift(at.failed);
  return runs.flatMap((failed, run) => failed === undefined ? [] : [{ ...failed, run }]);
}

const failing = ({ name, kind }: Failed) => kind === "refused" ? `${name} was refused` : `the answer to ${name} was lost`;

// The places two states differ at.
export function differences(left: unknown, right: unknown, path = "$"): string[] {
  if (deepEqual(left, right)) return [];
  const plain = (value: unknown): value is object => {
    if (value === null || typeof value !== "object") return false;
    const prototype: unknown = Object.getPrototypeOf(value);
    return Array.isArray(value) || prototype === Object.prototype || prototype === null;
  };
  if (!plain(left) || !plain(right) || Array.isArray(left) !== Array.isArray(right)) return [path];
  const [one, other] = [new Map(Object.entries(left)), new Map(Object.entries(right))];
  const found = [...new Set([...one.keys(), ...other.keys()])].sort().flatMap(key => {
    const at = Array.isArray(left) ? `${path}[${key}]` : `${path}.${key}`;
    return one.has(key) && other.has(key) ? differences(one.get(key), other.get(key), at) : [at];
  });
  return found.length === 0 ? [path] : found;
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
  // With `groupBy` it counts groups, and every group is looked for unless it is given.
  readonly maxFailures?: number;
  // Also fail each write of each run in turn, one in a run, and let the command go on with the error.
  readonly writeErrors?: WriteErrors;
  // Keep the first failure of each group: those that threw the same message or differ from the settled state at the same places
  // ("outcome"), or those this answers the same text for.
  readonly groupBy?: "outcome" | ((failure: RecoveryFailure<NoInfer<State>>) => string);
}): Promise<RecoveryReport<State>> {
  for (const name of ["reset", "run", "read"] as const) {
    if (typeof subject[name] !== "function") throw new SpecificationError(`The subject has no ${name} function`);
  }
  if (options.accepts !== undefined && typeof options.accepts !== "function") throw new SpecificationError("accepts must be a function of a stop that answers a boolean");
  const maxStates = positiveLimit(options.maxStates, 10000, "maxStates");
  const maxFailures = positiveLimit(options.maxFailures, options.groupBy === undefined ? 1 : Number.MAX_SAFE_INTEGER, "maxFailures");
  const { groupBy, writeErrors } = options;
  if (groupBy !== undefined && groupBy !== "outcome" && typeof groupBy !== "function") throw new SpecificationError("groupBy must be \"outcome\" or a function of a failure that answers a string");
  if (writeErrors !== undefined) {
    const kinds = [writeErrors.refused, writeErrors.lost].filter(kind => kind !== undefined);
    if (kinds.length === 0 || kinds.some(kind => typeof kind !== "function")) throw new SpecificationError("writeErrors takes refused, lost or both, each a function of a write's name that answers the error to throw");
  }

  const read = (): State => {
    const state = subject.read();
    assertData(state, "$");
    return copyOf(state);
  };
  // Outlives the run that raised it, and is thrown from here, since the command may catch what its late write throws.
  let late: SpecificationError | undefined;
  // `fail` is the write to fail: the `at`th call of `writing` (refused) or of `wrote` (lost).
  const execute = async (from: State, fail?: { readonly kind: FailedWrite["kind"]; readonly at: number; readonly error: unknown }) => {
    await subject.reset(copyOf(from));
    const before = read();
    if (!deepEqual(before, from)) throw new SpecificationError(`reset did not put back the state it was given: read answers ${show(before)}, not ${show(from)}`);
    const writes: { name: string; state: State }[] = [];
    // The calls of `writing`, each with how many writes were applied before it, and those not followed by their `wrote` yet.
    const attempts: { name: string; after: number }[] = [];
    const open: string[] = [];
    let failed = false;
    let threw: { error: unknown } | undefined;
    let over = false;
    // Kept apart from what the run throws, since the run may catch an error a fake raises.
    let misread: { error: unknown } | undefined;
    try {
      const ended = (name: string) => late ??= new SpecificationError(`${name} was written after the run ended: run must wait for its writes`);
      await subject.run(name => {
        if (over) throw ended(name);
        const began = open.indexOf(name);
        if (began >= 0) open.splice(began, 1);
        else if (writeErrors) misread ??= { error: new SpecificationError(`${name} was written without a call of writing right before it, so writeErrors cannot refuse it`) };
        try { writes.push({ name, state: read() }); }
        catch (error) { misread ??= { error }; }
        if (fail?.kind === "lost" && writes.length === fail.at + 1 && !failed) { failed = true; throw fail.error; }
      }, name => {
        if (over) throw ended(name);
        attempts.push({ name, after: writes.length });
        if (fail?.kind === "refused" && attempts.length === fail.at + 1) { failed = true; throw fail.error; }
        open.push(name);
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
    return { writes, attempts, end, threw, failed };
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
  let writeFailures = 0;
  let accepted = 0;
  const failures: RecoveryFailure<State>[] = [];
  const groups = new Map<string, number>();
  type Run = Awaited<ReturnType<typeof execute>>;
  // Whether the run is to be gone on from: it ended where it should, or `accepts` took it.
  const judge = (state: State, { writes, end, threw }: Run, death: Death | undefined, own?: Failed): boolean => {
    const goal = settled!.state;
    // A run that says its write failed may stop anywhere: what it left is rerun. One that says nothing claims to have finished.
    if (own ? threw !== undefined || deepEqual(end, goal) : !threw && deepEqual(end, goal)) return true;
    const interrupted = writesOf(death);
    const failedWrites = failedWritesOf(death, own);
    const stop: RecoveryStop<State> = { interrupted, rerun: writes.map(write => write.name), ...(failedWrites.length > 0 ? { failedWrites } : {}), state, actual: end, ...(threw ? { threw: threw.error } : {}) };
    const answer: unknown = options.accepts === undefined ? false : options.accepts(copyOf(stop));
    if (typeof answer !== "boolean") throw new SpecificationError(`accepts must answer a boolean, but answered ${show(answer)}`);
    if (answer) { accepted++; return true; }
    const after = interrupted.map((names, run) => {
      const failed = failedWrites.find(write => write.run === run);
      return `${names.at(-1)}${failed ? ` in a run where ${failing(failed)}` : ""}`;
    }).join(", then after ");
    const rerun = `${after === "" ? "The run" : `Interrupted after ${after}, the rerun`}${own ? ` where ${failing(own)}` : ""}`;
    const failure = { ...stop, reason: `${rerun} ${threw ? `threw ${show(messageOf(threw.error))}`
      : `ends ${own ? "without an error " : ""}in ${show(end)}, not in ${show(goal)}`}` };
    if (groupBy === undefined) { failures.push(failure); return false; }
    const group: unknown = groupBy !== "outcome" ? groupBy(copyOf(failure))
      : threw ? `threw ${show(messageOf(threw.error))}` : `differs at ${differences(end, goal).join(", ")}`;
    if (typeof group !== "string") throw new SpecificationError(`groupBy must answer a string, but answered ${show(group)}`);
    const found = groups.get(group);
    if (found === undefined) failures.push({ ...failure, group });
    groups.set(group, (found ?? -1) + 1);
    return false;
  };
  const visitFrom = (first: number, writes: Run["writes"], death: Death | undefined, failed?: Failed) => {
    const names = writes.map(write => write.name);
    interruptions += Math.max(0, writes.length - first);
    writes.forEach((write, last) => {
      if (last >= first) visit(write.state, { names, last, ...(failed ? { failed } : {}), ...(death ? { before: death } : {}) });
    });
  };

  let truncated = false;
  search: for (const { state, death } of queue) {
    if (states === maxStates) { truncated = true; break; }
    states++;
    const run = await execute(state);
    if (settled === undefined) {
      if (run.threw) throw Object.assign(new SpecificationError(`The run threw ${show(messageOf(run.threw.error))} without an interruption, so nothing says where a rerun should end`), { cause: run.threw.error });
      settled = { state: run.end };
    } else if (!judge(state, run, death)) {
      if (failures.length === maxFailures) break;
      continue;
    }
    visitFrom(0, run.writes, death);
    for (const kind of ["refused", "lost"] as const) {
      const errorOf = writeErrors?.[kind];
      if (errorOf === undefined) continue;
      const calls = kind === "refused" ? run.attempts : run.writes.map(({ name }, after) => ({ name, after }));
      for (const [at, { name, after }] of calls.entries()) {
        const error: unknown = errorOf(name);
        if (error === undefined) continue;
        const failedRun = await execute(state, { kind, at, error });
        const again = kind === "refused" ? failedRun.attempts[at] : { name: failedRun.writes[at]?.name, after: at };
        if (!failedRun.failed || again?.name !== name || again.after !== after) {
          throw new SpecificationError(`The run from ${show(state)} did not write in the same order twice, so ${name} could not be made to fail`);
        }
        writeFailures++;
        const failed: Failed = { name, kind, after };
        if (judge(state, failedRun, death, failed)) visitFrom(kind === "lost" ? after + 1 : after, failedRun.writes, death, failed);
        else if (failures.length === maxFailures) break search;
      }
    }
  }
  const found = { states, interruptions, ...(writeErrors ? { writeFailures } : {}), accepted, settled: settled!.state };
  const limit = truncated ? { reason: `maxStates (${maxStates}) was reached with states left to rerun from` } : {};
  const counted = failures.map(failure => failure.group === undefined ? failure : { ...failure, alike: groups.get(failure.group)! });
  if (counted.length > 0) return { status: "failed", ...found, ...limit, failure: counted[0]!, failures: counted };
  return { status: truncated ? "undetermined" : "passed", ...found, ...limit };
}
