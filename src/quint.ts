// Runs a Quint model through every step of its state graph instead of drawing steps at random, and writes the runs as `quint run --mbt` writes traces.
// Quint has no such command, so this drives the simulator inside the Quint installed in the project, handing it each choice in turn where it draws one.
import { existsSync, readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { join, resolve } from "node:path";
import { covering } from "./covering.js";
import type { Step } from "./covering.js";
import { SpecificationError } from "./errors.js";
import type { ItfDocument } from "./itf.js";
import { positiveLimit } from "./machine.js";

export interface QuintSequencesOptions {
  // The module to run, where the file holds more than one: by default its only module, or the one named as the file.
  readonly main?: string;
  readonly init?: string;
  readonly step?: string;
  // `every step` (the default): each step of the state graph is taken. `every command`: each action with each of its picks is taken once, in whatever state.
  readonly cover?: "every step" | "every command";
  // Variables that do not tell two steps apart, such as a history the model keeps for its invariants.
  readonly ignore?: readonly string[];
  // A trace ends after this many steps, and the next begins at a start.
  readonly maxLength?: number;
  readonly maxStates?: number;
  // How many runs of `init` and `step` are tried, one for each way their choices can go, enabled or not. The time taken grows with it.
  readonly maxTries?: number;
  // The largest set a `nondet` picks from.
  readonly maxPicks?: number;
  // The directory of the `@informalsystems/quint` package. By default the one the working directory resolves.
  readonly quint?: string;
}

export interface QuintSequences {
  // `complete`: the traces take every step `cover` asks for; `undetermined`: a limit cut the search (`reason`), so some may be missing.
  readonly status: "complete" | "undetermined";
  readonly reason?: string;
  readonly states: number;
  // How many steps, told apart as `cover` and `ignore` say, the traces take at least once.
  readonly steps: number;
  // How many steps the traces hold, the ones taken again on the way to another among them.
  readonly commands: number;
  // What `fromItf` reads.
  readonly traces: readonly ItfDocument[];
}

// The parts of Quint that are read. They are not its public interface, so a version not tried is refused rather than trusted.
const TRIED = /^0\.35\./;
interface Either { isLeft(): boolean; isRight(): boolean; readonly value: any }
interface Storage {
  fromRecord(state: unknown): void;
  reset(): void;
  shiftVars(): void;
  clearMetadata(): void;
  asRecord(): unknown;
  snapshot(): unknown;
  recoverSnapshot(snapshot: unknown): void;
  actionTaken: string | undefined;
  readonly nondetPicks: Map<string, unknown>;
}
interface Context { readonly varStorage: Storage; readonly rand: (bound: bigint) => bigint }
type Evaluation = (context: Context) => Either;

const loaded = (directory: string | undefined) => {
  let home = directory === undefined ? undefined : resolve(directory);
  if (home === undefined) {
    for (const at of createRequire(join(process.cwd(), "package.json")).resolve.paths("@informalsystems/quint") ?? []) {
      if (existsSync(join(at, "@informalsystems/quint/package.json"))) { home = join(at, "@informalsystems/quint"); break; }
    }
  }
  if (home === undefined || !existsSync(join(home, "package.json"))) throw new SpecificationError(`quintSequences needs the package @informalsystems/quint, which ${home ?? process.cwd()} does not hold: install it, or name its directory in quint`);
  const { version } = JSON.parse(readFileSync(join(home, "package.json"), "utf8")) as { version?: unknown };
  if (typeof version !== "string" || !TRIED.test(version)) throw new SpecificationError(`quintSequences reads the inside of Quint 0.35, but ${home} is version ${String(version)}`);
  const load = createRequire(join(home, "package.json"));
  return (name: string): any => load(name.startsWith("@") ? name : `./dist/src/${name}.js`);
};

// ITF writes a set and a map as lists in the order they were built in, so equal states are written alike only once those are sorted.
const sorted = (value: any): any => {
  if (Array.isArray(value)) return value.map(sorted);
  if (typeof value !== "object" || value === null) return value;
  for (const tag of ["#set", "#map"]) {
    if (tag in value) return { [tag]: value[tag].map(sorted).map((item: unknown) => [JSON.stringify(item), item] as const)
      .sort(([left]: readonly [string, unknown], [right]: readonly [string, unknown]) => left < right ? -1 : left > right ? 1 : 0).map(([, item]: readonly [string, unknown]) => item) };
  }
  return Object.fromEntries(Object.keys(value).sort().map(key => [key, sorted(value[key])]));
};

export async function quintSequences(file: string, options: QuintSequencesOptions = {}): Promise<QuintSequences> {
  const cover = options.cover ?? "every step";
  if (cover !== "every step" && cover !== "every command") throw new SpecificationError(`cover is "every step" or "every command", not ${JSON.stringify(cover)}`);
  const maxLength = options.maxLength === undefined ? Infinity : positiveLimit(options.maxLength, 1, "maxLength");
  const maxStates = positiveLimit(options.maxStates, 10000, "maxStates");
  const maxTries = positiveLimit(options.maxTries, 200000, "maxTries");
  const maxPicks = BigInt(positiveLimit(options.maxPicks, 1000, "maxPicks"));
  const part = loaded(options.quint);
  const { load, parse, typecheck } = part("cliCommands");
  const { toExpr } = part("cliHelpers");
  const { Evaluator } = part("runtime/impl/evaluator");
  const { buildExpr } = part("runtime/impl/builder");
  const { rv } = part("runtime/impl/runtimeValue");
  const { noExecutionListener } = part("runtime/trace");
  const { toItf } = part("itf");
  const { right } = part("@sweet-monads/either");
  const builtins = part("runtime/impl/builtins");
  const nondet = part("runtime/impl/nondet");

  const refuse = (error: any): never => {
    const errors = (error?.stage?.errors ?? [error]) as readonly { explanation?: string; message?: string }[];
    throw new SpecificationError(`${file}: ${errors.map(each => each.explanation ?? each.message ?? String(each)).join("; ") || error.msg}`);
  };
  const held = (result: Either): any => result.isLeft() ? refuse(result.value) : result.value;
  let model = held(await load({ input: file, ...(options.main === undefined ? {} : { main: options.main }) }));
  for (const phase of [parse, typecheck]) model = held(await phase(model));

  let reason: string | undefined;
  // The choices of one run, the ones past its end the first of their set. `next` moves to the choices of the run after it.
  let script: bigint[] = [];
  let bounds: bigint[] = [];
  const choose = (bound: bigint, limit = maxPicks): bigint => {
    const at = bounds.push(bound > limit ? limit : bound) - 1;
    if (bound > limit) reason ??= `A nondet picks from more than maxPicks (${maxPicks}) values`;
    if (at === script.length) script.push(0n);
    return script[at]!;
  };
  const next = (): boolean => {
    script.length = bounds.length;
    while (script.length > 0 && script.at(-1) === bounds[script.length - 1]! - 1n) script.pop();
    if (script.length === 0) return false;
    script[script.length - 1]!++;
    return true;
  };
  const no = () => right(rv.mkBool(false));
  // Quint tries the branches of an `any` in a random order and the values of a `nondet` from a random one until one is enabled. Here a run takes the one
  // branch and the one value chosen for it, enabled or not, since the others have runs of their own.
  const anyOf = (context: Context, branches: readonly Evaluation[]): Either => {
    const storage = context.varStorage;
    const before = storage.snapshot();
    const branch = branches[Number(choose(BigInt(branches.length), BigInt(branches.length)))]!;
    storage.actionTaken = undefined;
    for (const name of storage.nondetPicks.keys()) storage.nondetPicks.set(name, undefined);
    const result = branch(context);
    if (result.isRight() && !result.value.toBool()) storage.recoverSnapshot(before);
    return result;
  };
  const oneOf = (name: string, cache: { value: unknown }, setOf: Evaluation, body: Evaluation): Evaluation => context => {
    const from = setOf(context);
    if (from.isLeft()) return from;
    const set = from.value;
    const size: Either = set.cardinality();
    if (size.isRight() && size.value === 0n) return no();
    const widths = (set.bounds() as readonly { isJust(): boolean; readonly value: bigint }[]);
    if (!widths.every(width => width.isJust())) {
      reason ??= `nondet ${name} picks from an infinite set, whose steps are left out`;
      return no();
    }
    const picked: Either = set.pick(widths.map(width => context.rand(width.value)).values());
    cache.value = picked;
    const result = body(context);
    if (picked.isRight()) context.varStorage.nondetPicks.set(name, picked.value);
    cache.value = undefined;
    return result;
  };

  const evaluator = new Evaluator(model.table, noExecutionListener, { getState: () => 0n, setState: () => {}, next: (bound: bigint) => choose(bound) }, true);
  const storage = evaluator.ctx.varStorage as Storage;
  const { lazyBuiltinLambda } = builtins;
  const { evalNondet } = nondet;
  let init: Evaluation;
  let step: Evaluation;
  // Only while the two actions are built, which is when Quint reads what an `any` and a `nondet` do; the simulator is as it was for anyone else after it.
  builtins.lazyBuiltinLambda = (operator: string) => operator === "actionAny" ? anyOf : lazyBuiltinLambda(operator);
  nondet.evalNondet = oneOf;
  try {
    [init, step] = ([["init", options.init ?? "init"], ["step", options.step ?? "step"]] as const)
      .map(([flag, name]) => buildExpr(evaluator.builder, held(toExpr(model, name, { kind: "action", flag })))) as [Evaluation, Evaluation];
  } finally {
    builtins.lazyBuiltinLambda = lazyBuiltinLambda;
    nondet.evalNondet = evalNondet;
  }

  const vars: readonly string[] = evaluator.varNames();
  interface Reached { readonly state: unknown; readonly itf: Record<string, unknown>; readonly by: Record<string, unknown> }
  let tries = 0;
  // Every state one run of the action leads to from `from`, a state that several choices lead to as often.
  function* after(action: Evaluation, from: unknown): Generator<Reached> {
    script = [];
    do {
      if (tries === maxTries) { reason ??= `Reached maxTries (${maxTries}) before exploring every step`; return; }
      tries++;
      bounds = [];
      if (from === undefined) storage.reset(); else storage.fromRecord(from);
      storage.clearMetadata();
      evaluator.trace.reset();
      if (!held(action(evaluator.ctx)).toBool()) continue;
      storage.shiftVars();
      const state = storage.asRecord();
      const written = held(toItf([...vars, "mbt::actionTaken", "mbt::nondetPicks"], [rv.toQuintEx(state)])).states[0] as Record<string, unknown>;
      const { "#meta": _meta, "mbt::actionTaken": taken, "mbt::nondetPicks": picks, ...itf } = sorted(written) as Record<string, unknown>;
      yield { state, itf, by: { "mbt::actionTaken": taken, "mbt::nondetPicks": picks } };
    } while (next());
  }

  for (const name of options.ignore ?? []) if (!vars.includes(name)) throw new SpecificationError(`ignore names ${name}, which is no variable of ${file} (${vars.join(", ")})`);
  const ignored = new Set(options.ignore);
  const shown = (itf: Record<string, unknown>) => JSON.stringify(ignored.size === 0 ? itf : Object.fromEntries(Object.entries(itf).filter(([name]) => !ignored.has(name))));
  interface Edge extends Step { readonly by: Reached["by"] }
  const places: (Pick<Reached, "state" | "itf" | "by"> & { readonly out: Edge[] })[] = [];
  const found = new Map<string, number>();
  const placeOf = (reached: Reached): number | undefined => {
    const key = JSON.stringify(reached.itf);
    const known = found.get(key);
    if (known !== undefined) return known;
    if (places.length === maxStates) { reason ??= `Reached maxStates (${maxStates}) before exploring every reachable state`; return undefined; }
    found.set(key, places.push({ ...reached, out: [] }) - 1);
    return places.length - 1;
  };
  const roots = new Set<number>();
  for (const reached of after(init, undefined)) {
    const at = placeOf(reached);
    if (at !== undefined) roots.add(at);
  }
  for (const place of places) {
    const known = new Set<string>();
    for (const reached of after(step, place.state)) {
      const to = placeOf(reached);
      const by = JSON.stringify(reached.by);
      if (to === undefined || known.has(`${to} ${by}`)) continue;
      known.add(`${to} ${by}`);
      place.out.push({ to, by: reached.by, ...(cover === "every command" ? { key: by } : ignored.size === 0 ? {} : { key: `${shown(place.itf)} ${by} ${shown(reached.itf)}` }) });
    }
  }

  const { walks, taken } = covering<Edge>(places.map(place => place.out), [...roots], maxLength);
  const traces = walks.map(({ root, steps }): ItfDocument => ({
    "#meta": { format: "ITF", "format-description": "https://apalache-mc.org/docs/adr/015adr-trace.html", source: file, status: "ok" },
    vars: [...vars, "mbt::actionTaken", "mbt::nondetPicks"],
    states: [{ ...places[root]!.itf, ...places[root]!.by }, ...steps.map(({ to, by }) => ({ ...places[to]!.itf, ...by }))].map((state, index) => ({ "#meta": { index }, ...state })),
  }));
  return { status: reason === undefined ? "complete" : "undetermined", ...(reason === undefined ? {} : { reason }), states: places.length, steps: taken,
    commands: walks.reduce((sum, { steps }) => sum + steps.length, 0), traces };
}
