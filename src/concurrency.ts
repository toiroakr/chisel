// Runs two operations of the real code at the same time, one stopped between two of its steps while the other runs, and holds what comes out
// to what running them one after the other gives. The code itself is run, so there is no model to write.
import { SpecificationError } from "./behavior.js";
import type { Carrying } from "./carrying.js";
import { deepEqual } from "./equal.js";
import { positiveLimit } from "./machine.js";
import { assertData, differences } from "./recovery.js";
import { bucketOf, show } from "./replay.js";
import { copyOf } from "./rule.js";

export type ConcurrencySide = "first" | "second";
// Wraps one step, such as one SQL statement: the operation is held before it, and `act` is called when its turn comes.
export type ConcurrencyStep = <Result>(name: string, act: () => Result | Promise<Result>) => Promise<Result>;

// A world of its own for one run, such as a database made from a template, with a connection for each side.
export interface ConcurrentWorld<Operation, State> {
  // Runs one operation, with each of its steps through `step`. What it answers or throws is compared too.
  readonly run: (operation: Operation, step: ConcurrencyStep, side: ConcurrencySide) => unknown;
  // What outlives both operations, as plain data, without what differs from run to run, such as a time of writing.
  readonly read: () => State | Promise<State>;
  // Whether the side now waits for the other to go on, such as for a lock. Asked while a step of its takes long.
  readonly waiting?: (side: ConcurrencySide) => boolean | Promise<boolean>;
  readonly close?: () => unknown;
}

export interface ConcurrencySubject<Operation, State> {
  // Every world it opens starts in the same state.
  readonly open: () => ConcurrentWorld<Operation, State> | Promise<ConcurrentWorld<Operation, State>>;
}

export interface ConcurrencyAnswer { readonly value?: unknown; readonly threw?: unknown }

export interface ConcurrencyEnd<State> {
  // What the first and the second operation answered.
  readonly answers: readonly [ConcurrencyAnswer, ConcurrencyAnswer];
  readonly state: State;
}

export interface ConcurrencyFinding<State> extends ConcurrencyEnd<State> {
  // The names of the two operations; one name twice is that operation run by both.
  readonly operations: readonly [string, string];
  // "state": no order of the operations that did not throw ends so. "answer": the state is one of those, but not with these answers.
  readonly kind: "state" | "answer";
  // The side stopped, and the step it was held before while the other ran to its end or as far as a lock let it.
  readonly stopped: { readonly side: ConcurrencySide; readonly after: number; readonly before: string };
  // The steps in the order they were begun.
  readonly steps: readonly { readonly side: ConcurrencySide; readonly name: string }[];
  // What the first operation run before the second, and the second before the first, end in.
  readonly serial: readonly [ConcurrencyEnd<State>, ConcurrencyEnd<State>];
}

export interface ConcurrencyFailure<State> extends Omit<ConcurrencyFinding<State>, "kind"> {
  // "stuck": each waited for the other and neither went on. Its answers and state are those it was left with.
  readonly kind: "state" | "answer" | "stuck";
  readonly reason: string;
  // How many more orders of the same two operations failed in the same way.
  readonly alike: number;
}

export interface ConcurrencyPair {
  readonly operations: readonly [string, string];
  readonly orders: number;
  readonly failed: number;
  readonly accepted: number;
  // The operations that threw in both serial orders, so that little of them was tried.
  readonly refused?: readonly string[];
}

export type ConcurrencyReport<State> = Carrying<ConcurrencyReportFields<State>, "failed", "failure" | "failures">;
export interface ConcurrencyReportFields<State> {
  readonly status: "passed" | "failed" | "undetermined";
  // The orders tried, the serial ones aside.
  readonly orders: number;
  readonly pairs: readonly ConcurrencyPair[];
  readonly reason?: string;
  // One for each pair of operations and kind.
  readonly failure?: ConcurrencyFailure<State>;
  readonly failures?: readonly ConcurrencyFailure<State>[];
}

const other = (side: ConcurrencySide): ConcurrencySide => side === "first" ? "second" : "first";
const messageOf = (error: unknown) => error instanceof Error ? error.message : String(error);
// A side by the name of its operation, with which of the two it is where both have one name.
const nameIn = (pair: readonly [string, string], side: ConcurrencySide) =>
  pair[0] === pair[1] ? `the ${side} ${pair[0]}` : pair[side === "first" ? 0 : 1];
const pause = (ms: number) => new Promise<void>(resolve => { setTimeout(resolve, ms); });

const abandoned = () => new SpecificationError("The run was given up before this step");
// Waits no longer than so many milliseconds.
const within = async (ms: number, work: Promise<unknown>) => {
  let timer: ReturnType<typeof setTimeout> | undefined;
  try { await Promise.race([work, new Promise<void>(resolve => { timer = setTimeout(resolve, ms); })]); }
  finally { clearTimeout(timer); }
};

// One operation, held before each of its steps until it is let through.
class Lane {
  readonly held: { readonly name: string; readonly go: () => void; readonly stop: (error: Error) => void }[] = [];
  // The names of the steps now carried out.
  readonly #acting: string[] = [];
  #abandoned = false;
  ended: Promise<void> = Promise.resolve();
  begun = 0;
  busy = false;
  started = false;
  done = false;
  answer: ConcurrencyAnswer = {};
  late: string | undefined;
  #wake: (() => void) | undefined;

  readonly step: ConcurrencyStep = async (name, act) => {
    if (this.#abandoned) throw abandoned();
    if (this.done) {
      this.late ??= name;
      throw new SpecificationError(`${name} was begun after the run ended: run must wait for its steps`);
    }
    await new Promise<void>((go, stop) => { this.held.push({ name, go, stop }); this.#changed(); });
    this.#acting.push(name);
    try { return await act(); }
    finally {
      this.#acting.splice(this.#acting.indexOf(name), 1);
      // What the operation does with the answer comes first, so a step it leads to is held before this one is taken as over.
      setTimeout(() => { this.busy = false; this.#changed(); }, 0);
    }
  };

  // The operation has come to its next step, or to its end.
  get settled() { return this.done || !this.busy && this.held.length > 0; }

  start(run: () => unknown) {
    this.started = true;
    this.ended = (async () => {
      try { this.answer = { value: await run() }; }
      catch (error) { this.answer = { threw: error }; }
      this.late = this.#acting[0];
      this.done = true;
      this.#changed();
    })();
  }

  next(): string {
    const { name, go } = this.held.shift()!;
    this.busy = true;
    this.begun++;
    go();
    return name;
  }

  // Ends an operation nobody lets go on any more, so that its own `finally` gives back what it holds.
  abandon() {
    this.#abandoned = true;
    for (const { stop } of this.held.splice(0)) stop(abandoned());
  }

  #changed() { const wake = this.#wake; this.#wake = undefined; wake?.(); }

  async changed(ms: number) {
    if (this.settled) return;
    let timer: ReturnType<typeof setTimeout> | undefined;
    await new Promise<void>(resolve => { this.#wake = resolve; timer = setTimeout(resolve, ms); });
    clearTimeout(timer);
  }
}

const isRow = (value: unknown): value is Record<string, unknown> => {
  if (value === null || typeof value !== "object") return false;
  const prototype: unknown = Object.getPrototypeOf(value);
  return prototype === Object.prototype || prototype === null;
};

// `unnamed` holds every text made anew as one, so that a difference is told by a value where a value differs.
interface Compared {
  readonly state: unknown;
  readonly answers: readonly unknown[];
  readonly unnamed: { readonly state: unknown; readonly answers: readonly unknown[] };
  readonly bare: World;
}
// What a run ended in, as it was read, with the rows of it: those of the state, and then the answers.
interface Row { readonly at: string; readonly row: unknown }
interface World { readonly state: unknown; readonly answers: readonly unknown[]; readonly rows: readonly Row[]; readonly answerRows: readonly Row[]; readonly names: Readonly<Record<"state" | "both", ReadonlyMap<string, number>>> }

// How many pairs of texts made anew are tried before two ends are left uncompared.
const PAIRINGS = 1000;

// One more row shifts every row after it, so a list of all the places can be too long to read.
const PLACES_SHOWN = 8;
const placesOf = (places: readonly string[]) =>
  places.length > PLACES_SHOWN ? `${places.slice(0, PLACES_SHOWN).join(", ")} and ${places.length - PLACES_SHOWN} more places` : places.join(", ");

// The places two runs differ at, those where a value differs before those where only a reference does.
function apart(left: Compared, right: Compared, of: "state" | "answers"): string[] {
  const path = of === "state" ? "$" : "answers";
  const values = differences(left.unnamed[of], right.unnamed[of], path);
  if (values.length > 0) return values;
  const references = differences(left[of], right[of], path);
  return references.length > 0 ? references : [`${path}, in which of the texts made anew refers to which`];
}

function textsIn(value: unknown, pattern: RegExp): Set<string> {
  const found = new Set<string>();
  const walk = (item: unknown): void => {
    if (typeof item === "string") for (const match of item.match(pattern) ?? []) found.add(match);
    else if (Array.isArray(item)) item.forEach(walk);
    else if (isRow(item)) for (const [key, child] of Object.entries(item)) { walk(key); walk(child); }
  };
  walk(value);
  return found;
}

// Writes texts made anew by each run, such as uuids, as numbers that say what refers to what, so that two runs are compared by structure.
// A text is told from the others by the rows it stands in, refined until no further one is told apart. Two worlds alike always come out
// alike; two that come out alike with texts nothing tells apart are alike only where those can be paired off, which `same` tries.
class Names {
  // Shared by every run of a check, so one number means one thing in all of them.
  readonly #numbers = new Map<string, number>();
  constructor(readonly pattern: RegExp | undefined, readonly known: ReadonlySet<string>) {}

  #number(key: string) {
    const found = this.#numbers.get(key);
    if (found !== undefined) return found;
    this.#numbers.set(key, this.#numbers.size);
    return this.#numbers.size - 1;
  }

  // `own` is the text the rendering is from the point of view of.
  #paint(value: unknown, names: ReadonlyMap<string, number>, own?: string): unknown {
    const text = (from: string) => from.replace(this.pattern!, match => this.known.has(match) ? match : match === own ? "<this>" : `<new ${names.get(match) ?? ""}>`);
    if (typeof value === "string") return text(value);
    if (Array.isArray(value)) {
      const items = value.map(item => this.#paint(item, names, own));
      return items.length > 0 && items.every(isRow) ? sorted(items) : items;
    }
    if (!isRow(value)) return value;
    const fields: [string, unknown][] = Object.entries(value).map(([key, item]) => [text(key), this.#paint(item, names, own)]);
    const taken = new Map<string, number>();
    return Object.fromEntries(sorted(fields).map(([key, item]) => {
      const before = taken.get(key) ?? 0;
      taken.set(key, before + 1);
      return [before === 0 ? key : `${key} (${before + 1})`, item];
    }));
  }

  #matches(value: unknown): Set<string> {
    const found = textsIn(value, this.pattern!);
    for (const text of this.known) found.delete(text);
    return found;
  }

  // `pinned` are texts taken as told apart already, each by its place among them.
  #refined(rows: readonly Row[], pinned: readonly string[] = []): ReadonlyMap<string, number> {
    const standing = rows.map(({ at, row }) => ({ at, row, texts: this.#matches(row) }));
    let names = new Map<string, number>();
    for (const { texts } of standing) for (const text of texts) names.set(text, this.#number(pinned.includes(text) ? `pinned ${pinned.indexOf(text)}` : ""));
    for (let told = new Set(names.values()).size; told < names.size;) {
      const seen = new Map<string, string[]>([...names.keys()].map(text => [text, []]));
      for (const { at, row, texts } of standing) for (const text of texts) seen.get(text)!.push(`${at} ${bucketOf(this.#paint(row, names, text))}`);
      names = new Map([...seen].map(([text, places]) => [text, this.#number(JSON.stringify([names.get(text), places.sort()]))]));
      const now = new Set(names.values()).size;
      if (now === told) break;
      told = now;
    }
    return names;
  }

  // The texts that share their number with another, by number. One that stands in a single row beside no other such text is left out:
  // whichever of its number it is taken for, the row reads the same.
  #untold(rows: readonly Row[], names: ReadonlyMap<string, number>): Map<number, string[]> {
    const numbers = new Map<number, string[]>();
    for (const [text, number] of names) numbers.set(number, [...numbers.get(number) ?? [], text]);
    const shared = new Set([...numbers.values()].filter(texts => texts.length > 1).flat());
    if (shared.size === 0) return new Map();
    const stands = new Map<string, number>();
    const beside = new Set<string>();
    for (const { row } of rows) {
      const texts = [...this.#matches(row)].filter(text => shared.has(text));
      for (const text of texts) {
        stands.set(text, (stands.get(text) ?? 0) + 1);
        if (texts.length > 1) beside.add(text);
      }
    }
    return new Map([...numbers].filter(([, texts]) => texts.length > 1 && texts.some(text => stands.get(text)! > 1 || beside.has(text))));
  }

  // Whether one renaming of the texts made anew turns one world into the other; undefined where too many would have to be tried.
  same(left: Compared, right: Compared, of: "state" | "both"): boolean | undefined {
    if (!deepEqual(left.state, right.state) || of === "both" && !deepEqual(left.answers, right.answers)) return false;
    if (this.pattern === undefined) return true;
    const rowsOf = ({ bare }: Compared) => of === "both" ? [...bare.rows, ...bare.answerRows] : bare.rows;
    const [leftRows, rightRows] = [rowsOf(left), rowsOf(right)];
    let tries = PAIRINGS;
    const painted = ({ bare }: Compared, names: ReadonlyMap<string, number>) =>
      [this.#paint(bare.state, names), ...(of === "both" ? bare.answers.map(answer => this.#paint(answer, names)) : [])];
    // Tries each text of the other world for one that is not told apart, until every one is, where the two either read the same or do not.
    const pairs = (leftPins: readonly string[], rightPins: readonly string[], leftNames: ReadonlyMap<string, number>, rightNames: ReadonlyMap<string, number>): boolean | undefined => {
      const fewest = [...this.#untold(leftRows, leftNames)].sort(([, a], [, b]) => a.length - b.length)[0];
      if (fewest === undefined) return true;
      const [number, [text]] = fewest;
      for (const [candidate, its] of rightNames) {
        if (its !== number) continue;
        if (tries-- === 0) return undefined;
        const [leftNext, rightNext] = [[...leftPins, text!], [...rightPins, candidate]];
        const [leftTold, rightTold] = [this.#refined(leftRows, leftNext), this.#refined(rightRows, rightNext)];
        if (!deepEqual(painted(left, leftTold), painted(right, rightTold))) continue;
        const found = pairs(leftNext, rightNext, leftTold, rightTold);
        if (found !== false) return found;
      }
      return false;
    };
    return pairs([], [], left.bare.names[of], right.bare.names[of]);
  }

  // The state and the answers, comparable with those of another run.
  comparable(state: unknown, answers: readonly unknown[]): Compared {
    const rows: Row[] = [];
    if (this.pattern === undefined) return { state, answers, unnamed: { state, answers }, bare: { state, answers, rows, answerRows: [], names: { state: new Map(), both: new Map() } } };
    // The objects of the outermost lists are the rows, and what is around the lists is one more. A row under a key made anew holds the key.
    const around = (value: unknown, at: string, under: readonly string[]): unknown => {
      if (Array.isArray(value) && value.some(isRow)) {
        for (const row of value) rows.push({ at, row: under.length > 0 ? [[...under], row] : row });
        return [];
      }
      if (Array.isArray(value)) return value.map(item => around(item, `${at}[]`, under));
      return isRow(value) ? Object.fromEntries(Object.entries(value).map(([key, item]) =>
        [key, this.#matches(key).size > 0 ? around(item, `${at}.<new>`, [...under, key]) : around(item, `${at}.${key}`, under)])) : value;
    };
    const frame = around(state, "$", []);
    rows.push({ at: "", row: frame });
    const answerRows = answers.map((row, index) => ({ at: `answers[${index}]`, row }));
    const names = this.#refined(rows);
    // Two rows alike in all but their text are told apart by which answer names them, which must not change how the state reads.
    const answered = this.#matches(answers).size === 0 ? names : this.#refined([...rows, ...answerRows]);
    const none = new Map<string, number>();
    // Each answer by itself, since a list of objects is put in an order of its own.
    const told = (by: ReadonlyMap<string, number>) => answers.map(answer => this.#paint(answer, by));
    return { state: this.#paint(state, names), answers: told(answered), unnamed: { state: this.#paint(state, none), answers: told(none) }, bare: { state, answers, rows, answerRows, names: { state: names, both: answered } } };
  }
}

function sorted<Item>(items: readonly Item[]): Item[] {
  return items.map(item => [bucketOf(item), item] as const).sort(([left], [right]) => left < right ? -1 : left > right ? 1 : 0).map(([, item]) => item);
}

interface Run<State> extends ConcurrencyEnd<State> {
  readonly compared: Compared;
  readonly steps: ConcurrencyFinding<State>["steps"];
  // The sides that never end.
  readonly stuck: readonly ConcurrencySide[];
}
// How many steps an operation may begin with nothing beside it, and how often one may give way before it is taken to go on for ever.
const STEPS_ALONE = 10000;
const GIVES_WAY = 20;
// Lets a side begin so many steps more, or run as far as it can.
type Turn = readonly [ConcurrencySide, number];

// Every place between two steps of one operation is tried with the other operation run there, for both of each pair. One switch is made on
// purpose in an order, and more only where a lock makes them, so what takes two switches or three operations to break is not found.
export async function checkConcurrency<Operation, State>(subject: ConcurrencySubject<Operation, State>, options: {
  readonly operations: Readonly<Record<string, NoInfer<Operation>>>;
  // The pairs to try, by name. Every pair is tried unless it is given, each operation with itself too.
  readonly pairs?: readonly (readonly [string, string])[];
  // Texts each run makes anew, such as uuids: compared by what refers to what. The lists of objects in the state are then compared without
  // their order, since nothing can order them by such a text.
  readonly generated?: RegExp;
  // Whether an end no serial order gives is meant to be, such as the second of two alike refused with the error of a unique index.
  readonly accepts?: (finding: ConcurrencyFinding<NoInfer<State>>) => boolean;
  readonly maxOrders?: number;
  // How many worlds are open at once. One, unless it is given.
  readonly parallel?: number;
  // How long, in milliseconds, a step may take while its side does not wait for the other, and both sides may wait for each other.
  readonly stepTimeout?: number;
}): Promise<ConcurrencyReport<State>> {
  if (typeof subject.open !== "function") throw new SpecificationError("The subject has no open function");
  if (options.accepts !== undefined && typeof options.accepts !== "function") throw new SpecificationError("accepts must be a function of a finding that answers a boolean");
  const { operations, accepts } = options;
  const names = Object.keys(operations);
  if (names.length === 0) throw new SpecificationError("operations names no operation");
  if (options.pairs?.length === 0) throw new SpecificationError("pairs names no pair");
  const pairs = options.pairs ?? names.flatMap((one, index) => names.slice(index).map(two => [one, two] as const));
  for (const name of pairs.flat()) if (!Object.hasOwn(operations, name)) throw new SpecificationError(`pairs names ${show(name)}, which operations does not hold`);
  const maxOrders = positiveLimit(options.maxOrders, 10000, "maxOrders");
  const parallel = positiveLimit(options.parallel, 1, "parallel");
  const stepTimeout = positiveLimit(options.stepTimeout, 10000, "stepTimeout");
  const pattern = options.generated === undefined ? undefined : new RegExp(options.generated.source, [...new Set(`${options.generated.flags.replace("y", "")}g`)].join(""));

  const opened = async <Result>(use: (world: ConcurrentWorld<Operation, State>, lanes: Readonly<Record<ConcurrencySide, Lane>>) => Promise<Result>): Promise<Result> => {
    const world = await subject.open();
    const lanes = { first: new Lane(), second: new Lane() };
    const close = async () => {
      const left = [lanes.first, lanes.second].filter(lane => lane.started && !lane.done);
      if (left.length === 0) return void await world.close?.();
      for (const lane of left) lane.abandon();
      await within(stepTimeout, Promise.all(left.map(lane => lane.ended)));
      // An operation that waits for ever may keep the world from closing.
      await within(stepTimeout, (async () => world.close?.())());
    };
    let result: Result;
    try {
      for (const name of ["run", "read"] as const) if (typeof world[name] !== "function") throw new SpecificationError(`The world opened has no ${name} function`);
      result = await use(world, lanes);
    } catch (error) {
      // Why the run failed is told, and not that what it left could not be closed.
      await close().catch(() => {});
      throw error;
    }
    await close();
    return result;
  };
  const read = async (world: ConcurrentWorld<Operation, State>): Promise<State> => {
    const state = await world.read();
    assertData(state, "$");
    return copyOf(state);
  };

  // Texts every world starts with are kept as they are. Those of a start made anew for each world are named like the rest.
  const known = pattern ? textsIn(await opened(read), pattern) : new Set<string>();
  const compared = new Names(pattern, known);

  const execute = (pair: readonly [string, string], turns: readonly Turn[], own?: Readonly<Record<ConcurrencySide, number>>) => opened(async (world, lanes): Promise<Run<State>> => {
    const steps: { side: ConcurrencySide; name: string }[] = [];
    const nameOf = (side: ConcurrencySide) => pair[side === "first" ? 0 : 1];
    // Whether the side came to its next step or its end; false where it waits for the other.
    const settle = async (side: ConcurrencySide): Promise<boolean> => {
      const lane = lanes[side];
      const since = Date.now();
      for (;;) {
        await lane.changed(2);
        if (lane.settled) return true;
        const waits: unknown = world.waiting ? await world.waiting(side) : false;
        if (typeof waits !== "boolean") throw new SpecificationError(`waiting must answer a boolean, but answered ${show(waits)}`);
        if (lane.settled) return true;
        if (waits) return false;
        if (Date.now() - since > stepTimeout) {
          throw new SpecificationError(`${nameOf(side)} came to no further step in ${stepTimeout} ms after ${steps.findLast(step => step.side === side)?.name ?? "it began"}: where it waits for the other operation, waiting has to say so`);
        }
      }
    };
    const advance = async (side: ConcurrencySide, count: number) => {
      const lane = lanes[side];
      if (!lane.started) lane.start(() => world.run(operations[nameOf(side)]!, lane.step, side));
      if (!await settle(side)) return;
      for (let begun = 0; begun < count && !lane.done; begun++) {
        steps.push({ side, name: lane.next() });
        const goesOn = await settle(side);
        // A step the other was waiting with may be let through by this one: it is brought to rest first, so that a rerun takes the same order.
        const waiting = lanes[other(side)];
        if (waiting.started && !waiting.settled) await settle(other(side));
        if (!goesOn) return;
      }
    };
    const sides = [...new Set(turns.map(([side]) => side))];
    // An operation that tries again and again for what the other holds waits for it too, though no step of its does. Having begun far more
    // steps than it has in a serial order, it gives way.
    let gaveWay = 0;
    const beside = async (side: ConcurrencySide, steps: Readonly<Record<ConcurrencySide, number>>) => {
      const most = steps[side] * 2 + 20;
      const before = lanes[side].begun;
      await advance(side, most);
      if (!lanes[side].done && lanes[side].begun - before >= most) gaveWay++;
    };
    for (const [index, [side, count]] of turns.entries()) {
      if (own && index > 0) { await beside(side, own); continue; }
      // In a serial order, and until the other begins, nothing runs beside it, so a wait is one that ends by itself.
      const lane = lanes[side];
      const last = lane.begun + Math.min(count, STEPS_ALONE);
      await advance(side, last - lane.begun);
      for (const since = Date.now(); !lane.done && (lane.begun < last || !lane.settled); await advance(side, last - lane.begun)) {
        if (Date.now() - since > stepTimeout) throw new SpecificationError(`${nameOf(side)} waits, though no other operation runs`);
        await pause(2);
      }
      if (count === Infinity && !lane.done) throw new SpecificationError(`${nameOf(side)} did not end in ${STEPS_ALONE} steps, though no other operation runs: the last was ${steps.at(-1)!.name}`);
    }
    let stuck: readonly ConcurrencySide[] = [];
    for (let since = Date.now(); own && !sides.every(side => lanes[side].done);) {
      const before = steps.length;
      for (const side of sides) if (!lanes[side].done) await beside(side, own);
      if (gaveWay < GIVES_WAY && steps.length > before) since = Date.now();
      else if (gaveWay >= GIVES_WAY || Date.now() - since > stepTimeout) { stuck = sides.filter(side => !lanes[side].done); break; }
      else await pause(2);
    }
    for (const side of sides) {
      const { late, held, begun } = lanes[side];
      const left = late ?? (lanes[side].done ? held[0]?.name : undefined);
      if (left !== undefined) throw new SpecificationError(`${left} was left when ${nameOf(side)} ended: run must wait for its steps`);
      if (begun === 0 && lanes[side].done && lanes[side].answer.threw === undefined) throw new SpecificationError(`${nameOf(side)} ended without calling step, so there is no place to stop it at`);
    }
    const state = await read(world);
    for (const side of sides) if (lanes[side].late !== undefined) throw new SpecificationError(`${lanes[side].late} was left when ${nameOf(side)} ended: run must wait for its steps`);
    const kept = ({ answer }: Lane): ConcurrencyAnswer => {
      if (!("value" in answer)) return answer;
      assertData(answer.value, "$", "the answer", "run");
      return { value: copyOf(answer.value) };
    };
    const answers = [kept(lanes.first), kept(lanes.second)] as const;
    const told = answers.map(answer => "threw" in answer ? { threw: messageOf(answer.threw) } : { value: answer.value });
    return { answers, state, steps, stuck, compared: compared.comparable(state, told) };
  });

  const inTurn = async <Item, Result>(items: readonly Item[], use: (item: Item) => Promise<Result>): Promise<Result[]> => {
    const results: Result[] = [];
    let next = 0;
    let failed = false;
    const outcomes = await Promise.allSettled(Array.from({ length: Math.min(parallel, items.length) }, async () => {
      while (next < items.length && !failed) {
        const index = next++;
        try { results[index] = await use(items[index]!); }
        catch (error) { failed = true; throw error; }
      }
    }));
    const broken = outcomes.find(outcome => outcome.status === "rejected");
    if (broken) throw broken.reason;
    return results;
  };

  const tried: ConcurrencyPair[] = [];
  const failures: ConcurrencyFailure<State>[] = [];
  let left = maxOrders;
  let truncated = false;
  let uncompared = false;
  for (const pair of pairs) {
    if (left === 0) { truncated = true; break; }
    const [ahead, behind, again] = await inTurn([["first", "second"], ["second", "first"], ["first", "second"]] as const,
      ([one, two]) => execute(pair, [[one, Infinity], [two, Infinity]])) as [Run<State>, Run<State>, Run<State>];
    const repeated = compared.same(ahead.compared, again.compared, "both");
    if (repeated === undefined) uncompared = true;
    if (repeated === false) {
      throw new SpecificationError(`${pair[0]} and then ${pair[1]}, run twice, ended apart at ${placesOf([...apart(ahead.compared, again.compared, "state"), ...apart(ahead.compared, again.compared, "answers")])}: read and run have to leave out what differs from run to run${pattern ? "" : ", or generated name it"}`);
    }
    const serial = [ahead, behind] as const;
    const most = (side: ConcurrencySide) => Math.max(...serial.map(end => end.steps.filter(step => step.side === side).length));
    const own = { first: most("first"), second: most("second") };
    const orders = (["first", "second"] as const).flatMap(side => {
      const steps = serial[side === "first" ? 0 : 1].steps.filter(step => step.side === side);
      return steps.slice(1).map((step, index) => ({ side, after: index + 1, before: step.name }));
    });
    const chosen = orders.slice(0, left);
    if (chosen.length < orders.length) truncated = true;
    left -= chosen.length;

    // Where one threw, the other may have run as if alone.
    const lone = new Map<string, Promise<Compared>>();
    const without = (thrown: readonly ConcurrencySide[]) => {
      const key = thrown.join();
      if (!lone.has(key)) lone.set(key, thrown.length === 2 ? opened(read).then(state => compared.comparable(state, []))
        : execute(pair, [[other(thrown[0]!), Infinity]]).then(run => run.compared));
      return lone.get(key)!;
    };
    const threwIn = (run: Run<State>) => (["first", "second"] as const).filter((_, index) => "threw" in run.answers[index]!);
    const ends = await inTurn(chosen, async stopped => {
      const run = await execute(pair, [[stopped.side, stopped.after], [other(stopped.side), Infinity]], own);
      const stuck = run.stuck.length > 0;
      if (!stuck) {
        const alike = serial.map(end => compared.same(end.compared, run.compared, "both"));
        if (alike.includes(true)) return undefined;
        if (alike.includes(undefined)) { uncompared = true; return undefined; }
      }
      const thrown = threwIn(run);
      // A serial order says what the state should be only where whoever threw now threw there too: otherwise its writes should not be here.
      const allowed = stuck || serial.some(end => thrown.every(side => threwIn(end).includes(side)) && compared.same(end.compared, run.compared, "state") !== false)
        || thrown.length > 0 && compared.same(await without(thrown), run.compared, "state") !== false;
      return { stopped, run, kind: stuck ? "stuck" as const : allowed ? "answer" as const : "state" as const };
    });

    const found = new Map<string, ConcurrencyFailure<State>>();
    let accepted = 0;
    let failed = 0;
    const endOf = ({ answers, state }: Run<State>): ConcurrencyEnd<State> => ({ answers, state });
    for (const end of ends) {
      if (end === undefined) continue;
      const { stopped, run, kind } = end;
      const finding = { operations: pair, stopped, steps: run.steps, ...endOf(run), serial: [endOf(ahead), endOf(behind)] as const };
      if (kind !== "stuck") {
        const answer: unknown = accepts === undefined ? false : accepts(copyOf({ ...finding, kind }));
        if (typeof answer !== "boolean") throw new SpecificationError(`accepts must answer a boolean, but answered ${show(answer)}`);
        if (answer) { accepted++; continue; }
      }
      failed++;
      const same = found.get(kind);
      if (same) { found.set(kind, { ...same, alike: same.alike + 1 }); continue; }
      const nearestIn = (ends: readonly Run<State>[], of: "state" | "answers") => ends.map(end => ({ end, places: apart(run.compared, end.compared, of) }))
        .sort((left, right) => left.places.length - right.places.length)[0]!;
      const tell = (): string => {
        if (kind === "stuck") {
          return run.stuck.length === 2 ? "each waits for the other and neither goes on"
            : `${nameIn(pair, run.stuck[0]!)} never ends, though ${nameIn(pair, other(run.stuck[0]!))} has`;
        }
        if (kind === "state") {
          const { end, places } = nearestIn(serial, "state");
          return compared.same(end.compared, run.compared, "state") === false ? `the state is one neither serial order ends in: it differs at ${placesOf(places)}`
            : `the state is not what is left without ${threwIn(run).map(side => nameIn(pair, side)).join(" and ")}, which threw`;
        }
        const alike = serial.filter(end => compared.same(end.compared, run.compared, "state") !== false);
        const answered = serial.find(end => deepEqual(end.compared.unnamed.answers, run.compared.unnamed.answers));
        const inOrder = (end: Run<State>) => (end === ahead ? ["first", "second"] as const : ["second", "first"] as const).map(side => nameIn(pair, side)).join(" and then ");
        if (answered && alike.length === 1 && alike[0] !== answered) return `the state is that of ${inOrder(alike[0]!)}, but the answers are those of ${inOrder(answered)}`;
        const { end, places } = nearestIn(alike.length > 0 ? alike : serial, "answers");
        const answersOf = ({ compared }: Run<State>) => compared.unnamed.answers;
        const threw = run.answers.flatMap((answer, index) => !("threw" in answer) || deepEqual(answersOf(run)[index], answersOf(end)[index]) ? [] : [`${pair[index]} threw ${show(messageOf(answer.threw))}`]);
        return `the answers are none a serial order gives: ${threw.length > 0 ? threw.join(" and ") : `they differ at ${placesOf(places)}`}`;
      };
      const [held, beside] = stopped.side === "first" ? pair : [pair[1], pair[0]];
      found.set(kind, { ...finding, kind, alike: 0, reason: `With ${beside === held ? `another ${beside}` : beside} run while ${held} was held before its step ${stopped.after + 1} (${stopped.before}), ${tell()}` });
    }
    failures.push(...found.values());
    const refused = [...new Set(pair.filter((_, index) => serial.every(end => "threw" in end.answers[index]!)))];
    tried.push({ operations: pair, orders: chosen.length, failed, accepted, ...(refused.length > 0 ? { refused } : {}) });
  }
  const orders = maxOrders - left;
  const reason = truncated ? `maxOrders (${maxOrders}) was reached with orders left to try`
    : uncompared ? "Some ends were left uncompared: too many of the texts made anew are alike in all but what refers to what"
    : orders === 0 ? "No operation has two steps, so none was held while another ran" : undefined;
  const report = { orders, pairs: tried, ...(reason === undefined ? {} : { reason }) };
  if (failures.length > 0) return { status: "failed", ...report, failure: failures[0]!, failures };
  return { status: reason !== undefined ? "undetermined" : "passed", ...report };
}
