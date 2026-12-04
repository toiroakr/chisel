import { SpecificationError } from "./errors.js";
import { deepEqual } from "./equal.js";

// The Informal Systems Trace Format (Apalache ADR-015): one JSON document, `#meta`, `vars` and `states`.
// Only the tags Quint 0.35.0 writes for what a chisel state holds are used: an integer is `{"#bigint": "<digits>"}`;
// strings, booleans, lists and records are plain JSON.
// A value with no stable tag throws instead of being written as something close: ADR-015 has no tag for a decimal
// or a float (a decimal written as a string would read back as text), nor for a temporal value, null or a class instance.

export interface ItfTraceLike {
  readonly start: unknown;
  readonly steps: readonly { readonly after: unknown }[];
  readonly reason?: string;
  // The state the run returns to (a lasso, as `checkMachine` finds for liveness), written as ITF's `loop`.
  readonly loopState?: number;
  // Without `loopState`: the command index of the loop, taken as the state index only when every command is one step.
  readonly commands?: readonly unknown[];
  readonly loop?: number;
}

export interface ItfOptions {
  // The state fields to write, in the order `vars` lists them. By default every field any state holds, sorted.
  readonly vars?: readonly string[];
  // Written as `#meta.source`.
  readonly source?: string;
  // Written as `#meta.description`; the counterexample's reason by default.
  readonly description?: string;
}

export interface ItfDocument {
  readonly "#meta": { readonly format: "ITF"; readonly "format-description": string; readonly source?: string; readonly status: "violation"; readonly description?: string };
  readonly vars: readonly string[];
  readonly states: readonly ({ readonly "#meta": { readonly index: number } } & Readonly<Record<string, unknown>>)[];
  readonly loop?: number;
}

const isRecord = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null && !Array.isArray(value) && Object.getPrototypeOf(value) === Object.prototype;

function tagged(value: unknown, path: string): unknown {
  if (typeof value === "string" || typeof value === "boolean") return value;
  if (typeof value === "bigint") return { "#bigint": value.toString() };
  if (typeof value === "number") {
    if (Object.is(value, -0)) throw new SpecificationError(`ITF has no tag for negative zero, found at ${path}`);
    if (!Number.isSafeInteger(value)) throw new SpecificationError(`ITF has no tag for the number ${value}, found at ${path}: only integers are written (as #bigint)`);
    return { "#bigint": String(value) };
  }
  if (Array.isArray(value)) return value.map((item, index) => {
    if (item === undefined) throw new SpecificationError(`ITF has no tag for undefined, found at ${path}[${index}]`);
    return tagged(item, `${path}[${index}]`);
  });
  if (isRecord(value)) {
    const entries: [string, unknown][] = [];
    for (const [key, item] of Object.entries(value)) {
      if (key.startsWith("#")) throw new SpecificationError(`ITF reads a key starting with # as a tag, so the field ${JSON.stringify(key)} at ${path} cannot be written`);
      if (item !== undefined) entries.push([key, tagged(item, `${path}.${key}`)]);
    }
    return Object.fromEntries(entries);
  }
  const kind = typeof value === "object" && value !== null
    ? (typeof (value as { toFixed?: unknown }).toFixed === "function" && typeof (value as { comparedTo?: unknown }).comparedTo === "function" ? "a decimal"
      : String((value as { [Symbol.toStringTag]?: unknown })[Symbol.toStringTag] ?? (value as object).constructor?.name ?? "an object"))
    : value === null ? "null" : typeof value;
  throw new SpecificationError(`ITF has no tag for ${kind}, found at ${path}`);
}

export function toItf(trace: ItfTraceLike, options: ItfOptions = {}): ItfDocument {
  const states = [trace.start, ...trace.steps.map(step => step.after)];
  // A state that is no object (a counter, a phase) is the one variable `vars` names, `state` by default.
  const whole = states.map(isRecord);
  if (whole.some(Boolean) && !whole.every(Boolean)) throw new SpecificationError("ITF writes a state as variables, but some states are objects and some are not");
  const objects = whole[0]!;
  const vars = options.vars ?? (objects ? [...new Set(states.flatMap(state => Object.entries(state as object).filter(([, value]) => value !== undefined).map(([key]) => key)))].sort() : ["state"]);
  if (!objects && vars.length !== 1) throw new SpecificationError("A state that is not an object is one variable: vars must name exactly one");
  if (new Set(vars).size !== vars.length) throw new SpecificationError("vars names a variable twice");
  if (objects) for (const name of vars) {
    if (!states.some(state => (state as Record<string, unknown>)[name] !== undefined)) throw new SpecificationError(`vars names ${JSON.stringify(name)}, which no state holds`);
  }
  for (const name of vars) if (name.startsWith("#")) throw new SpecificationError(`ITF reads a name starting with # as a tag, so the variable ${JSON.stringify(name)} cannot be written`);
  const fields = states.map((state, index): Record<string, unknown> => {
    if (!objects) return { [vars[0]!]: state };
    const record = state as Record<string, unknown>;
    for (const key of Object.keys(record)) {
      if (record[key] !== undefined && !vars.includes(key)) throw new SpecificationError(`State ${index} holds the field ${JSON.stringify(key)}, which vars does not list, so it would be lost`);
    }
    return record;
  });
  const description = options.description ?? trace.reason;
  const loop = trace.loopState ?? (trace.loop !== undefined && trace.commands?.length === trace.steps.length ? trace.loop : undefined);
  if (trace.loop !== undefined && loop === undefined) throw new SpecificationError("The trace has a loop but not the state it returns to (loopState), and its commands are not one step each");
  if (loop !== undefined && (!Number.isInteger(loop) || loop < 0 || loop >= states.length)) throw new SpecificationError(`The loop ${loop} is no state of a trace of ${states.length} states`);
  if (loop !== undefined && !deepEqual(states[loop], states[states.length - 1])) throw new SpecificationError(`The loop ${loop} is not a lasso: the last state is not the state ${loop} it should return to`);
  return {
    "#meta": { format: "ITF", "format-description": "https://apalache-mc.org/docs/adr/015adr-trace.html",
      ...(options.source === undefined ? {} : { source: options.source }), status: "violation",
      ...(description === undefined ? {} : { description }) },
    vars,
    ...(loop === undefined ? {} : { loop }),
    states: fields.map((state, index) => ({ "#meta": { index },
      ...Object.fromEntries(vars.flatMap(name => state[name] === undefined ? [] : [[name, tagged(state[name], `state ${index}.${name}`)] as const])) })),
  };
}

function untagged(value: unknown, path: string, integers: "safe" | "bigint"): unknown {
  if (typeof value === "string" || typeof value === "boolean") return value;
  if (Array.isArray(value)) return value.map((item, index) => untagged(item, `${path}[${index}]`, integers));
  if (isRecord(value)) {
    const keys = Object.keys(value);
    const tag = keys.find(key => key.startsWith("#"));
    if (tag === undefined) return Object.fromEntries(keys.map(key => [key, untagged(value[key], `${path}.${key}`, integers)]));
    const digits = value["#bigint"];
    if (tag === "#bigint" && keys.length === 1 && typeof digits === "string" && /^-?\d+$/.test(digits)) {
      const integer = BigInt(digits);
      return integers === "bigint" || integer > BigInt(Number.MAX_SAFE_INTEGER) || integer < BigInt(Number.MIN_SAFE_INTEGER) ? integer : Number(integer);
    }
    throw new SpecificationError(`ITF tag ${tag} at ${path} is not one chisel states hold`);
  }
  throw new SpecificationError(`Not an ITF value at ${path}`);
}

// Reads a document `toItf` writes (or Quint writes, where it holds only the tags above) back to states.
// Integers read as numbers where they are safe and as bigints otherwise, or all as bigints with `integers: "bigint"`.
export function fromItf(input: string | unknown, options: { readonly integers?: "safe" | "bigint" } = {}): { readonly vars: readonly string[]; readonly states: readonly Record<string, unknown>[]; readonly loop?: number } {
  const document = typeof input === "string" ? JSON.parse(input) as unknown : input;
  if (!isRecord(document) || !isRecord(document["#meta"]) || document["#meta"].format !== "ITF") throw new SpecificationError("Not an ITF document: #meta.format is not \"ITF\"");
  const { vars, states } = document;
  if (!Array.isArray(vars) || !vars.every(name => typeof name === "string")) throw new SpecificationError("An ITF document lists its vars as strings");
  if (!Array.isArray(states)) throw new SpecificationError("An ITF document holds its states as a list");
  const loop = document["loop"];
  if (loop !== undefined && (!Number.isInteger(loop) || (loop as number) < 0 || (loop as number) >= states.length)) throw new SpecificationError(`The ITF loop ${String(loop)} is no index of the ${states.length} states`);
  return { vars: vars as string[], ...(loop === undefined ? {} : { loop: loop as number }), states: states.map((state, index) => {
    if (!isRecord(state)) throw new SpecificationError(`ITF state ${index} is not an object`);
    return Object.fromEntries(Object.entries(state).filter(([key]) => key !== "#meta")
      .map(([key, item]) => [key, untagged(item, `state ${index}.${key}`, options.integers ?? "safe")]));
  }) };
}
