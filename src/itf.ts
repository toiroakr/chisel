import { SpecificationError } from "./errors.js";
import { deepEqual } from "./equal.js";
import type { AnySchema } from "./schema.js";

// The Informal Systems Trace Format (Apalache ADR-015): one JSON document, `#meta`, `vars` and `states`.
// Only the tags Quint 0.35.0 writes for what a chisel state holds are used: an integer is `{"#bigint": "<digits>"}`;
// strings, booleans and lists are plain JSON. Given the state's schema a record is `{"#map": [[key, value], ...]}` and a sum
// `{"tag": <case>, "value": <the case's other fields, or {"#tup": []} for none>}`, and `mbt::nondetPicks` holds each pick as `Some(pick)`.
// A value with no stable tag throws instead of being written as something close: ADR-015 has no tag for a decimal
// or a float (a decimal written as a string would read back as text), nor for a temporal value, null or a class instance.

export interface ItfTraceLike {
  readonly start: unknown;
  readonly steps: readonly { readonly after: unknown; readonly command?: unknown }[];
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
  // The status of the run, `#meta.status`: `ok` for a run that held, `violation` for a counterexample. By default `violation`
  // when the trace holds a `reason` or a loop (what `checkMachine` finds) and `ok` otherwise.
  readonly status?: "ok" | "violation";
  // The schema of the state. Without it a record is written as a plain JSON object and a sum as its fields; with it a
  // `record` is a `#map` and a `variants` value is `{ tag, value }`, as Quint writes them.
  readonly schema?: AnySchema;
  // The variables written as `#set` (a list without a repeated element), which a chisel schema does not tell from a list.
  readonly sets?: readonly string[];
  // Writes `mbt::actionTaken` (the command's name, `init` for the first state) and `mbt::nondetPicks` (the command's other fields, as `Some`) into every state,
  // as `quint run --mbt` does, so a Quint model-based-testing driver can follow the trace. `command` is the machine's command schema, which says whether a
  // command is a string or a sum whose tag names it. Every step must carry its command.
  readonly mbt?: { readonly command: AnySchema };
}

export interface ItfDocument {
  readonly "#meta": { readonly format: "ITF"; readonly "format-description": string; readonly source?: string; readonly status: "ok" | "violation"; readonly description?: string };
  readonly vars: readonly string[];
  readonly states: readonly ({ readonly "#meta": { readonly index: number } } & Readonly<Record<string, unknown>>)[];
  readonly loop?: number;
}

const isRecord = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null && !Array.isArray(value) && Object.getPrototypeOf(value) === Object.prototype;

const PICKS = "mbt::nondetPicks";
const UNIT = { "#tup": [] as never[] };
const shapeOf = (schema: AnySchema | undefined, key: string): AnySchema | undefined =>
  schema?.kind === "object" ? (schema as unknown as { shape: Readonly<Record<string, AnySchema>> }).shape[key] : undefined;
const inner = (schema: AnySchema | undefined): AnySchema | undefined => {
  let current = schema;
  while (current?.kind === "optional") current = (current as unknown as { schema: AnySchema }).schema;
  return current;
};

function tagged(value: unknown, path: string, schema?: AnySchema): unknown {
  schema = inner(schema);
  if (typeof value === "string" || typeof value === "boolean") return value;
  if (typeof value === "bigint") return { "#bigint": value.toString() };
  if (typeof value === "number") {
    if (Object.is(value, -0)) throw new SpecificationError(`ITF has no tag for negative zero, found at ${path}`);
    if (!Number.isSafeInteger(value)) throw new SpecificationError(`ITF has no tag for the number ${value}, found at ${path}: only integers are written (as #bigint)`);
    return { "#bigint": String(value) };
  }
  if (Array.isArray(value)) {
    const element = schema?.kind === "array" ? (schema as unknown as { element: AnySchema }).element : undefined;
    return value.map((item, index) => {
      if (item === undefined) throw new SpecificationError(`ITF has no tag for undefined, found at ${path}[${index}]`);
      return tagged(item, `${path}[${index}]`, element);
    });
  }
  if (isRecord(value)) {
    if (schema?.kind === "record") {
      const element = (schema as unknown as { value: AnySchema }).value;
      return { "#map": Object.entries(value).filter(([, item]) => item !== undefined).map(([key, item]) => [key, tagged(item, `${path}.${key}`, element)]) };
    }
    if (schema?.kind === "variants") {
      const { discriminant, variants } = schema as unknown as { discriminant: string; variants: Readonly<Record<string, AnySchema>> };
      const tag = value[discriminant];
      if (typeof tag !== "string" || !Object.hasOwn(variants, tag)) throw new SpecificationError(`ITF writes a sum as { tag, value }, but ${path} does not name a case in ${JSON.stringify(discriminant)}`);
      const { [discriminant]: _tag, ...rest } = value;
      return { tag, value: Object.values(rest).every(item => item === undefined) ? UNIT : tagged(rest, path, variants[tag]) };
    }
    const entries: [string, unknown][] = [];
    for (const [key, item] of Object.entries(value)) {
      if (key.startsWith("#")) throw new SpecificationError(`ITF reads a key starting with # as a tag, so the field ${JSON.stringify(key)} at ${path} cannot be written`);
      if (item !== undefined) entries.push([key, tagged(item, `${path}.${key}`, shapeOf(schema, key))]);
    }
    return Object.fromEntries(entries);
  }
  const kind = typeof value === "object" && value !== null
    ? (typeof (value as { toFixed?: unknown }).toFixed === "function" && typeof (value as { comparedTo?: unknown }).comparedTo === "function" ? "a decimal"
      : String((value as { [Symbol.toStringTag]?: unknown })[Symbol.toStringTag] ?? (value as object).constructor?.name ?? "an object"))
    : value === null ? "null" : typeof value;
  throw new SpecificationError(`ITF has no tag for ${kind}, found at ${path}`);
}

function variable(name: string, value: unknown, path: string, schema: AnySchema | undefined, sets: readonly string[], pickCase?: AnySchema): unknown {
  if (name === PICKS && isRecord(value)) return Object.fromEntries(Object.entries(value).filter(([, pick]) => pick !== undefined)
    .map(([key, pick]) => [key, { tag: "Some", value: tagged(pick, `${path}.${key}`, shapeOf(pickCase, key)) }]));
  if (!sets.includes(name)) return tagged(value, path, schema);
  if (!Array.isArray(value)) throw new SpecificationError(`${path} is written as a #set, but it is not a list`);
  const repeated = value.findIndex((item, index) => value.findIndex(other => deepEqual(other, item)) !== index);
  if (repeated >= 0) throw new SpecificationError(`${path}[${repeated}] repeats an element, so the list cannot be written as a #set`);
  return { "#set": tagged(value, path, schema) };
}

const ACTION = "mbt::actionTaken";

// The states with the two variables added, and for each the schema of the fields the command's picks hold.
function withCommands(trace: ItfTraceLike, command: AnySchema): { readonly states: unknown[]; readonly cases: (AnySchema | undefined)[] } {
  const sum = command.kind === "variants" ? command as unknown as { discriminant: string; variants: Readonly<Record<string, AnySchema>> } : undefined;
  const tag = sum?.discriminant;
  const states = [trace.start, ...trace.steps.map(step => step.after)];
  if (!states.every(isRecord)) throw new SpecificationError("mbt writes variables beside the state's own, so the state must be an object; a state that is not is one variable, `state`, with nothing to hold them");
  for (const name of [ACTION, PICKS]) if (states.some(state => Object.hasOwn(state, name))) throw new SpecificationError(`mbt writes ${JSON.stringify(name)} into each state, and the state already has a field of that name`);
  const cases: (AnySchema | undefined)[] = [];
  const decorated = states.map((state, index) => {
    if (index === 0) { cases.push(undefined); return { ...state as object, [ACTION]: "init", [PICKS]: {} }; }
    const taken = trace.steps[index - 1]!.command;
    if (taken === undefined) throw new SpecificationError(`mbt needs the command of every step, and step ${index} has none`);
    if (tag === undefined) {
      if (typeof taken !== "string") throw new SpecificationError(`mbt cannot name the command at step ${index}: a command that is not a sum is named by itself only when it is a string`);
      if (command.kind === "enum" && command.parse(taken).success === false) throw new SpecificationError(`mbt cannot name the command at step ${index}: ${JSON.stringify(taken)} is not a value of the command schema`);
      cases.push(undefined);
      return { ...state as object, [ACTION]: taken, [PICKS]: {} };
    }
    const { [tag]: action, ...picks } = isRecord(taken) ? taken : {};
    if (typeof action !== "string") throw new SpecificationError(`mbt cannot name the command at step ${index}: it has no string ${JSON.stringify(tag)}`);
    if (!Object.hasOwn(sum!.variants, action)) throw new SpecificationError(`mbt cannot name the command at step ${index}: ${JSON.stringify(action)} is no case of the command schema`);
    cases.push(sum!.variants[action]);
    return { ...state as object, [ACTION]: action, [PICKS]: picks };
  });
  return { states: decorated, cases };
}

export function toItf(trace: ItfTraceLike, options: ItfOptions = {}): ItfDocument {
  const plain = [trace.start, ...trace.steps.map(step => step.after)];
  const decorated = options.mbt === undefined ? undefined : withCommands(trace, options.mbt.command);
  const states = decorated?.states ?? plain;
  // A state that is no object (a counter, a phase) is the one variable `vars` names, `state` by default.
  const whole = states.map(isRecord);
  if (whole.some(Boolean) && !whole.every(Boolean)) throw new SpecificationError("ITF writes a state as variables, but some states are objects and some are not");
  const objects = whole[0]!;
  const vars = options.vars !== undefined ? [...options.vars, ...options.mbt === undefined ? [] : [ACTION, PICKS].filter(name => !options.vars!.includes(name))] : (objects ? [...new Set(states.flatMap(state => Object.entries(state as object).filter(([, value]) => value !== undefined).map(([key]) => key)))].sort() : ["state"]);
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
  for (const name of options.sets ?? []) if (!vars.includes(name)) throw new SpecificationError(`sets names ${JSON.stringify(name)}, which is not one of the variables`);
  const loop = trace.loopState ?? (trace.loop !== undefined && trace.commands?.length === trace.steps.length ? trace.loop : undefined);
  if (trace.loop !== undefined && loop === undefined) throw new SpecificationError("The trace has a loop but not the state it returns to (loopState), and its commands are not one step each");
  if (loop !== undefined && (!Number.isInteger(loop) || loop < 0 || loop >= states.length)) throw new SpecificationError(`The loop ${loop} is no state of a trace of ${states.length} states`);
  if (loop !== undefined && !deepEqual(plain[loop], plain[plain.length - 1])) throw new SpecificationError(`The loop ${loop} is not a lasso: the last state is not the state ${loop} it should return to`);
  return {
    "#meta": { format: "ITF", "format-description": "https://apalache-mc.org/docs/adr/015adr-trace.html",
      ...(options.source === undefined ? {} : { source: options.source }),
      status: options.status ?? (trace.reason !== undefined || loop !== undefined ? "violation" : "ok"),
      ...(description === undefined ? {} : { description }) },
    vars,
    ...(loop === undefined ? {} : { loop }),
    states: fields.map((state, index) => ({ "#meta": { index },
      ...Object.fromEntries(vars.flatMap(name => state[name] === undefined ? [] : [[name, variable(name, state[name], `state ${index}.${name}`, objects ? shapeOf(options.schema, name) : options.schema, options.sets ?? [], decorated?.cases[index])] as const])) })),
  };
}

// The schema of the fields a command's case holds, which `mbt::nondetPicks` gives; the whole schema when the command is no sum.
const commandCase = (schema: AnySchema | undefined, action: unknown): AnySchema | undefined => {
  if (schema?.kind !== "variants") return schema;
  const { variants } = schema as unknown as { variants: Readonly<Record<string, AnySchema>> };
  return typeof action === "string" && Object.hasOwn(variants, action) ? variants[action] : undefined;
};

const isSet = (value: unknown): value is { "#set": unknown[] } => Array.isArray((value as { "#set"?: unknown })["#set"]);

function untagged(value: unknown, path: string, integers: "safe" | "bigint", schema?: AnySchema): unknown {
  schema = inner(schema);
  if (typeof value === "string" || typeof value === "boolean") return value;
  const element = schema?.kind === "array" ? (schema as unknown as { element: AnySchema }).element : undefined;
  if (Array.isArray(value)) return value.map((item, index) => untagged(item, `${path}[${index}]`, integers, element));
  if (isRecord(value)) {
    const keys = Object.keys(value);
    const tag = keys.find(key => key.startsWith("#"));
    if (tag === undefined) {
      if (schema?.kind === "variants" && keys.length === 2 && typeof value["tag"] === "string" && "value" in value) {
        const { discriminant, variants } = schema as unknown as { discriminant: string; variants: Readonly<Record<string, AnySchema>> };
        const name = value["tag"];
        const own = Object.hasOwn(variants, name) ? variants[name] : undefined;
        if (own === undefined) throw new SpecificationError(`ITF sum at ${path} names the case ${JSON.stringify(name)}, which the schema does not declare`);
        const payload = untagged(value["value"], path, integers, own);
        if (Array.isArray(payload) && payload.length === 0) return { [discriminant]: name };
        if (!isRecord(payload)) throw new SpecificationError(`ITF sum at ${path}: the value of the case ${JSON.stringify(name)} is not a record or an empty tuple`);
        return { [discriminant]: name, ...payload };
      }
      return Object.fromEntries(keys.map(key => [key, untagged(value[key], `${path}.${key}`, integers, schema?.kind === "record" ? (schema as unknown as { value: AnySchema }).value : shapeOf(schema, key))]));
    }
    const digits = value["#bigint"];
    if (tag === "#bigint" && keys.length === 1 && typeof digits === "string" && /^-?\d+$/.test(digits)) {
      const integer = BigInt(digits);
      return integers === "bigint" || integer > BigInt(Number.MAX_SAFE_INTEGER) || integer < BigInt(Number.MIN_SAFE_INTEGER) ? integer : Number(integer);
    }
    if (keys.length === 1 && tag === "#tup" && Array.isArray(value["#tup"])) return (value["#tup"] as unknown[]).map((item, index) => untagged(item, `${path}[${index}]`, integers));
    if (keys.length === 1 && isSet(value)) return value["#set"].map((item, index) => untagged(item, `${path}[${index}]`, integers, element));
    if (keys.length === 1 && tag === "#map" && Array.isArray(value["#map"])) {
      const valueSchema = schema?.kind === "record" ? (schema as unknown as { value: AnySchema }).value : undefined;
      const entries: [string, unknown][] = [];
      for (const pair of value["#map"] as unknown[]) {
        if (!Array.isArray(pair) || pair.length !== 2) throw new SpecificationError(`ITF #map at ${path} holds an entry that is not a [key, value] pair`);
        if (typeof pair[0] !== "string") throw new SpecificationError(`ITF #map at ${path} has a key that is not a string, which a chisel record cannot hold`);
        if (entries.some(([key]) => key === pair[0])) throw new SpecificationError(`ITF #map at ${path} holds the key ${JSON.stringify(pair[0])} twice`);
        entries.push([pair[0], untagged(pair[1], `${path}.${pair[0]}`, integers, valueSchema)]);
      }
      return Object.fromEntries(entries);
    }
    throw new SpecificationError(`ITF tag ${tag} at ${path} is not one chisel states hold`);
  }
  throw new SpecificationError(`Not an ITF value at ${path}`);
}

// A pick Quint records is `Some(value)` or `None`: the value is the field, and `None` leaves the field out.
function picks(value: unknown, path: string, integers: "safe" | "bigint", schema?: AnySchema): unknown {
  if (!isRecord(value)) return untagged(value, path, integers);
  const field = (key: string) => shapeOf(schema, key);
  return Object.fromEntries(Object.entries(value).flatMap(([key, pick]) => {
    if (isRecord(pick) && Object.keys(pick).length === 2 && typeof pick["tag"] === "string" && "value" in pick && (pick["tag"] === "Some" || pick["tag"] === "None")) {
      return pick["tag"] === "None" ? [] : [[key, untagged(pick["value"], `${path}.${key}`, integers, field(key))] as const];
    }
    return [[key, untagged(pick, `${path}.${key}`, integers, field(key))] as const];
  }));
}

// Reads a document `toItf` writes (or Quint writes) back to states: `#map` as a record (string keys only), `#set` and `#tup` as lists, and, given `schema`, `{ tag, value }` as the sum's case; `mbt::nondetPicks` is read as the command's fields.
// Integers read as numbers where they are safe and as bigints otherwise, or all as bigints with `integers: "bigint"`.
export function fromItf(input: string | unknown, options: { readonly integers?: "safe" | "bigint"; readonly schema?: AnySchema; readonly commandSchema?: AnySchema } = {}): { readonly vars: readonly string[]; readonly status?: string; readonly states: readonly Record<string, unknown>[]; readonly loop?: number } {
  const document = typeof input === "string" ? JSON.parse(input) as unknown : input;
  if (!isRecord(document) || !isRecord(document["#meta"]) || document["#meta"].format !== "ITF") throw new SpecificationError("Not an ITF document: #meta.format is not \"ITF\"");
  const { vars, states } = document;
  if (!Array.isArray(vars) || !vars.every(name => typeof name === "string")) throw new SpecificationError("An ITF document lists its vars as strings");
  if (!Array.isArray(states)) throw new SpecificationError("An ITF document holds its states as a list");
  const loop = document["loop"];
  if (loop !== undefined && (!Number.isInteger(loop) || (loop as number) < 0 || (loop as number) >= states.length)) throw new SpecificationError(`The ITF loop ${String(loop)} is no index of the ${states.length} states`);
  const status = document["#meta"].status;
  const objects = options.schema?.kind === "object";
  return { vars: vars as string[], ...(typeof status === "string" ? { status } : {}), ...(loop === undefined ? {} : { loop: loop as number }), states: states.map((state, index) => {
    if (!isRecord(state)) throw new SpecificationError(`ITF state ${index} is not an object`);
    return Object.fromEntries(Object.entries(state).filter(([key]) => key !== "#meta")
      .map(([key, item]) => [key, key === PICKS ? picks(item, `state ${index}.${key}`, options.integers ?? "safe", commandCase(options.commandSchema, state["mbt::actionTaken"]))
        : untagged(item, `state ${index}.${key}`, options.integers ?? "safe", objects ? shapeOf(options.schema, key) : key === "state" ? options.schema : undefined)]));
  }) };
}
