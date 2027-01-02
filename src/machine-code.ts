// The parts `machine-step.ts` reads, written as one JavaScript module and compiled by the engine. What `terms` reads off functions comes to thousands of parts, each
// a closure that calls others, and a search runs them by the million: written out, the engine compiles them as it does any function. Each part answers as its
// closure does; a value bound to a name is worked out where it is first read and charged then, if at all. Where the platform compiles no text (a content security policy), the closures run.
import { snapshotValue } from "./data.js";
import { isRational } from "./exact.js";
import type { Rational } from "./exact.js";
import { compared } from "./machine-fast.js";
import { elementType, holdsObjects, isOf, plainSchema } from "./machine-types.js";
import type { Type } from "./machine-types.js";
import { evaluate, operate } from "./model.js";
import { fieldOf, measured, relationHolds } from "./rule.js";
import type { Measure, Rule } from "./rule.js";
import type { Schema } from "./schema.js";

type AnySchema = Schema<unknown>;
// Of a place, `sure`: how many of its keys lead from one object to the next whatever the value is, and `list`: whether a list is what stands there.
// What a part does, over the parts it reads. `takes`: the schema a value is parsed with, where its type does not show that parsing it answers it again.
export type Doing =
  | { readonly do: "place"; readonly slot: number; readonly keys: readonly string[]; readonly measure: Measure; readonly sure: number; readonly list: boolean }
  | { readonly do: "linear"; readonly constant: number; readonly parts: readonly { readonly of: Part; readonly coefficient: number }[] }
  | { readonly do: "at"; readonly list: Part; readonly index: Part; readonly rest: readonly string[]; readonly measure: Measure }
  | { readonly do: "and" | "or"; readonly parts: readonly Part[] }
  | { readonly do: "not"; readonly of: Part }
  | { readonly do: "compare"; readonly operator: Extract<Rule, { kind: "compare" }>["operator"]; readonly left: Part; readonly right: Part }
  | { readonly do: "relation"; readonly relation: Extract<Rule, { kind: "relation" }>["relation"]; readonly subject: Part; readonly other: Part }
  | { readonly do: "all" | "any"; readonly slot: number; readonly of: Part; readonly each: Part }
  | { readonly do: "bind"; readonly slot: number; readonly value: Part; readonly takes: AnySchema | undefined; readonly body: Part }
  | { readonly do: "choose"; readonly condition: Part; readonly yes: Part; readonly yesCost: number; readonly no: Part; readonly noCost: number }
  | { readonly do: "map"; readonly values: Part; readonly slot: number; readonly element: AnySchema | undefined; readonly body: Part; readonly output: AnySchema | undefined; readonly cost: number }
  | { readonly do: "fold"; readonly values: Part; readonly slot: number; readonly element: AnySchema | undefined; readonly seed: Part; readonly initial: AnySchema | undefined; readonly kept: number; readonly body: Part; readonly output: AnySchema | undefined; readonly cost: number }
  | { readonly do: "construct"; readonly of: Part; readonly schema: AnySchema }
  | { readonly do: "operation" | "temporal"; readonly node: unknown; readonly left: Part; readonly right: Part }
  | { readonly do: "list"; readonly parts: readonly Part[] }
  | { readonly do: "object"; readonly keys: readonly string[]; readonly parts: readonly Part[] }
  | { readonly do: "refuse" };
export interface Part { readonly id: number; readonly free: readonly number[]; readonly type?: Type; readonly doing?: Doing; readonly value?: unknown; readonly held?: boolean }

const partsOf = (doing: Doing): readonly Part[] => {
  switch (doing.do) {
    case "place": case "refuse": return [];
    case "linear": return doing.parts.map(part => part.of);
    case "at": return [doing.list, doing.index];
    case "and": case "or": case "list": case "object": return doing.parts;
    case "not": case "construct": return [doing.of];
    case "compare": case "operation": case "temporal": return [doing.left, doing.right];
    case "relation": return [doing.subject, doing.other];
    case "all": case "any": return [doing.of, doing.each];
    case "bind": return [doing.value, doing.body];
    case "choose": return [doing.condition, doing.yes, doing.no];
    case "map": return [doing.values, doing.body];
    case "fold": return [doing.values, doing.seed, doing.body];
  }
};

// A part longer than this is a function of its own, as is one more than one part reads: the engine compiles functions, and leaves a very long one to its interpreter.
const LONG = 1200;
// One shorter than this is written again wherever it is read.
const SHORT = 100;
// What only puts together the answers of others, which keep theirs, is not worth keeping.
const PASSING = new Set(["and", "or", "not", "compare", "relation"]);
const WALKS = new Set(["all", "any", "map", "fold"]);

// What the written code calls. Each says what the closure of its part says.
const helpers = (refuse: () => never) => ({
  refuse, compared, operate, fieldOf, is: Object.is,
  timed: (node: unknown, left: unknown, right: unknown) => evaluate("temporal", node as never, left, right),
  take: (schema: AnySchema, value: unknown) => { const result = schema.parse(value); return result.success ? snapshotValue(result.value) : refuse(); },
  made: (schema: AnySchema, value: unknown) => { const result = schema.parse(value); return result.success ? result.value : refuse(); },
  size: (value: unknown, measure: Measure) => value === undefined ? undefined : measure === "length" && Array.isArray(value) ? value.length : measured(value, measure),
  whole: (value: number) => Number.isSafeInteger(value) ? value : refuse(),
  list: (value: unknown) => Array.isArray(value) ? value : refuse(),
  rel: (relation: never, subject: unknown, other: unknown) => subject === undefined || other === undefined || relationHolds(relation, subject, other),
  sum1: (constant: number, by: number, found: unknown) => {
    if (found === undefined) return undefined;
    const part = typeof found === "number" ? found * by : NaN, total = constant + part;
    if (!Number.isSafeInteger(found) || !Number.isSafeInteger(part) || !Number.isSafeInteger(total)) refuse();
    return total === 0 ? 0 : total;
  },
  sum2: (constant: number, by: number, found: unknown, other: number, more: unknown) => {
    if (found === undefined) return undefined;
    const part = typeof found === "number" ? found * by : NaN, before = constant + part;
    if (!Number.isSafeInteger(found) || !Number.isSafeInteger(part) || !Number.isSafeInteger(before)) refuse();
    if (more === undefined) return undefined;
    const rest = typeof more === "number" ? more * other : NaN, total = before + rest;
    if (!Number.isSafeInteger(more) || !Number.isSafeInteger(rest) || !Number.isSafeInteger(total)) refuse();
    return total === 0 ? 0 : total;
  },
  // Whether what may be a value of any kind, or none, is the number, boolean or plain text written.
  same: (found: unknown, value: unknown) => found === undefined || found === value || (typeof found !== typeof value || typeof value === "string") && compared("==", found, value),
  unlike: (found: unknown, value: unknown) => found === undefined || found !== value && (typeof found === typeof value && typeof value !== "string" || compared("!=", found, value)),
  alike: (a: Rational, b: Rational) => a.numerator === b.numerator && a.denominator === b.denominator,
  sum: (constant: number, ...parts: unknown[]) => {
    let total = constant;
    for (let index = 0; index < parts.length; index += 2) {
      const found = parts[index + 1];
      if (found === undefined) return undefined;
      const by = typeof found === "number" ? found * (parts[index] as number) : NaN;
      total += by;
      if (!Number.isSafeInteger(found) || !Number.isSafeInteger(by) || !Number.isSafeInteger(total)) refuse();
    }
    return total === 0 ? 0 : total;
  },
  pick: (items: unknown, at: unknown, rest: readonly string[], measure: Measure) => {
    if (!Array.isArray(items) || typeof at !== "number" || !Number.isInteger(at) || at < 0 || at >= items.length) return undefined;
    let found: unknown = items[at];
    for (const key of rest) found = fieldOf(found, key);
    return found === undefined || measure === "value" ? found : measured(found, measure);
  },
});

export interface Written { readonly run: (given: readonly unknown[]) => unknown; readonly spent: () => number }

// The program that answers `root`, charged `cost` steps as it is entered and no more than `limit` in all; `undefined` where the platform compiles no text.
export function writtenProgram(root: Part, { roots, cost, limit, refuse }: { readonly roots: readonly AnySchema[]; readonly cost: number; readonly limit: number; readonly refuse: () => never }): Written | undefined {
  const reads = new Map<number, number>(), walks = new Map<number, boolean>();
  // Whether no Decimal and no temporal value is met anywhere, so that no comparison throws.
  let comparable = roots.every(orderly);
  const visit = (part: Part): boolean => {
    const times = reads.get(part.id) ?? 0;
    reads.set(part.id, times + 1);
    if (times > 0) return walks.get(part.id) ?? false;
    const { doing } = part;
    if (comparable) comparable = doing === undefined ? orderlyValue(part.value) : doing.do === "operation" ? isOf(part.type, "rational") || isOf(part.type, "integer") || (doing.node as { readonly operator: string }).operator === "append"
      : doing.do !== "temporal" && (["takes", "schema", "element", "initial", "output"] as const).map(key => (doing as { readonly [Key in typeof key]?: AnySchema })[key]).every(one => one === undefined || orderly(one));
    let walking = doing !== undefined && WALKS.has(doing.do);
    for (const below of doing === undefined ? [] : partsOf(doing)) if (visit(below)) walking = true;
    walks.set(part.id, walking);
    return walking;
  };
  visit(root);

  const constants: unknown[] = [], names = new Map<unknown, string>(), functions: string[] = [], written = new Map<number, string>();
  const slots = new Set<number>(Array.from(roots, (_, index) => index)), slot = (index: number) => { slots.add(index); return `s${index}`; };
  const constant = (value: unknown): string => {
    if (typeof value === "string" || typeof value === "boolean" || value === null) return JSON.stringify(value);
    if (typeof value === "number" && Number.isFinite(value)) return Object.is(value, -0) ? "(-0)" : `(${value})`;
    if (value === undefined) return "undefined";
    let name = names.get(value);
    if (name === undefined) { names.set(value, name = `k${constants.length}`); constants.push(value); }
    return name;
  };
  let made = 0;
  // `body` as a function of its own, which keeps its last answer for what its slots held then where working it out again costs more than asking them.
  const hoisted = (statements: string, answer: string, free: readonly number[], keep: boolean, after = ""): string => {
    const name = `f${++made}`;
    if (!keep) functions.push(`function ${name}() { ${statements} const answer = ${answer}; ${after} return answer; }`);
    else {
      const held = free.map((_, index) => `${name}h${index}`);
      functions.push(`let ${[`${name}k = false`, `${name}a`, ...held].join(", ")};
function ${name}() {
  if (${[`${name}k`, ...free.map((one, index) => `H.is(${held[index]}, ${slot(one)})`)].join(" && ")}) return ${name}a;
  ${statements} const answer = ${answer}; ${after}
  ${free.map((one, index) => `${held[index]} = ${slot(one)};`).join(" ")} ${name}a = answer; ${name}k = true; return answer;
}`);
    }
    return `${name}()`;
  };
  // Whether a part always comes to an answer. One that may not (a sum past the safe integers, a quotient, a value its schema may refuse) is worked out where it stands,
  // so that a run stops where the general path does even if nothing reads the value.
  const settles = new Map<number, boolean>();
  const sound = (part: Part): boolean => {
    let known = settles.get(part.id);
    if (known === undefined) settles.set(part.id, known = part.doing === undefined || answers(part, part.doing));
    return known;
  };
  const answers = (part: Part, doing: Doing): boolean => {
    switch (doing.do) {
      case "place": return doing.measure === "value" || doing.measure === "length" && part.type !== undefined;
      // Lengths alone, which are far from the bound however they are weighed.
      case "linear": return Math.abs(doing.constant) + doing.parts.reduce((most, { coefficient }) => most + Math.abs(coefficient), 0) < 2 ** 20 && doing.parts.every(({ of }) => of.doing?.do === "place" && of.doing.measure === "length" && sound(of));
      case "at": return doing.measure === "value" && sound(doing.index);
      case "compare": return (comparable || (["integer", "rational", "boolean", "text"] as const).some(kind => bothOf(kind, doing.left, doing.right))) && sound(doing.left) && sound(doing.right);
      case "relation": return comparable && sound(doing.subject) && sound(doing.other);
      case "bind": return doing.takes === undefined && sound(doing.value) && sound(doing.body);
      case "map": return isList(doing.values) && doing.element === undefined && doing.output === undefined && sound(doing.values) && sound(doing.body);
      case "fold": return isList(doing.values) && doing.element === undefined && doing.initial === undefined && doing.output === undefined && sound(doing.values) && sound(doing.seed) && sound(doing.body);
      case "operation": {
        const { operator } = doing.node as { readonly operator: string };
        return (operator === "append" ? isList(doing.left) : ["add", "subtract", "multiply"].includes(operator) && bothOf("rational", doing.left, doing.right)) && sound(doing.left) && sound(doing.right);
      }
      case "and": case "or": case "not": case "all": case "any": case "choose": case "list": case "object": return partsOf(doing).every(sound);
      case "construct": case "temporal": case "refuse": return false;
    }
  };
  const later = new Map<number, string>();
  const own = (doing: Doing) => doing.do === "fold" ? [doing.slot, doing.kept] : "slot" in doing ? [doing.slot] : [];
  const taken = (schema: AnySchema | undefined, value: string) => schema === undefined ? value : `H.take(${constant(schema)}, ${value})`;
  const write = (part: Part): string => {
    const { doing } = part;
    if (doing === undefined) return part.held === undefined ? constant(part.value) : `${part.held}`;
    const before = written.get(part.id);
    if (before !== undefined) return before;
    const { statements = "", answer } = writing(part, doing), keep = walks.get(part.id)! && !PASSING.has(doing.do);
    const alone = statements !== "" || reads.get(part.id)! > 1 && answer.length > SHORT || answer.length > LONG;
    const code = alone && WALKS.has(doing.do) ? hoisted(`const ${own(doing).map(one => `p${one} = ${slot(one)}`).join(", ")}; ${statements}`, answer, part.free, keep, own(doing).map(one => `${slot(one)} = p${one};`).join(" ")) : alone ? hoisted(statements, answer, part.free, keep) : answer;
    written.set(part.id, code);
    return code;
  };
  // What a name is bound to. It is kept where it makes a value, so that what reads the name finds the same one where nothing changed.
  const boundTo = (value: Part, schema: AnySchema | undefined, always: boolean): string => {
    const code = taken(schema, write(value)), kind = value.doing?.do;
    return !always && schema === undefined && (kind === undefined || kind === "place" || kind === "linear" || kind === "at" || walks.get(value.id) === true && /^f\d+\(\)$/.test(code)) ? code : hoisted("", code, value.free, true);
  };
  // Choices that stand one in the other and come to one answer wherever one of them fails, as what is read off an early `return` does: the conditions in order.
  const lineOf = (part: Part) => {
    const conditions: { readonly of: Part; readonly held: boolean }[] = [];
    let then = part, otherwise: Part | undefined, cost = 0;
    for (; then.doing?.do === "choose"; ) {
      const { condition, yes, no, yesCost, noCost } = then.doing;
      const held: boolean | undefined = otherwise === undefined ? yes.doing?.do === "choose" || no.doing?.do !== "choose" : no.id === otherwise.id ? true : yes.id === otherwise.id ? false : undefined;
      if (held === undefined) break;
      conditions.push({ of: condition, held });
      otherwise = held ? no : yes;
      cost += held ? yesCost : noCost;
      then = held ? yes : no;
    }
    return conditions.length < 2 ? undefined : { conditions, then, otherwise: otherwise!, cost };
  };
  // Whether the conditions hold, asked once of what their slots hold: another line begins with the same ones, so each is the line before it and one more.
  const lines = new Map<string, { readonly code: string; readonly free: readonly number[] }>();
  const passes = (conditions: readonly { readonly of: Part; readonly held: boolean }[]): string => {
    let key = "", before: { readonly code: string; readonly free: readonly number[] } | undefined;
    for (const { of, held } of conditions) {
      key += `${held ? "" : "!"}${of.id},`;
      let found = lines.get(key);
      if (found === undefined) {
        const free = [...new Set([...before?.free ?? [], ...of.free])], code = `${held ? "" : "!"}${write(of)}`;
        lines.set(key, found = { free, code: before === undefined ? code : hoisted("", `(${before.code} && ${code})`, free, true) });
      }
      before = found;
    }
    return before!.code;
  };
  const writing = (part: Part, doing: Doing): { readonly statements?: string; readonly answer: string } => {
    switch (doing.do) {
      case "refuse": return { answer: "H.refuse()" };
      case "place": {
        const from = later.get(doing.slot) ?? slot(doing.slot);
        const place = doing.keys.reduce((code, key, index) => index < doing.sure ? `${code}[${JSON.stringify(key)}]` : `H.fieldOf(${code}, ${JSON.stringify(key)})`, from);
        return { answer: doing.measure === "value" ? place : doing.measure === "length" && doing.list ? `${place}.length` : `H.size(${place}, ${JSON.stringify(doing.measure)})` };
      }
      case "linear": return { answer: `H.sum${doing.parts.length === 1 || doing.parts.length === 2 ? doing.parts.length : ""}(${[constant(doing.constant), ...doing.parts.flatMap(({ of, coefficient }) => [constant(coefficient), write(of)])].join(", ")})` };
      case "at": return { answer: `H.pick(${write(doing.list)}, ${write(doing.index)}, ${constant(doing.rest)}, ${JSON.stringify(doing.measure)})` };
      case "and": case "or": return { answer: `(${doing.parts.map(write).join(doing.do === "and" ? " && " : " || ")})` };
      case "not": return { answer: `!${write(doing.of)}` };
      case "compare": return { answer: comparison(doing.operator, doing.left, doing.right, write) };
      case "relation":
        if (doing.relation === "hasKey" && holdsObjects(doing.subject.type) && typeof doing.other.value === "string") return { answer: `Object.hasOwn(${write(doing.subject)}, ${JSON.stringify(doing.other.value)})` };
        return { answer: `H.rel(${JSON.stringify(doing.relation)}, ${write(doing.subject)}, ${write(doing.other)})` };
      case "all": case "any": {
        const whole = doing.do === "all", of = write(doing.of), each = write(doing.each);
        return { statements: `const items = ${of}; let held = ${whole};
  ${isList(doing.of) ? "" : "if (Array.isArray(items)) "}for (let index = 0; index < items.length; index++) { ${slot(doing.slot)} = items[index]; if (${whole ? "!" : ""}${each}) { held = ${!whole}; break; } }`, answer: "held" };
      }
      // Worked out where it is first read: most of what a run binds is read in one of the branches below it, if at all.
      case "bind": {
        const always = doing.takes !== undefined || !sound(doing.value), code = boundTo(doing.value, doing.takes, always);
        later.set(doing.slot, code);
        return { answer: always ? `(${code}, ${write(doing.body)})` : write(doing.body) };
      }
      case "choose": {
        const line = lineOf(part);
        if (line !== undefined) return { answer: `(${passes(line.conditions)} ? (spend(${line.cost}), ${write(line.then)}) : (spend(1), ${write(line.otherwise)}))` };
        const side = (of: Part, cost: number) => cost === 0 ? write(of) : `(spend(${cost}), ${write(of)})`;
        return { answer: `(${write(doing.condition)} ? ${side(doing.yes, doing.yesCost)} : ${side(doing.no, doing.noCost)})` };
      }
      case "map": {
        const one = slot(doing.slot), element = doing.element === undefined ? "" : ` ${one} = ${taken(doing.element, one)};`;
        return { statements: `const items = ${listOf(doing.values, write)}, answers = [];
  for (let index = 0; index < items.length; index++) { spend(${doing.cost}); ${one} = items[index];${element} answers.push(${taken(doing.output, write(doing.body))}); }`, answer: "answers" };
      }
      case "fold": {
        const one = slot(doing.slot), kept = slot(doing.kept), element = doing.element === undefined ? "" : ` ${one} = ${taken(doing.element, one)};`;
        return { statements: `const items = ${listOf(doing.values, write)}; ${kept} = ${taken(doing.initial, write(doing.seed))};
  for (let index = 0; index < items.length; index++) { spend(${doing.cost}); ${one} = items[index];${element} ${kept} = ${taken(doing.output, write(doing.body))}; }`, answer: kept };
      }
      case "construct": return { answer: `H.made(${constant(doing.schema)}, ${write(doing.of)})` };
      case "temporal": return { answer: `H.timed(${constant(doing.node)}, ${write(doing.left)}, ${write(doing.right)})` };
      case "operation": {
        const { operator } = doing.node as { readonly operator: string }, left = write(doing.left), right = write(doing.right);
        const sign = ({ add: "+", subtract: "-", multiply: "*" } as Readonly<Record<string, string>>)[operator], method = ({ add: "plus", subtract: "minus", multiply: "times", divide: "dividedBy" } as Readonly<Record<string, string>>)[operator];
        if (sign !== undefined && bothOf("integer", doing.left, doing.right)) return { answer: `H.whole(${left} ${sign} ${right})` };
        if (method !== undefined && bothOf("rational", doing.left, doing.right)) return { answer: `${left}.${method}(${right})` };
        if (operator === "append" && doing.left.type !== undefined && elementType(doing.left.type) !== undefined) return { answer: `[...${left}, ${right}]` };
        return { answer: `H.operate(${constant(doing.node)}, ${left}, ${right})` };
      }
      case "list": return { answer: `[${doing.parts.map(write).join(", ")}]` };
      case "object": return { answer: `({ ${doing.keys.map((key, index) => `${JSON.stringify(key)}: ${write(doing.parts[index]!)}`).join(", ")} })` };
    }
  };
  const answer = write(root);
  const source = `"use strict";
const { ${constants.length === 0 ? "" : constants.map((_, index) => `k${index}`).join(", ")} } = K;
let ${["spent = 0", ...[...slots].map(index => `s${index}`)].join(", ")};
function spend(steps) { if ((spent += steps) > ${limit}) H.refuse(); }
${functions.join("\n")}
return { run(given) { ${Array.from(roots, (_, index) => `s${index} = given[${index}];`).join(" ")} spent = 0; spend(${cost}); return ${answer}; }, spent: () => spent };`;
  let compile;
  try { compile = new Function("H", "K", source); }
  catch { return undefined; }
  return compile(helpers(refuse), Object.fromEntries(constants.map((value, index) => [`k${index}`, value]))) as Written;
}

const bothOf = (kind: Parameters<typeof isOf>[1], left: Part, right: Part) => isPart(kind, left) && isPart(kind, right);
const isPart = (kind: Parameters<typeof isOf>[1], part: Part) => isOf(part.doing === undefined ? { value: part.value } : part.type, kind);
// What holds no Decimal and no temporal value: comparing two values, neither of which is one, never throws.
const ORDERLY = new Set(["boolean", "integer", "number", "rational", "int64", "string", "enum", "literal", "array", "record", "optional", "object", "variants"]);
function orderly(schema: AnySchema): boolean {
  const { kind, element, schema: inner, value, shape, variants } = schema as Partial<Record<"element" | "schema" | "value", AnySchema>> & { readonly kind: string; readonly shape?: Readonly<Record<string, AnySchema>>; readonly variants?: Readonly<Record<string, AnySchema>> };
  if (!ORDERLY.has(kind) || !plainSchema(schema)) return false;
  return kind === "literal" ? orderlyValue(value) : [element, inner, value, ...Object.values(shape ?? {}), ...Object.values(variants ?? {})].every(one => one === undefined || orderly(one));
}
const orderlyValue = (value: unknown): boolean => typeof value !== "object" || value === null || isRational(value)
  || (Array.isArray(value) || Object.getPrototypeOf(value) === Object.prototype) && Object.values(value).every(orderlyValue);
const isList = ({ doing, value, type }: Part) => doing === undefined ? Array.isArray(value) : type !== undefined && elementType(type) !== undefined;
const listOf = (part: Part, write: (part: Part) => string) => isList(part) ? write(part) : `H.list(${write(part)})`;
// Two values of a kind known beforehand are compared as the engine compares them; any others as `compared` does.
function comparison(operator: Extract<Rule, { kind: "compare" }>["operator"], left: Part, right: Part, write: (part: Part) => string): string {
  const a = write(left), b = write(right), equality = operator === "==" || operator === "!=", sign = operator === "==" ? "===" : operator === "!=" ? "!==" : operator;
  if (bothOf("integer", left, right) || equality && (bothOf("text", left, right) || bothOf("boolean", left, right))) return `(${a} ${sign} ${b})`;
  if (bothOf("rational", left, right)) {
    // A rational is kept reduced, the sign on its numerator.
    if (isRational(right.value) && right.value.numerator === 0n) return `(${a}.numerator ${sign} 0n)`;
    return equality ? `${operator === "==" ? "" : "!"}H.alike(${a}, ${b})` : `(${a}.comparedTo(${b}) ${sign} 0)`;
  }
  if (equality && right.doing === undefined && (typeof right.value === "boolean" || Number.isFinite(right.value) || typeof right.value === "string")) return `H.${operator === "==" ? "same" : "unlike"}(${a}, ${b})`;
  return `H.compared(${JSON.stringify(operator)}, ${a}, ${b})`;
}
