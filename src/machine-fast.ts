// What the search of a machine installs to step faster, kept out of the modules a production run bundles (`test/profiles.test.ts`): the transition, the rules
// it holds and the states it compares are compiled or read once and then run millions of times. Each answers as the general path does, and leaves to it
// anything it does not read (a call, a list walked, an observer, a value that is not plain data).
import { EvaluationLimit, isRational, Rational } from "./exact.js";
import { snapshotValue } from "./data.js";
import { deepEqual } from "./equal.js";
import { fast } from "./fast.js";
import { atom, evaluate, nodeOf, operate, stopping } from "./model.js";
import { compareText } from "./text.js";
import { INPUT, atHooks, fieldOf, holds, isTerm, measured, ordering, readLinear, termData, withLocal } from "./rule.js";
import type { Term } from "./rule.js";
import type { Rule } from "./rule.js";

// Plain data (objects of `Object.prototype` and arrays of `Array.prototype` with no symbol key, no hole and no key but their indexes, holding primitives and
// more of the same) is compared without the bookkeeping the general path keeps for cycles, maps and sets: a machine compares the states it has seen
// millions of times. Undefined where either side holds anything else, or is nested past `PLAIN_DEPTH` (a cycle is), which the general path then decides.
const PLAIN_DEPTH = 64;
// `strict` takes two values as one only where they hold the same plain data, not where one object (a Date, say) is on both sides: the answer is then a copy, not an alias.
function plainEqual(left: unknown, right: unknown, depth: number, strict = false): boolean | undefined {
  if (Object.is(left, right) && (!strict || typeof left !== "object" || left === null)) return true;
  if (typeof left !== "object" || typeof right !== "object" || left === null || right === null) return false;
  if (depth === PLAIN_DEPTH) return undefined;
  const prototype = Object.getPrototypeOf(left);
  if (prototype !== Object.getPrototypeOf(right)) return false;
  if (prototype === Array.prototype) {
    const a = left as unknown[], b = right as unknown[];
    if (a.length !== b.length) return false;
    // Its indexes and `length` and nothing else: no symbol, no extra key, no hole (a hole and an extra key would count alike).
    if (Reflect.ownKeys(a).length !== a.length + 1 || Reflect.ownKeys(b).length !== a.length + 1) return undefined;
    for (let index = 0; index < a.length; index++) {
      if (!Object.hasOwn(a, index) || !Object.hasOwn(b, index)) return undefined;
      const same = plainEqual(a[index], b[index], depth + 1, strict);
      if (same !== true) return same;
    }
    return true;
  }
  if (prototype !== Object.prototype) {
    // A Rational is reduced and frozen where it is made, and holds its two parts and nothing else. One of another copy of the library, as the CLI loads, is asked whether it does.
    const parts = (value: object): value is Rational => Object.isFrozen(value) && isRational(value) && (prototype === Rational.prototype || (Object.hasOwn(value, "numerator") && Object.hasOwn(value, "denominator") && Reflect.ownKeys(value).length === 2));
    return parts(left) && parts(right) ? left.numerator === right.numerator && left.denominator === right.denominator : undefined;
  }
  if (Object.getOwnPropertySymbols(left).length > 0 || Object.getOwnPropertySymbols(right).length > 0) return undefined;
  const keys = Object.keys(left);
  if (keys.length !== Object.keys(right).length) return false;
  for (const key of keys) {
    if (!Object.prototype.propertyIsEnumerable.call(right, key)) return false;
    const same = plainEqual((left as Record<string, unknown>)[key], (right as Record<string, unknown>)[key], depth + 1, strict);
    if (same !== true) return same;
  }
  return true;
}

// A rule read with no observer is compiled once into closures: a machine holds the same few rules millions of times.
// A term's path and measure are taken apart once: a machine reads the same few terms millions of times.
const READERS = new WeakMap<object, (value: unknown) => unknown>();
function readerOf(term: Term<unknown>): (value: unknown) => unknown {
  const data = termData(term);
  if (data.kind === "linear") return value => readLinear(data, value);
  if (data.kind === "at") return value => atHooks.read!(data, value);
  const { path, measure } = data;
  const plain = measure === "value";
  const empty = path.length === 0;
  return value => {
    if (empty && typeof value === "object" && value !== null && INPUT in value) value = (value as { [INPUT]: unknown })[INPUT];
    let found = value;
    for (const key of path) found = fieldOf(found, key);
    return found === undefined || plain ? found : measured(found, measure);
  };
}

// What an `and`/`or` node answered of one scope: a model that chooses among many leaves writes the same guard objects into every leaf, so one run asks
// each of them once per leaf. A rule reads nothing but its scope and the scope is not changed during a run, so the answer is the same each time. `Epoch`
// stands for one scope in one run (`Budget.epoch`): a node keeps its last answer with the epoch it was given for, so nothing outlives the run it was asked in.
type Epoch = object;
type Held = (value: unknown, epoch?: Epoch) => boolean;
const HELD = new WeakMap<object, Held>();
function remembering(run: Held): Held {
  let seen: Epoch | undefined, answer = false;
  return (value, epoch) => {
    if (epoch === undefined) return run(value);
    if (seen === epoch) return answer;
    const result = run(value, epoch);
    seen = epoch;
    return answer = result;
  };
}
// A comparison of two values as `compares` answers it: it holds where either side is absent.
export function compared(operator: Extract<Rule, { kind: "compare" }>["operator"], a: unknown, b: unknown): boolean {
  if (a === undefined || b === undefined) return true;
  const order = typeof a === "number" && typeof b === "number" ? a - b : typeof a === "string" && typeof b === "string" ? orderOf(a, b) : ordering(a, b);
  const alike = order === 0 || (Number.isNaN(order) && typeof a === "object" && typeof b === "object" && deepEqual(a, b));
  switch (operator) {
    case "<": return order < 0;
    case "<=": return order <= 0;
    case ">": return order > 0;
    case ">=": return order >= 0;
    case "==": return alike;
    case "!=": return !alike;
  }
}
function heldBy(rule: Rule): Held {
  switch (rule.kind) {
    case "and": {
      const parts = rule.rules.map(held);
      return remembering((value, epoch) => { for (const part of parts) if (!part(value, epoch)) return false; return true; });
    }
    case "or": {
      const parts = rule.rules.map(held);
      return remembering((value, epoch) => { for (const part of parts) if (part(value, epoch)) return true; return false; });
    }
    case "not": {
      const inner = held(rule.rule);
      return (value, epoch) => !inner(value, epoch);
    }
    case "compare": {
      const left = operandReader(rule.left), right = operandReader(rule.right);
      const operator = rule.operator;
      return value => compared(operator, left(value), right(value));
    }
    default:
      return value => holds(rule, value, () => undefined);
  }
}
function operandReader(operand: unknown): (value: unknown) => unknown {
  return isTerm(operand) ? readerOf(operand) : () => operand;
}

// A template that calls no dependency and walks no list, compiled once into closures that read it the way `interpret` does, one step of the budget
// per expression read, without the generator that reads a call's pending answer. Undefined where the template holds anything else.
type Budget = { remaining: number; scope?: unknown; epoch?: Epoch };
type Compiled = (current: unknown, budget: Budget) => unknown;
const COMPILED = new WeakMap<object, Compiled | null>();
function compiledOf(template: unknown, options: object): Compiled | undefined {
  // Anything an option asks the run to report or call is the general path's.
  if (typeof template !== "object" || template === null || Object.keys(options).some(key => key !== "steps")) return undefined;
  let found = COMPILED.get(template);
  if (found === undefined) {
    try { found = compile(template) ?? null; } catch { found = null; }
    COMPILED.set(template, found);
  }
  return found ?? undefined;
}
function tick(budget: Budget, count = 1): void {
  if ((budget.remaining -= count) < 0) throw new EvaluationLimit("Model evaluation step budget exceeded");
}
// A model that writes one value per leaf chooses among the same guards, in the same order, once for each leaf, so such a chain of `choose` nodes is
// read as one list of guards and the first that holds is found once per scope of a run, by the slot every chain with those guards shares.
// A chain with the same guards but another tail still shares it: the tail is read only where no guard holds.
type Slot = { epoch?: Epoch; index: number };
type Trie = { slot?: Slot; readonly next: WeakMap<Rule, Trie> };
const CHAINS = new WeakMap<Rule, Trie>();
function slotOf(conditions: readonly Rule[]): Slot {
  let at: Trie | undefined = CHAINS.get(conditions[0]!);
  if (at === undefined) CHAINS.set(conditions[0]!, at = { next: new WeakMap() });
  for (const condition of conditions.slice(1)) {
    let next: Trie | undefined = at.next.get(condition);
    if (next === undefined) at.next.set(condition, next = { next: new WeakMap() });
    at = next;
  }
  return at.slot ??= { index: -1 };
}
function compile(value: unknown): Compiled | undefined {
  if (isTerm(value)) { const reader = readerOf(value); return (current, budget) => { tick(budget); return reader(current); }; }
  const node = nodeOf(value);
  if (node?.kind === "bind") {
    const bound = compile(node.value), body = compile(node.body);
    if (bound === undefined || body === undefined) return undefined;
    const { schema, name } = node;
    return (current, budget) => {
      tick(budget);
      const result = schema.parse(bound(current, budget));
      if (!result.success) throw new Error(`Invalid local construction: ${result.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
      return body(withLocal(current, name, snapshotValue(result.value)), budget);
    };
  }
  if (node?.kind === "map" || node?.kind === "fold" || node?.kind === "call") return undefined;
  if (node?.kind === "choose") {
    const conditions: Rule[] = [], yeses: Compiled[] = [];
    let tail: unknown = value;
    for (let link = nodeOf(tail); link?.kind === "choose"; link = nodeOf(tail)) {
      const yes = compile(link.yes);
      if (yes === undefined) return undefined;
      conditions.push(link.condition);
      yeses.push(yes);
      tail = link.no;
    }
    const no = compile(tail);
    if (no === undefined) return undefined;
    const tests = conditions.map(held), slot = slotOf(conditions), count = tests.length;
    return (current, budget) => {
      if (budget.epoch === undefined || budget.scope !== current) { budget.scope = current; budget.epoch = {}; }
      const epoch = budget.epoch;
      let index: number;
      if (slot.epoch !== epoch) {
        // Each guard is charged before it is read, as one `choose` at a time would charge it, so a budget that runs out stops the scan there.
        for (index = 0; index < count; index++) {
          tick(budget);
          if (tests[index]!(current, epoch)) break;
        }
        slot.epoch = epoch;
        slot.index = index;
      } else {
        index = slot.index;
        tick(budget, Math.min(index + 1, count));
      }
      return index < count ? yeses[index]!(current, budget) : no(current, budget);
    };
  }
  if (node?.kind === "construct") {
    const inner = compile(node.value);
    if (inner === undefined) return undefined;
    return (current, budget) => {
      tick(budget);
      const written = inner(current, budget);
      return stopping(node, () => {
        const parsed = node.schema.parse(written);
        if (!parsed.success) throw new Error(`Invalid construction: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
        return parsed.value;
      });
    };
  }
  if (node?.kind === "temporal" || node?.kind === "operation") {
    const left = compile(node.left), right = compile(node.right);
    if (left === undefined || right === undefined) return undefined;
    return (current, budget) => {
      tick(budget);
      const a = left(current, budget), b = right(current, budget);
      return stopping(node, () => node.kind === "temporal" ? evaluate("temporal", node, a, b) : operate(node, a, b));
    };
  }
  if (node !== undefined) return undefined;
  if (atom(value)) return (_current, budget) => { tick(budget); return value; };
  if (Array.isArray(value)) {
    // A hole is read as `undefined`, as the general interpreter iterates it.
    const parts = Array.from(value, element => compile(element));
    if (parts.some(part => part === undefined)) return undefined;
    return (current, budget) => {
      tick(budget);
      const elements: unknown[] = [];
      for (const part of parts) elements.push(part!(current, budget));
      return elements;
    };
  }
  const keys = Object.keys(value as object);
  const children = keys.map(key => compile((value as Record<string, unknown>)[key]));
  if (children.some(child => child === undefined)) return undefined;
  return (current, budget) => {
    tick(budget);
    const entries: [string, unknown][] = [];
    for (const [index, key] of keys.entries()) entries.push([key, children[index]!(current, budget)]);
    return Object.fromEntries(entries);
  };
}


function held(rule: Rule): Held {
  let found = HELD.get(rule);
  if (found === undefined) HELD.set(rule, found = heldBy(rule));
  return found;
}

// ASCII text is its own NFC form and one UTF-16 unit per scalar, so it is ordered unit by unit, without the copies `compareText` makes. Any other text,
// even past the point two texts differ at (a combining mark joins the character before it in NFC), is `compareText`'s.
function asciiOnly(text: string): boolean {
  for (let index = 0; index < text.length; index++) if (text.charCodeAt(index) > 127) return false;
  return true;
}
export function orderOf(left: string, right: string): number {
  if (left === right) return 0;
  if (!asciiOnly(left) || !asciiOnly(right)) return compareText(left, right);
  const length = Math.min(left.length, right.length);
  for (let index = 0; index < length; index++) {
    const difference = left.charCodeAt(index) - right.charCodeAt(index);
    if (difference !== 0) return Math.sign(difference);
  }
  return Math.sign(left.length - right.length);
}

export function installFastPaths(): void {
  fast.equal = (left, right) => plainEqual(left, right, 0);
  fast.same = (left, right) => plainEqual(left, right, 0, true) === true;
  fast.held = rule => { const test = held(rule); return value => test(value, {}); };
  fast.compiled = compiledOf;
}
