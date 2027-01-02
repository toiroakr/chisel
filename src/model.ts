import { isPromiseLike, snapshotValue } from "./data.js";
import { spreading } from "./spread.js";
import { fast } from "./fast.js";
import type { Decimal } from "decimal.js";
import { Rational, isRational, fractionOf, decimalOf, EvaluationLimit, OutOfRoom, roundedAt } from "./exact.js";
import type { Rounding } from "./exact.js";
import type { AnyBehavior, ModelAnswer, ModelBody, Branch } from "./behavior.js";
import type { Comparable, Condition, Operator, Replacement, Rule, Term, TermOf, ComparisonObserver } from "./rule.js";
import { DEPS, OPERATORS, compare, conditionGiven, expressionHooks, pathsOf, depsTerm, describeTerm, holds, rebaseRule, rebaseTerm, pathsRead as pathsReadOfRule, isDecimal, isTerm, linearCombination, positionData, readOperand, selfTerm, substitutedOperand, substitutedRule, termData, rootTerm, positionTerm, withLocal } from "./rule.js";
import { array, isVariantsSchema } from "./schema.js";
import { IS } from "./is-key.js";
import type { Is } from "./is.js";
import type { Schema, AnyVariantsSchema, Infer, Tags, VariantOf } from "./schema.js";
import type { Step } from "./ways.js";
import { NO_FACTS, outcomesOf } from "./outcomes.js";
import { join, negate } from "./truth.js";
import { conditionOf } from "./rule.js";
import type { Facts } from "./outcomes.js";
import type { Temporal as TemporalTypes } from "temporal-spec";
import type { CalendarUnit, ClockUnit, Overflow } from "./temporal.js";
import { countBetween, moveTemporal } from "./temporal.js";

const EXPRESSION = Symbol.for("chisel.expression");
// What a builder of a model answers. The package root's builders answer this and no more: its expressions carry no operator.
export interface Built<T> {
  readonly [EXPRESSION]: Node;
  readonly output?: T;
}
interface Equalities<Other> {
  $eq(other: Other): Rule & Condition;
  $ne(other: Other): Rule & Condition;
}
interface Orderings<Other> {
  $lt(other: Other): Rule & Condition;
  $lte(other: Other): Rule & Condition;
  $gt(other: Other): Rule & Condition;
  $gte(other: Other): Rule & Condition;
}
// A value the model computes is bound (`bind`) before it is compared, so its operators take nothing. They are declared all the same, as methods, whose
// parameters are compared both ways: an expression and a chosen value are then assignable to each other, and a variable, a list or an accumulator whose
// type was inferred from a choice still takes a computed value. One compared through such a variable is refused when the model is built.
export interface Expression<T> extends Built<T>, Equalities<never>, Orderings<never> {}
// What `choose` and `cond` answer where they choose on a condition: it is compared as a place is, since the comparison of a chosen value is the choice
// between the comparisons of its branches.
// As an operand a chosen value is told from a computed one by `$eq` read as a property, whose parameter is compared one way only: an operator that
// takes nothing does not take a place.
export interface ChosenOperand<T> extends Built<T> {
  readonly $eq: (other: Term<never>) => unknown;
}
type Comparand<T> = Term<T> | ChosenOperand<T> | T;
type Equated<T> = 0 extends 1 & T ? any : [Extract<T, Rule>] extends [never] ? Comparand<T> : never;
type Ordered<T> = [T] extends [Comparable] ? Equated<T> : never;
export interface Chosen<T> extends Built<T>, Equalities<Equated<T>>, Orderings<Ordered<T>> {}
export type Template<T> = Term<T> | Built<T> | (T extends readonly (infer E)[]
  ? readonly Template<E>[]
  : T extends object ? { readonly [K in keyof T]: Template<T[K]> } : T extends boolean ? T | Rule : T);
// `choose`, `cond` and `bind` are typed by what they are written for where that is known, so a branch holding a place of the input is read as a template of that type.
// It is not known where nothing expects a type, nor where the caller's own types are still being inferred, which asks for a type no value has (a field of `never`):
// the overload then takes one argument more than a call can give, so the call is read by the next one, whatever the types of its arguments, `any` included.
type FieldsOfNever<T> = T extends readonly unknown[] ? never : T extends object ? { [K in keyof T]-?: [T[K]] extends [never] ? K : never }[keyof T] : never;
export type WrittenFor<T> = unknown extends T ? [nothingExpectsAType: never] : [T] extends [never] ? [nothingExpectsAType: never] : [FieldsOfNever<T>] extends [never] ? [] : [nothingExpectsAType: never];
// Marks the overload read when the one typed by what is written for does not fit. TypeScript first tries every overload with a relation under which an object that leaves out
// an optional field is no value of the type, so an answer leaving one out (`{ state }` for `{ state, commands? }`) passed over the first overload and was read by this one, typed
// by the places it holds. An argument never has this optional field, so this overload too waits for the second round, in which the first is asked again before it.
declare const AFTERWARDS: unique symbol;
export interface Afterwards { readonly [AFTERWARDS]?: never }
export type Node =
  | { readonly kind: "bind"; readonly name: string; readonly schema: Schema<unknown>; readonly value: unknown; readonly body: unknown }
  | { readonly kind: "map"; readonly name: string; readonly element: Schema<unknown>; readonly output: Schema<unknown>; readonly values: unknown; readonly body: unknown }
  | { readonly kind: "fold"; readonly name: string; readonly accumulator: string; readonly element: Schema<unknown>; readonly output: Schema<unknown>; readonly values: unknown; readonly initial: unknown; readonly body: unknown }
  | { readonly kind: "call"; readonly dependency: Term<unknown>; readonly input: unknown }
  | { readonly kind: "choose"; readonly tableRows?: number; readonly condition: Rule; readonly yes: unknown; readonly no: unknown }
  | { readonly kind: "construct"; readonly schema: Schema<unknown>; readonly value: unknown }
  // A function of the values themselves (`plain.ts`): it is run, never read, so every analysis that reads a model meets the function and says so.
  | { readonly kind: "native"; readonly run: (scope: never) => unknown }
  | { readonly kind: "operation"; readonly operator: "add" | "subtract" | "multiply" | "divide" | "quotient" | "concat" | "append" | "round" | "builtin"; readonly left: unknown; readonly right: unknown; readonly mode?: Rounding; readonly other?: string | number | boolean }
  | { readonly kind: "temporal"; readonly operator: "plus" | "minus" | "between"; readonly left: unknown; readonly right: unknown; readonly unit: string; readonly overflow: Overflow };

// Not enumerable, as a rule's `$and` is not, so an expression is still read, copied and compared as the node it holds.
const COMPARING: PropertyDescriptorMap = Object.fromEntries(Object.entries(OPERATORS).map(([name, operator]) =>
  [`$${name}`, { value(this: unknown, other: unknown) {
    if (nodeOf(this) === undefined) throw new Error(`Call $${name} on the expression it compares`);
    return compared(operator, this, other);
  } }]));
function expression<T>(node: Node): Expression<T> {
  return Object.freeze(Object.defineProperties({ [EXPRESSION]: Object.freeze(node) }, COMPARING)) as Expression<T>;
}
export const expressionOf = expression;
const LOCAL = "#local:";
let nextLocal = 0;
// A local's name says what it holds, for reports (localLabel): a dependency's
// answer `#local:call:<dependency>:<n>`, an element `#local:<n>@<collection>[]`,
// an accumulator `#local:<n>@accumulator`, any other `#local:<n>`.
function localName(value?: unknown, role?: "element" | "accumulator"): string {
  const node = nodeOf(value);
  if (node?.kind === "call") return `${LOCAL}call:${dependencyName(node.dependency)}:${nextLocal++}`;
  if (role === "accumulator") return `${LOCAL}${nextLocal++}@accumulator`;
  if (role === "element") {
    const position = isTerm(value) ? positionData(value) : undefined;
    const over = position?.measure === "value" && position.path.length > 0 && !position.path[0]!.startsWith("#") ? `$.${position.path.join(".")}[]` : "element";
    return `${LOCAL}${nextLocal++}@${over}`;
  }
  const described = node?.kind === "choose" ? "choose" : node === undefined ? undefined : describeOperand(value);
  return described === undefined || described === "…" ? `${LOCAL}${nextLocal++}` : `${LOCAL}${nextLocal++}@${described}`;
}

export function describeOperand(value: unknown): string {
  if (isTerm(value)) {
    const position = positionData(value);
    if (position === undefined) return "…";
    if (position.path[0] === DEPS) return ["deps", ...position.path.slice(1)].join(".");
    return position.path.some(key => key.startsWith("#")) ? "…" : describeTerm(value);
  }
  const node = nodeOf(value);
  if (node?.kind === "call") return `${dependencyName(node.dependency)}()`;
  if (node?.kind === "operation" || node?.kind === "temporal") return `${node.operator}(${describeOperand(node.left)}, ${describeOperand(node.right)})`;
  if (node !== undefined) return "…";
  return typeof value === "string" ? JSON.stringify(value) : atom(value) ? String(value) : "…";
}
// Runs a builder whose arguments spread as the objects their schemas declare, and refuses a spread of anything else until it has answered.
function building<Result>(who: string, build: (fields: ReturnType<typeof spreading>["of"]) => Result): Result {
  const spreads = spreading(who);
  try { return build(spreads.of); }
  finally { spreads.written(); }
}
export function bind<Value, Result>(schema: Schema<Value>, value: NoInfer<Template<Value>>, build: (value: TermOf<Value>) => NoInfer<Template<Result>>, ...written: WrittenFor<Result>): Expression<Result>;
export function bind<Value, Result>(schema: Schema<Value> & Afterwards, value: NoInfer<Template<Value>>, build: (value: TermOf<Value>) => Template<Result>): Expression<Result>;
export function bind<Value, Result>(schema: Schema<Value>, value: Template<Value>, build: (value: TermOf<Value>) => Template<Result>): Expression<Result> {
  const name = localName(value);
  return expression({ kind: "bind", name, schema: schema as Schema<unknown>, value, body: building("bind", fields => build(rootTerm<Value>(name, fields("value", "the value it binds", schema)))) });
}
export function matchValue<S extends AnyVariantsSchema, Result>(schema: S, value: NoInfer<Template<Infer<S>>>, cases: { readonly [Tag in Tags<S>]: (value: TermOf<VariantOf<S, Tag>>) => Template<Result> }): Expression<Result> {
  const tags = schema.variantTags as readonly Tags<S>[];
  if (tags.length === 0 || Object.keys(cases).length !== tags.length || tags.some(tag => !Object.hasOwn(cases, tag) || typeof cases[tag] !== "function")) throw new Error("matchValue requires exactly one body for every variant");
  const name = localName(value);
  const handlers = cases as unknown as Readonly<Record<string, (value: TermOf<unknown>) => unknown>>;
  const bodies = tags.map(tag => building("matchValue", fields => handlers[tag]!(rootTerm(name, fields(tag, `the case ${tag}`, schema, tag)))));
  let body: unknown = bodies.at(-1);
  for (let index = tags.length - 2; index >= 0; index--) body = expression({ kind: "choose", condition: { kind: "compare", left: positionTerm([name, schema.discriminant], "value"), operator: "==", right: tags[index] }, yes: bodies[index], no: body });
  return expression({ kind: "bind", name, schema, value, body });
}
// A step handed over as a value (ADR-0127): made with `step`, chosen among
// with `choose`, and handed to `map` or `fold` in place of a step written
// there. It is worked out once, before the walk and after the list and the
// seed, in the order the call writes them, and applied at each element: a
// fold handed one is read as binding the list and the seed, then choosing
// among folds each of whose step is written in place, so the choice is one
// outside the walk, as the step is chosen once, and each fold is a walk of its
// own to the measures, the proofs and the rewrites.
declare const STEP: unique symbol;
export interface StepValue<Args extends readonly unknown[], Result> {
  readonly [STEP]?: (...args: Args) => Result;
}
const STEPS = new WeakMap<object, (...args: never[]) => unknown>();
// A step's arguments are named by a tuple: `[Element]` for a map's, and
// `[Accumulator, Element]` for a fold's, the accumulator first.
export function step<Args extends readonly unknown[], Result>(build: (...args: { readonly [K in keyof Args]: TermOf<Args[K]> }) => Template<Result>): StepValue<Args, Result> {
  if (typeof build !== "function") throw new Error("step takes the step's body as a function of its arguments");
  const value = Object.freeze({ description: "a step handed over as a value" });
  STEPS.set(value, build as unknown as (...args: never[]) => unknown);
  return value as StepValue<Args, Result>;
}
// The step values a choose tree holds, with each leaf made into what `leaf`
// builds of its body.
function steppedBy(tree: unknown, leaf: (build: (...args: never[]) => unknown) => unknown): unknown {
  const build = typeof tree === "object" && tree !== null ? STEPS.get(tree) : undefined;
  if (build !== undefined) return leaf(build);
  const node = nodeOf(tree);
  if (node?.kind === "choose") return expression({ kind: "choose", condition: node.condition, yes: steppedBy(node.yes, leaf), no: steppedBy(node.no, leaf) });
  throw new Error("A walk takes a step written in place, one made with step(), or a choice among such steps");
}
export function map<Element, Result>(element: Schema<Element>, output: Schema<Result>, values: Template<readonly NoInfer<Element>[]>, build: ((value: TermOf<Element>) => NoInfer<Template<Result>>) | Template<StepValue<[NoInfer<Element>], NoInfer<Result>>>): Expression<readonly Result[]> {
  if (typeof build !== "function") {
    return bind(array(element), values as never, list => steppedBy(build, body => map(element, output, list as never, body as never)) as Template<readonly Result[]>);
  }
  const name = localName(values, "element");
  return expression({ kind: "map", name, element: element as Schema<unknown>, output: output as Schema<unknown>, values, body: building("map", fields => build(rootTerm<Element>(name, fields("element", "the element", element)))) });
}
export function fold<Element, Accumulator>(element: Schema<Element>, output: Schema<Accumulator>, values: Template<readonly NoInfer<Element>[]>, initial: NoInfer<Template<Accumulator>>, build: ((accumulator: TermOf<Accumulator>, value: TermOf<Element>) => NoInfer<Template<Accumulator>>) | Template<StepValue<[NoInfer<Accumulator>, NoInfer<Element>], NoInfer<Accumulator>>>): Expression<Accumulator> {
  if (typeof build !== "function") {
    return bind(array(element), values as never, list =>
      bind(output, initial as never, seed => steppedBy(build, body => fold(element, output, list as never, seed as never, body as never)) as Template<Accumulator>));
  }
  const name = localName(values, "element"), accumulator = localName(undefined, "accumulator");
  return expression({ kind: "fold", name, accumulator, element: element as Schema<unknown>, output: output as Schema<unknown>, values, initial, body: building("fold", fields => build(rootTerm<Accumulator>(accumulator, fields("accumulator", "the accumulator", output)), rootTerm<Element>(name, fields("element", "the element", element)))) });
}
export function isAnswer(local: string): boolean {
  return local.startsWith(`${LOCAL}call:`);
}

// Each dependency's answer a bind holds outside a map or a fold, by its local's
// name, with the schema it is bound under and the call it holds the answer of.
export function bindingsOf(template: unknown): readonly (readonly [string, Schema<unknown>])[] {
  return answersOf(template).map(({ name, schema }) => [name, schema] as const);
}

export function answersOf(template: unknown): readonly { readonly name: string; readonly schema: Schema<unknown>; readonly dependency: string; readonly input: unknown }[] {
  const node = nodeOf(template);
  const call = node?.kind === "bind" ? nodeOf(node.value) : undefined;
  const own = node?.kind === "bind" && call?.kind === "call" && isAnswer(node.name)
    ? [{ name: node.name, schema: node.schema, dependency: dependencyName(call.dependency), input: call.input }]
    : [];
  return [...own, ...childrenOf(template).flatMap(answersOf)];
}
export function localRoots(value: unknown): readonly string[] {
  if (isTerm(value)) {
    const data = termData(value);
    return pathsOf(data).flatMap(path => path[0]?.startsWith(LOCAL) ? [path[0]] : []);
  }
  return childrenOf(value).flatMap(localRoots);
}
export function choose<Yes, No = Yes>(condition: Rule | Term<boolean> | Expression<Rule | boolean>, yes: NoInfer<Template<Yes>>, no: NoInfer<Template<No>>, ...written: WrittenFor<Yes | No>): Chosen<Yes | No>;
export function choose<Yes, No = Yes>(condition: Rule | Term<boolean> | Expression<Rule | boolean>, yes: Template<Yes>, no: Template<No>): Chosen<Yes | No>;
export function choose<Yes, No = Yes>(condition: boolean | Rule | Is | Term<boolean> | Expression<Rule | boolean>, yes: NoInfer<Template<Yes>>, no: NoInfer<Template<No>>, ...written: WrittenFor<Yes | No>): Template<Yes | No>;
export function choose<Yes, No = Yes>(condition: boolean | Rule | Is | Term<boolean> | Expression<Rule | boolean>, yes: Template<Yes>, no: Template<No>): Template<Yes | No>;
export function choose<Yes extends boolean | Rule, No extends boolean | Rule = Yes>(condition: Rule | Term<boolean> | Expression<Rule | boolean>, yes: Yes, no: No): Chosen<Yes | No>;
export function choose(given: boolean | Rule | Is | Term<boolean> | Expression<Rule | boolean>, yes: unknown, no: unknown): unknown {
  const condition = typeof given === "object" && given !== null && IS in given ? (given as Is)[IS](selfTerm()) : given;
  const wasChoice = nodeOf(condition) !== undefined;
  const settled = isTerm(condition) ? compare("==", condition, true) : wasChoice ? choiceAsCondition(condition) : condition as boolean | Rule;
  // A choice is typed as comparison-capable even where its two condition branches settle alike. Keep that interface instead of returning a primitive branch.
  return typeof settled === "boolean"
    ? wasChoice ? expression({ kind: "choose", condition: settled ? { kind: "and", rules: [] } : { kind: "or", rules: [] }, yes, no }) : settled ? yes : no
    : expression({ kind: "choose", condition: conditionGiven("choose", settled), yes, no });
}
// A choose that chooses between conditions is itself a condition, `(c and p) or (not c and q)`, so one written where a condition is expected is read as that:
// left as the node it is, no rule would hold of it and every run would take the `no` branch without a word. Anything else a condition cannot be refuses here,
// a place of the input too (`x.$eq(true)` says what is meant, where a place left out would hold as `true` does). The premise stands in both halves, so a chain
// of n of them holds 2^n comparisons; `CHOICE_LIMIT` refuses one that grows past what a model written by hand reaches, rather than let a run take for ever.
const CHOICE_LIMIT = 256;
// The size is counted from the shape of the rule or the choose, never carried along with it: a rule made by not, and or or, or one written by hand,
// holds as many comparisons as its parts do. Each node is counted once (by identity), so a chain whose branches are one node is told apart from a deep one
// before anything is expanded.
const sizes = new WeakMap<object, number>();
function sizeOf(value: unknown): number {
  if (typeof value === "boolean") return 0;
  if (typeof value !== "object" || value === null || isTerm(value)) return 1;
  const known = sizes.get(value);
  if (known !== undefined) return known;
  const node = nodeOf(value);
  const kind = (value as { kind?: unknown }).kind;
  const size = node?.kind === "choose" ? 2 * Math.max(1, sizeOf(node.condition)) + sizeOf(node.yes) + sizeOf(node.no)
    : node !== undefined ? 1
    : kind === "and" || kind === "or" ? (value as { rules: readonly unknown[] }).rules.reduce<number>((sum, part) => sum + sizeOf(part), 0)
    : kind === "not" ? sizeOf((value as { rule: unknown }).rule)
    : 1;
  sizes.set(value, size);
  return size;
}
const allOf = (...values: readonly (boolean | Rule)[]) => join<Rule>(false, values, rules => conditionOf({ kind: "and", rules }));
const anyOf = (...values: readonly (boolean | Rule)[]) => join<Rule>(true, values, rules => conditionOf({ kind: "or", rules }));
export function choiceAsCondition(value: unknown): boolean | Rule {
  if (typeof value === "boolean") return value;
  const node = nodeOf(value);
  if (node?.kind === "choose") {
    const size = sizeOf(value);
    if (size > CHOICE_LIMIT) throw new Error(`A choose used as a condition is nested so deep that it holds ${size} comparisons (at most ${CHOICE_LIMIT}): its premise stands in both of its branches. Write the condition out with c.and and c.or`);
    const [premise, yes, no] = [node.condition as Rule, choiceAsCondition(node.yes), choiceAsCondition(node.no)];
    return anyOf(allOf(premise, yes), allOf(negate(premise, rule => conditionOf({ kind: "not", rule })), no));
  }
  if (node === undefined && !isTerm(value) && typeof (value as { kind?: unknown } | null)?.kind === "string") return value as Rule;
  throw new Error(`A choose used as a condition must choose between conditions or booleans, but one of its branches is ${node !== undefined ? `a ${node.kind} expression` : isTerm(value) ? "a place of the input (write `.$eq(true)`)" : "neither"}`);
}
// A chosen value compared is the choice between the comparisons of its branches, read as the condition that choice is (`choiceAsCondition`). A branch
// is a place or a value written there, which settles its comparison with a written value at once; a value the model computes has no place to compare,
// so it is refused where the comparison is written rather than held as a rule that reads the node itself and never holds.
const FLIPPED: Readonly<Record<string, Operator>> = { "<": ">", "<=": ">=", ">": "<", ">=": "<=" };
const bound = "bind it and compare what is bound, c.bind(schema, value, bound => … bound.$eq(…) …)";
const holdsPlaces = (value: unknown): boolean => isTerm(value) || (!atom(value) && (nodeOf(value) !== undefined || Object.values(value as object).some(holdsPlaces)));
function comparison(operator: Operator, left: unknown, right: unknown): unknown {
  for (const [side, against] of [[left, (branch: unknown) => comparison(operator, branch, right)], [right, (branch: unknown) => comparison(operator, left, branch)]] as const) {
    const node = nodeOf(side);
    if (node?.kind === "choose") return expression({ ...node, yes: against(node.yes), no: against(node.no) });
    if (node) throw new Error(`What ${"operator" in node ? node.operator : node.kind} answers is a value the model computes, not a place, so it is not compared as it stands: ${bound}`);
  }
  if (!isTerm(left) && holdsPlaces(left) || !isTerm(right) && holdsPlaces(right)) throw new Error("A chosen value is compared where each of its branches is a place or a value written there, not a condition, an object or a list holding places");
  if (isTerm(left)) return compare(operator, left, right);
  if (isTerm(right)) return compare(FLIPPED[operator] ?? operator, right, left);
  return holds(compare(operator, left, right), undefined);
}
function compared(operator: Operator, left: unknown, right: unknown): Rule & Condition {
  const size = Math.max(1, sizeOf(left)) * Math.max(1, sizeOf(right));
  if (size > CHOICE_LIMIT) throw new Error(`A chosen value is compared branch by branch, which here would hold ${size} comparisons (at most ${CHOICE_LIMIT}): ${bound}`);
  const settled = choiceAsCondition(comparison(operator, left, right));
  if (typeof settled === "boolean") return compare("==", settled, true);
  return typeof (settled as Partial<Condition>).$and === "function" ? settled as Rule & Condition : conditionOf({ ...settled });
}
expressionHooks.compared = compared;
export function construct<T>(schema: Schema<T>, value: NoInfer<Template<T extends object ? Pick<T, Extract<keyof T, string | number>> : T>>): Expression<T> {
  return expression({ kind: "construct", schema: schema as Schema<unknown>, value });
}
export function call<Input, Output>(dependency: Term<(input: Input) => Output>, input: NoInfer<Template<Input>>): Expression<Output> {
  dependencyName(dependency);
  return expression({ kind: "call", dependency, input });
}
export function dependencyName(dependency: Term<unknown>): string {
  const position = positionData(dependency);
  if (!position || position.measure !== "value" || position.path.length !== 2 || position.path[0] !== DEPS) throw new Error("call expects a declared function dependency");
  return position.path[1]!;
}
export function concat(left: Template<string>, right: Template<string>): Expression<string> {
  evaluators.concat = concatOf as Evaluate;
  return expression({ kind: "operation", operator: "concat", left, right });
}
export function append<T>(list: Template<readonly T[]>, item: NoInfer<Template<T>>): Expression<T[]> {
  evaluators.append = appendOf as Evaluate;
  return expression({ kind: "operation", operator: "append", left: list, right: item });
}
export function arithmetic<T extends number | bigint | Rational | Decimal>(operator: "add" | "subtract" | "multiply" | "divide", left: Template<T>, right: NoInfer<Template<T>>): Expression<T> {
  for (const name of ["add", "subtract", "multiply", "divide"]) evaluators[name] = arithmeticOf as Evaluate;
  return expression({ kind: "operation", operator, left, right });
}
type PlainDate = TemporalTypes.PlainDate;
type PlainTime = TemporalTypes.PlainTime;
type PlainDateTime = TemporalTypes.PlainDateTime;
type Instant = TemporalTypes.Instant;
interface MoveOptions {
  // What a month or year added to a day the target month lacks does:
  // "constrain" (the default) moves to the month's last day, "reject" refuses.
  readonly overflow?: Overflow;
}
function temporalOf(node: Extract<Node, { kind: "temporal" }>, left: unknown, right: unknown): unknown {
  return node.operator === "between" ? countBetween(left, right, node.unit) : moveTemporal(node.operator, left, right, node.unit, node.overflow);
}
function temporal<T>(operator: "plus" | "minus" | "between", left: unknown, right: unknown, unit: string, options: MoveOptions = {}): Expression<T> {
  const overflow = options.overflow ?? "constrain";
  // Refused here, as Temporal would refuse it on every run: the proof reads no overflow.
  if (overflow !== "constrain" && overflow !== "reject") throw new Error(`${operator} takes an overflow of "constrain" or "reject", not ${String(overflow)}`);
  evaluators.temporal = temporalOf as Evaluate;
  return expression({ kind: "temporal", operator, left, right, unit, overflow });
}
// A date, time, date-time or instant moved later by a whole number of one unit.
export function plus(value: Template<PlainDate>, amount: Template<number>, unit: CalendarUnit, options?: MoveOptions): Expression<PlainDate>;
export function plus(value: Template<PlainTime>, amount: Template<number>, unit: ClockUnit): Expression<PlainTime>;
export function plus(value: Template<PlainDateTime>, amount: Template<number>, unit: CalendarUnit | ClockUnit, options?: MoveOptions): Expression<PlainDateTime>;
export function plus(value: Template<Instant>, amount: Template<number>, unit: ClockUnit): Expression<Instant>;
export function plus(value: unknown, amount: Template<number>, unit: string, options?: MoveOptions): Expression<unknown> {
  return temporal("plus", value, amount, unit, options);
}
// A date, time, date-time or instant moved earlier by a whole number of one unit.
export function minus(value: Template<PlainDate>, amount: Template<number>, unit: CalendarUnit, options?: MoveOptions): Expression<PlainDate>;
export function minus(value: Template<PlainTime>, amount: Template<number>, unit: ClockUnit): Expression<PlainTime>;
export function minus(value: Template<PlainDateTime>, amount: Template<number>, unit: CalendarUnit | ClockUnit, options?: MoveOptions): Expression<PlainDateTime>;
export function minus(value: Template<Instant>, amount: Template<number>, unit: ClockUnit): Expression<Instant>;
export function minus(value: unknown, amount: Template<number>, unit: string, options?: MoveOptions): Expression<unknown> {
  return temporal("minus", value, amount, unit, options);
}
// The whole units from start to end, negative when end comes first; a part of
// a unit is dropped.
export function between(start: Template<PlainDate>, end: Template<PlainDate>, unit: CalendarUnit): Expression<number>;
export function between(start: Template<PlainTime>, end: Template<PlainTime>, unit: ClockUnit): Expression<number>;
export function between(start: Template<PlainDateTime>, end: Template<PlainDateTime>, unit: CalendarUnit | ClockUnit): Expression<number>;
export function between(start: Template<Instant>, end: Template<Instant>, unit: ClockUnit): Expression<number>;
export function between(start: unknown, end: unknown, unit: string): Expression<number> {
  return temporal("between", start, end, unit);
}
export function quotient(left: Template<number | bigint | Decimal | Rational>, right: Template<number | bigint | Decimal | Rational>): Expression<Rational> {
  evaluators.quotient = quotientOf as Evaluate;
  return expression({ kind: "operation", operator: "quotient", left, right });
}
const ROUNDINGS: readonly Rounding[] = ["half-up", "half-down", "half-even", "up", "down", "ceiling", "floor"];
// A decimal of `scale` digits after the point, rounded as `mode` says
// (ADR-0128): a decimal, a rational, an integer or an int64 rounded exactly, at
// any scale, so it always has an answer.
export function round(value: Template<number | bigint | Decimal | Rational>, scale: number, mode: Rounding): Expression<Decimal> {
  if (!Number.isSafeInteger(scale) || scale < 0) throw new Error(`round takes a whole number of digits, not ${scale}`);
  if (!ROUNDINGS.includes(mode)) throw new Error(`round takes a rounding mode of ${ROUNDINGS.join(", ")}, not ${String(mode)}`);
  evaluators.round = roundOf as Evaluate;
  return expression({ kind: "operation", operator: "round", left: value, right: scale, mode });
}
// The quotient of two numbers as a decimal of `scale` digits, rounded as
// `mode` says, as Souther's Decimal.divide is: it has an answer wherever the
// divisor is not nought.
export function divide(left: Template<number | bigint | Decimal | Rational>, right: Template<number | bigint | Decimal | Rational>, scale: number, mode: Rounding): Expression<Decimal> {
  return round(quotient(left, right), scale, mode);
}
export function nodeOf(value: unknown): Node | undefined {
  return typeof value === "object" && value !== null && !isTerm(value)
    ? (value as Expression<unknown>)[EXPRESSION] : undefined;
}
export function childrenOf(value: unknown): readonly unknown[] {
  const node = nodeOf(value);
  if (node?.kind === "bind") return [node.value, node.body];
  if (node?.kind === "map") return [node.values, node.body];
  if (node?.kind === "fold") return [node.values, node.initial, node.body];
  if (node?.kind === "call") return [node.input];
  if (node?.kind === "choose") return [node.yes, node.no];
  if (node?.kind === "construct") return [node.value];
  if (node?.kind === "native") return [node.run];
  if (node?.kind === "operation" || node?.kind === "temporal") return [node.left, node.right];
  if (isTerm(value) || atom(value)) return [];
  return Object.values(value as object);
}
export function modelDependencyIssue(template: unknown, definition: AnyBehavior, tags: readonly string[]): string | undefined {
  const inputOwnsRoot = Object.keys(definition.dependencies).length === 0 && tags.every(tag =>
    definition.input.discriminant === DEPS || Object.hasOwn(definition.input.variants[tag]!.shape, DEPS));
  const declared = new Set<string>();
  if (tags.some(tag => definition.input.discriminant.startsWith(LOCAL) || Object.keys(definition.input.variants[tag]!.shape).some(key => key.startsWith(LOCAL)))) return "Model input uses a reserved local name";
  function inspect(value: unknown, locals: ReadonlySet<string> = new Set()): string | undefined {
    if (isTerm(value) && localRoots(value).some(name => !locals.has(name))) return "Model local reference escapes its binding";
    if (isTerm(value) && !inputOwnsRoot) {
      const data = termData(value);
      for (const path of pathsOf(data)) {
        if (path[0] !== DEPS) continue;
        const name = path[1];
        if (name === undefined || !Object.hasOwn(definition.dependencies, name) || definition.dependencies[name]?.takes !== "nothing") return `Model requires a declared value dependency ${name ?? "<root>"}`;
      }
    }
    const node = nodeOf(value);
    if (node?.kind === "call") {
      const name = dependencyName(node.dependency);
      if (!Object.hasOwn(definition.dependencies, name) || definition.dependencies[name]?.takes !== "input") return "call requires a declared function dependency";
    }
    if (node?.kind === "bind" || node?.kind === "map" || node?.kind === "fold") {
      const names = node.kind === "fold" ? [node.name, node.accumulator] : [node.name];
      if (names.some(name => declared.has(name))) return "Model binding cannot be reused; declare a separate binding for each evaluation";
      names.forEach(name => declared.add(name));
      const refused = node.kind === "bind" ? answerRefusedBy(node.value, node.schema, definition) : undefined;
      if (refused) return refused;
      const before = node.kind === "bind" ? [node.value] : node.kind === "map" ? [node.values] : [node.values, node.initial];
      for (const child of before) { const issue = inspect(child, locals); if (issue) return issue; }
      return inspect(node.body, new Set([...locals, ...names]));
    }
    if (node?.kind === "choose") {
      const issue = inspect(node.condition, locals);
      if (issue) return issue;
    }
    for (const child of childrenOf(value)) {
      const issue = inspect(child, locals);
      if (issue) return issue;
    }
    return undefined;
  }
  return inspect(template);
}
// A call whose answer is a sum bound under a sum sharing none of its cases: every answer fails to bind.
function answerRefusedBy(value: unknown, bound: Schema<unknown>, definition: AnyBehavior): string | undefined {
  const call = nodeOf(value);
  if (call?.kind !== "call") return undefined;
  const name = dependencyName(call.dependency);
  const output = Object.hasOwn(definition.dependencies, name) ? definition.dependencies[name]!.output : undefined;
  if (output === undefined || !isVariantsSchema(output) || !isVariantsSchema(bound) || output.discriminant !== bound.discriminant) return undefined;
  const declared = output.variantTags as readonly string[];
  return declared.some(tag => (bound.variantTags as readonly string[]).includes(tag)) ? undefined
    : `Model binds the answer of ${name} under a schema taking none of the cases it declares (${declared.join(", ")}), so every run fails`;
}
export function atom(value: unknown): boolean {
  return value === null || typeof value !== "object" || isDecimal(value) ||
    Object.getPrototypeOf(value) !== Object.prototype && !Array.isArray(value);
}
export function choicesOf(template: unknown): readonly Extract<Node, { kind: "choose" }>[] {
  const nodes: Extract<Node, { kind: "choose" }>[] = [];
  function visit(value: unknown) {
    const node = nodeOf(value);
    if (node?.kind === "choose" && !nodes.includes(node)) nodes.push(node);
    childrenOf(value).forEach(visit);
  }
  visit(template);
  return nodes;
}
// Set by `mutationSite` the first time a place is named, not imported: a bundle that only runs a model must not carry the code that names places.
let carrySite: ((from: unknown, to: unknown) => void) | undefined;
export const carrySitesWith = (carry: (from: unknown, to: unknown) => void): void => { carrySite = carry; };
// A condition left where a value is expected is the boolean it holds as: `{ big: state.a.$gte(2) }` is `{ big: choose(state.a.$gte(2), true, false) }`.
// A rule counts by carrying `$and` or by the `kind` and fields it names (a copy such as `{ ...rule }` loses the non-enumerable `$and`, as `conditioned` and
// `isRuleOnly` also allow for); a state that merely has a `kind` field is left alone, and the
// condition of a `choose` stays a condition. A node or an object is rebuilt only where something under it changed, and a part that is
// shared is rebuilt once, so the template keeps its shape and its size. `rebuiltObject` hears of each plain object rebuilt, for a caller
// that tells some of them apart by identity (the records `effect` makes).
// What each kind of rule holds, so that a value counts as a copied rule only when it holds exactly that (and the `name` a rule may carry): a state
// with `kind: "all"` and a field of its own is data, not a rule.
const RULE_FIELDS: Readonly<Record<string, readonly string[]>> = {
  compare: ["operator", "left", "right"], relation: ["relation", "subject", "other"], all: ["of", "element", "each"], any: ["of", "element", "each"],
  and: ["rules"], or: ["rules"], not: ["rule"],
};
// A rule built by the term operators always has a term where data would have a plain value: a comparison reads a term on one side, a quantifier
// ranges over a term (`of`), a relation has a term as its `subject`, and a connective holds rules. Without that a value of this shape is state data.
export const isRuleCopy = (value: object): boolean => {
  const { kind } = value as { kind?: unknown };
  const fields = typeof kind === "string" && Object.hasOwn(RULE_FIELDS, kind) ? RULE_FIELDS[kind] : undefined;
  const part = value as Record<string, unknown>;
  const shaped = fields !== undefined && Object.keys(value).every(key => key === "kind" || key === "name" || fields.includes(key)) && fields.every(key => Object.hasOwn(value, key));
  if (!shaped) return false;
  const rule = (candidate: unknown): boolean => typeof candidate === "object" && candidate !== null && (typeof (candidate as { $and?: unknown }).$and === "function" || (nodeOf(candidate) === undefined && isRuleCopy(candidate)));
  switch (kind) {
    case "compare": return isTerm(part.left) || isTerm(part.right);
    case "relation": return isTerm(part.subject);
    case "all": case "any": return isTerm(part.of);
    case "and": case "or": return Array.isArray(part.rules) && part.rules.length > 0 && part.rules.every(rule);
    case "not": return rule(part.rule);
    default: return false;
  }
};
export function conditionsAsBooleans(template: unknown, rebuiltObject?: (original: object, copy: object) => void): unknown {
  const done = new Map<unknown, unknown>();
  function read(value: unknown): unknown {
    if (typeof value !== "object" || value === null || isTerm(value) || atom(value)) return value;
    if (done.has(value)) return done.get(value);
    const result = rebuilt(value);
    done.set(value, result);
    return result;
  }
  function rebuilt(value: object): unknown {
    const node = nodeOf(value);
    if (node?.kind === "native") return value;
    if (typeof (value as { $and?: unknown }).$and === "function" || (node === undefined && isRuleCopy(value))) {
      return expression({ kind: "choose", condition: value as Rule, yes: true, no: false });
    }
    if (node?.kind === "bind") return changed(value, [node.value, node.body], ([next, body]) => expression({ ...node, value: next, body }));
    if (node?.kind === "map") return changed(value, [node.values, node.body], ([values, body]) => expression({ ...node, values, body }));
    if (node?.kind === "fold") return changed(value, [node.values, node.initial, node.body], ([values, initial, body]) => expression({ ...node, values, initial, body }));
    if (node?.kind === "call") return changed(value, [node.input], ([input]) => expression({ ...node, input }));
    if (node?.kind === "choose") return changed(value, [node.yes, node.no], ([yes, no]) => expression({ ...node, yes, no }));
    if (node?.kind === "construct") return changed(value, [node.value], ([next]) => expression({ ...node, value: next }));
    if (node?.kind === "operation" || node?.kind === "temporal") return changed(value, [node.left, node.right], ([left, right]) => expression({ ...node, left, right }));
    if (Array.isArray(value)) return changed(value, value, next => next);
    const entries = Object.entries(value);
    return changed(value, entries.map(([, child]) => child), next => {
      const copy = Object.fromEntries(entries.map(([key], index) => [key, next[index]]));
      rebuiltObject?.(value, copy);
      return copy;
    });
  }
  function changed(original: unknown, children: readonly unknown[], build: (children: unknown[]) => unknown): unknown {
    const next = children.map(read);
    return next.every((child, index) => child === children[index]) ? original : build(next);
  }
  return read(template);
}
export function checkedTemplate(value: unknown, ancestors = new Set<unknown>(), remaining = { value: 10000 }): unknown {
  const built = rebuiltTemplate(value, ancestors, remaining);
  if (built !== value) carrySite?.(value, built);
  return built;
}
// Where each kind of node holds a value, in the order they are read.
const VALUES_IN: Readonly<Record<Node["kind"], readonly string[]>> = {
  bind: ["value", "body"], map: ["values", "body"], fold: ["values", "initial", "body"], call: ["input"], choose: ["yes", "no"],
  construct: ["value"], native: [], operation: ["left", "right"], temporal: ["left", "right"],
};
function rebuiltTemplate(value: unknown, ancestors: Set<unknown>, remaining: { value: number }): unknown {
  if (--remaining.value < 0) throw new Error("Model declaration exceeds 10000 nodes");
  if (typeof value === "function" || typeof value === "symbol") throw new Error("Model expressions cannot contain callbacks or symbols");
  if (typeof value === "object" && value !== null && STEPS.has(value)) throw new Error("A step made with step() is handed to map or fold, not left in a model");
  if (isTerm(value)) return value;
  if (atom(value)) {
    if (isDecimal(value)) return snapshotValue(value);
    if (value instanceof Date) {
      if (Number.isNaN(value.getTime())) throw new Error("Model constants cannot be an invalid Date");
      return snapshotValue(value);
    }
    if (value && typeof value === "object" && !isDecimal(value) && !isRational(value) && !String(value.constructor?.name).startsWith("Plain") && value.constructor?.name !== "Instant") throw new Error("Unsupported model constant");
    return value;
  }
  // As `conditionsAsBooleans` reads one: it is not called here, since a bundle that only runs a model has no room for it.
  if (typeof (value as { $and?: unknown }).$and === "function") return expression({ kind: "choose", condition: value as Rule, yes: true, no: false });
  if (ancestors.has(value)) throw new Error("Model expressions cannot contain cycles");
  const parents = new Set([...ancestors, value]);
  const check = (child: unknown) => checkedTemplate(child, parents, remaining);
  const node = nodeOf(value);
  if (node !== undefined) return expression({ ...node, ...Object.fromEntries(VALUES_IN[node.kind].map(key => [key, check((node as unknown as Record<string, unknown>)[key])])) } as Node);
  return Object.freeze(Array.isArray(value) ? value.map(check) : Object.fromEntries(Object.entries(value as object).map(([key, child]) => [key, check(child)])));
}
export const CONSTANT_CASE = Symbol("constant case");

export function model<Input, Result, Effect, Deps = unknown>(
  id: string,
  build: (input: TermOf<NoInfer<Input>>, deps: TermOf<NoInfer<Deps>>) => Template<ModelAnswer<NoInfer<Result>, NoInfer<Effect>>>,
): ModelBody<Input, Result, Effect, Deps> {
  const template = checkedTemplate(build(selfTerm<NoInfer<Input>>(), depsTerm<NoInfer<Deps>>()));
  return Object.freeze({
    kind: "model", id, expression: template, runs: template,
    guards: guardsOf(template) as ModelBody<Input, Result, Effect, Deps>["guards"],
    otherwise: () => { throw new Error("Expression models are interpreted"); },
  });
}
// Evaluates an expression model. A dependency call that answers a promise is
// awaited, and the evaluation then answers a promise too; one that answers a
// value continues at once, so a model whose dependencies answer values (or
// that calls none) is evaluated synchronously, as the analyses that trace it
// need. `read` is a generator that yields only a pending call.
// A rewrite of one fold a run is put to (Souther's ADR-0126): the walk
// stopping after its first step, or every step handed the seed in place of
// what the step before it answered. It is set around a run, as Souther's
// per-thread selector is, rather than threaded through every caller: the runs
// it is set for are synchronous, so nothing else runs while it is set.
export type Walk = "after one step" | "from the seed";
let walkRewrite: { readonly node: unknown; readonly walk: Walk } | undefined;
let walkObserver: ((node: unknown, elements: number) => void) | undefined;
export function withWalk<T>(
  rewrite: { readonly node: unknown; readonly walk: Walk } | undefined,
  observer: ((node: unknown, elements: number) => void) | undefined,
  run: () => T,
): T {
  const [rewriteBefore, observerBefore] = [walkRewrite, walkObserver];
  walkRewrite = rewrite;
  walkObserver = observer;
  try {
    return run();
  } finally {
    walkRewrite = rewriteBefore;
    walkObserver = observerBefore;
  }
}

// The step a run stopped at — an operation past its type, a division by
// nought, a construction its schema refuses, a move past a temporal type's
// range — handed to the observer set around the run (Souther 0.5.0 says a stop
// of the step it is at, not of a comparison it was found on the way to).
export type StopStep = Extract<Node, { kind: "operation" | "temporal" | "construct" }>;
let stopObserver: ((step: StopStep, error: unknown) => void) | undefined;
export function withStops<T>(observer: (step: StopStep, error: unknown) => void, run: () => T): T {
  const before = stopObserver;
  stopObserver = observer;
  try {
    return run();
  } finally {
    stopObserver = before;
  }
}
export function stopping<T>(step: StopStep, compute: () => T): T {
  if (stopObserver === undefined) return compute();
  try {
    return compute();
  } catch (error) {
    stopObserver(step, error);
    throw error;
  }
}

export function interpret(template: unknown, scope: unknown, options: {
  readonly steps?: number;
  readonly invoke?: (name: string, input: unknown) => unknown;
  readonly observe?: ComparisonObserver;
  readonly distinguish?: (distinction: Branch, outcome: boolean | string) => void;
  readonly arm?: (index: number, outcome: boolean) => void;
  // The steps one element of a map or a fold took through its body, which are
  // not steps of the way through the model around it.
  readonly iterate?: (iteration: Node, steps: readonly Step[]) => void;
  // The independent parts of the model (`independentParts`), whose steps are handed to `iterate`
  // as an iteration's are, apart from the way around them.
  readonly parts?: ReadonlySet<Node>;
  // A caller that cannot await abandons the evaluation at the first pending
  // call instead of resuming it, so no later call is made behind its back.
  readonly onPending?: (pending: PromiseLike<unknown>) => never;
} = {}): unknown {
  const compiled = fast.compiled?.(template, options);
  const steps = options.steps ?? fast.steps?.(template) ?? 100000;
  if (compiled) return compiled(scope, { remaining: steps });
  let remaining = steps;
  const choices = options.arm === undefined ? [] : choicesOf(template);
  let distinguishing = options.distinguish;
  function parsed(schema: Schema<unknown>, value: unknown): unknown {
    const result = schema.parse(value);
    if (!result.success) throw new Error(`Invalid local construction: ${result.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
    return snapshotValue(result.value);
  }
  const inPart = new Set<Node>();
  function* read(value: unknown, current: unknown = scope): Evaluation {
    if (--remaining < 0) throw new EvaluationLimit("Model evaluation step budget exceeded");
    if (isTerm(value)) return readOperand(value, current);
    const node = nodeOf(value);
    if (node !== undefined && options.parts?.has(node) && !inPart.has(node)) {
      const around = distinguishing;
      const steps: Step[] = [];
      distinguishing = (distinction, outcome) => steps.push({ distinction, outcome });
      inPart.add(node);
      try {
        return yield* read(value, current);
      } finally {
        inPart.delete(node);
        distinguishing = around;
        options.iterate?.(node, steps);
      }
    }
    if (node?.kind === "bind") return yield* read(node.body, withLocal(current, node.name, parsed(node.schema, yield* read(node.value, current))));
    if (node?.kind === "map" || node?.kind === "fold") {
      const values = yield* read(node.values, current);
      if (!Array.isArray(values)) throw new Error("Iteration expects an array");
      let accumulator = node.kind === "fold" ? parsed(node.output, yield* read(node.initial, current)) : undefined;
      const seed = accumulator;
      const walk = node.kind === "fold" && walkRewrite?.node === node ? walkRewrite.walk : undefined;
      if (node.kind === "fold") walkObserver?.(node, values.length);
      const result: unknown[] = [];
      for (const [index, value] of values.entries()) {
        if (walk === "after one step" && index > 0) break;
        if (walk === "from the seed") accumulator = seed;
        const elementScope = withLocal(current, node.name, parsed(node.element, value));
        const iterationScope = node.kind === "fold" ? withLocal(elementScope, node.accumulator, accumulator) : elementScope;
        const around = distinguishing;
        const steps: Step[] = [];
        distinguishing = (distinction, outcome) => steps.push({ distinction, outcome });
        let answer: unknown;
        try {
          answer = yield* read(node.body, iterationScope);
        } finally {
          // An element whose body fails took the way it failed on.
          distinguishing = around;
          options.iterate?.(node, steps);
        }
        const next = parsed(node.output, answer);
        if (node.kind === "fold") accumulator = next; else result.push(next);
      }
      return node.kind === "fold" ? accumulator : result;
    }
    if (node?.kind === "native") return node.run(current as never);
    if (node?.kind === "call") {
      if (!options.invoke) throw new Error("Dependency calls require an execution environment");
      const answer = options.invoke(dependencyName(node.dependency), yield* read(node.input, current));
      return isPromiseLike(answer) ? yield answer : answer;
    }
    if (node?.kind === "choose") {
      const outcome = holds(node.condition, current, options.observe, distinguishing);
      options.arm?.(choices.indexOf(node), outcome);
      return yield* read(outcome ? node.yes : node.no, current);
    }
    if (node?.kind === "construct") {
      const value = yield* read(node.value, current);
      return stopping(node, () => {
        const parsed = node.schema.parse(value);
        if (!parsed.success) throw new Error(`Invalid construction: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
        return parsed.value;
      });
    }
    if (node?.kind === "temporal") {
      const left = yield* read(node.left, current), right = yield* read(node.right, current);
      return stopping(node, () => evaluate("temporal", node, left, right));
    }
    if (node?.kind === "operation") {
      const left = yield* read(node.left, current), right = yield* read(node.right, current);
      return stopping(node, () => operate(node, left, right));
    }
    if (atom(value)) return value;

    if (Array.isArray(value)) {
      const elements: unknown[] = [];
      for (const child of value) elements.push(yield* read(child, current));
      return elements;
    }
    const entries: [string, unknown][] = [];
    for (const [key, child] of Object.entries(value as object)) entries.push([key, yield* read(child, current)]);
    return Object.fromEntries(entries);
  }
  const evaluation = read(template);
  const first = evaluation.next();
  if (first.done) return first.value;
  if (options.onPending !== undefined) {
    evaluation.return(undefined);
    return options.onPending(first.value);
  }
  return resume(evaluation, first.value);
}

export type Operation = Extract<Node, { kind: "operation" }>;
type Evaluate = (node: never, left: unknown, right: unknown) => unknown;
// Each builder registers how its node is worked out, so a model that never builds
// one leaves the arithmetic it needs out of the bundle.
// Kept on the global object under a registered symbol, as the terms are, since the
// CLI loads a specification in a module graph of its own.
const EVALUATORS = Symbol.for("chisel.evaluators");
const evaluators: Partial<Record<string, Evaluate>> = ((globalThis as Record<symbol, unknown>)[EVALUATORS] ??= {}) as Partial<Record<string, Evaluate>>;
export const registerEvaluator = (operator: string, evaluator: Evaluate): void => { evaluators[operator] = evaluator; };
export function evaluate(operator: string, node: Node, left: unknown, right: unknown): unknown {
  const found = evaluators[operator];
  if (found === undefined) throw new Error(`No way to work out ${operator}`);
  return found(node as never, left, right);
}
// What the analyses install, since a declaration made with the package root calls none of the builders above that register these.
export function installEvaluators(): void {
  evaluators.concat = concatOf as Evaluate;
  evaluators.append = appendOf as Evaluate;
  for (const name of ["add", "subtract", "multiply", "divide"]) evaluators[name] = arithmeticOf as Evaluate;
  evaluators.temporal = temporalOf as Evaluate;
  evaluators.quotient = quotientOf as Evaluate;
  evaluators.round = roundOf as Evaluate;
}
export function operate(node: Operation, left: unknown, right: unknown): unknown {
  try {
    return evaluate(node.operator, node, left, right);
  } catch (error) {
    // A whole number larger than the platform builds is a run short of room.
    if (error instanceof RangeError) throw new OutOfRoom(`No room to work out ${node.operator}: ${error.message}`);
    throw error;
  }
}
function roundOf(node: Operation, left: unknown, right: unknown): unknown {
  if (typeof left === "number" && !Number.isSafeInteger(left)) throw new Error("round takes an exact number");
  return decimalOf(roundedAt(fractionOf(left as number), right as number, node.mode ?? "half-even"));
}
export function concatOf(_node: Operation, left: unknown, right: unknown): string {
  if (typeof left !== "string" || typeof right !== "string") throw new Error("concat expects strings");
  return (left + right).normalize("NFC");
}
function appendOf(_node: Operation, left: unknown, right: unknown): unknown {
  if (!Array.isArray(left)) throw new Error("append expects an array");
  return [...left, right];
}
function quotientOf(_node: Operation, left: unknown, right: unknown): unknown {
  return fractionOf(left as number).dividedBy(fractionOf(right as number));
}
function arithmeticOf(node: Operation, left: unknown, right: unknown): unknown {
  if (isDecimal(left) && isDecimal(right)) {
    const a = fractionOf(left), b = fractionOf(right);
    return decimalOf(node.operator === "add" ? a.plus(b) : node.operator === "subtract" ? a.minus(b) : node.operator === "multiply" ? a.times(b) : a.dividedBy(b));
  }
  if (isRational(left) && isRational(right)) return node.operator === "add" ? left.plus(right) : node.operator === "subtract" ? left.minus(right) : node.operator === "multiply" ? left.times(right) : left.dividedBy(right);
  if (typeof left === "bigint" && typeof right === "bigint") {
    if (node.operator === "divide" && (right === 0n || left % right !== 0n)) throw new Error("Integer division must be exact and nonzero");
    return node.operator === "add" ? left + right : node.operator === "subtract" ? left - right : node.operator === "multiply" ? left * right : left / right;
  }
  if (typeof left !== "number" || typeof right !== "number") throw new Error("Arithmetic expects matching numeric types");
  if (node.operator === "divide" && right === 0) throw new Error("Division by zero");
  const result = node.operator === "add" ? left + right : node.operator === "subtract" ? left - right : node.operator === "multiply" ? left * right : left / right;
  if (!Number.isFinite(result) || Number.isInteger(result) && !Number.isSafeInteger(result)) throw new Error("Arithmetic result is outside the exact number range");
  return result;
}

// A generator over the expression being read: it yields a call's pending
// answer and is resumed with what the answer settles to.
type Evaluation = Generator<PromiseLike<unknown>, unknown, unknown>;

async function resume(evaluation: Evaluation, pending: PromiseLike<unknown>): Promise<unknown> {
  for (;;) {
    let settled: { readonly value: unknown } | { readonly error: unknown };
    try {
      settled = { value: await pending };
    } catch (error) {
      settled = { error };
    }
    const step = "error" in settled ? evaluation.throw(settled.error) : evaluation.next(settled.value);
    if (step.done) return step.value;
    pending = step.value;
  }
}
// The parts of a model whose values meet only in its answer: each field of the answer (and each
// element of a list in it), through plain objects and lists and the bodies of binds of a value
// that chooses nothing, that holds a choice. No part reads what another computes, so the way a run
// takes through one never turns on the way it takes through another, and each part's ways are
// listed on their own rather than combined with every way of every other part. Undefined where
// fewer than two parts hold a choice, which leaves the model one part, as it always was.
const partLabels = new WeakMap<object, string>();
const partTemplates = new WeakMap<object, unknown>();
const partsCache = new WeakMap<object, readonly Node[] | null>();
export function independentParts(template: unknown): readonly Node[] | undefined {
  if (template === null || typeof template !== "object") return undefined;
  const cached = partsCache.get(template);
  if (cached !== undefined) return cached ?? undefined;
  const parts: Node[] = [];
  const collect = (value: unknown, at: string): void => {
    const node = nodeOf(value);
    if (node === undefined) {
      if (isTerm(value) || value === null || typeof value !== "object") return;
      if (Array.isArray(value)) value.forEach((child, index) => collect(child, `${at}[${index}]`));
      else for (const [key, child] of Object.entries(value)) collect(child, at === "" ? key : `${at}.${key}`);
      return;
    }
    if (choicesOf(value).length === 0) return;
    if (node.kind === "bind" && choicesOf(node.value).length === 0) { collect(node.body, at); return; }
    if (!parts.includes(node)) {
      parts.push(node);
      partTemplates.set(node, value);
      if (!partLabels.has(node)) partLabels.set(node, at === "" ? "answer" : at);
    }
  };
  collect(template, "");
  const found = parts.length >= 2 ? parts : undefined;
  partsCache.set(template, found ?? null);
  return found;
}

export function partTemplate(node: object): unknown {
  return partTemplates.get(node);
}

export function partLabel(node: unknown): string | undefined {
  return node !== null && typeof node === "object" ? partLabels.get(node) : undefined;
}

export function isIteration(node: unknown): node is Extract<Node, { kind: "map" | "fold" }> {
  const kind = (node as { readonly kind?: unknown } | undefined)?.kind;
  return kind === "map" || kind === "fold";
}

export interface ModelPath {
  readonly value: unknown;
  readonly steps: readonly Step[];
  readonly choices: readonly { readonly condition: Rule; readonly outcome: boolean }[];
}
export function* modelPaths(template: unknown, facts: Facts = NO_FACTS): Generator<ModelPath & { readonly facts: Facts }> {
  const node = nodeOf(template);
  if (node?.kind === "choose") {
    for (const outcome of outcomesOf(node.condition, facts)) for (const branch of modelPaths(outcome.result ? node.yes : node.no, outcome.facts)) {
      yield { value: branch.value, steps: [...outcome.steps, ...branch.steps], choices: [{ condition: node.condition, outcome: outcome.result }, ...branch.choices], facts: branch.facts };
    }
    return;
  }
  const children = node?.kind === "map" ? [node.values] : node?.kind === "fold" ? [node.values, node.initial] : childrenOf(template);
  if (children.length === 0) { yield { value: template, steps: [], choices: [], facts }; return; }
  type Partial = ModelPath & { values: unknown[]; facts: Facts };
  function* product(index: number, before: Partial): Generator<Partial> {
    if (index === children.length) { yield before; return; }
    for (const child of modelPaths(children[index], before.facts)) yield* product(index + 1, { value: undefined, values: [...before.values, child.value], steps: [...before.steps, ...child.steps], choices: [...before.choices, ...child.choices], facts: child.facts });
  }
  for (const path of product(0, { value: undefined, values: [], steps: [], choices: [], facts })) {
    const value = replaceChildren(template, path.values);
    yield { value, steps: path.steps, choices: path.choices, facts: path.facts };
  }
}

export function replaceChildren(template: unknown, values: readonly unknown[]): unknown {
  const node = nodeOf(template);
  if (node?.kind === "bind") return expression({ ...node, value: values[0], body: values[1] });
  if (node?.kind === "map") return expression({ ...node, values: values[0], body: values.length > 1 ? values[1] : node.body });
  if (node?.kind === "fold") return expression({ ...node, values: values[0], initial: values[1], body: values.length > 2 ? values[2] : node.body });
  if (node?.kind === "call") return expression({ ...node, input: values[0] });
  if (node?.kind === "construct") return expression({ ...node, value: values[0] });
  if (node?.kind === "operation" || node?.kind === "temporal") return expression({ ...node, left: values[0], right: values[1] });
  return Array.isArray(template) ? values : Object.fromEntries(Object.keys(template as object).map((key, index) => [key, values[index]]));
}

// What a model binds, read where the binding is read, so its choices are
// conditions on the input and measured like any guard:
// - a field of the input is the field itself; bound under another schema than
//   the field's, the binding is kept to parse the field with it;
// - a sum or difference of input numbers, a multiple of one by a whole number,
//   a constant, or an object of such values is read as that expression, unless
//   it is computed and the schema it is bound under has invariants of its own.
// A binding of anything else (a quotient, a concatenation, a temporal value,
// an iteration's answer) is left as it is and read as a value of its own.
export function inlineInputBindings(template: unknown, schemaAt: (path: readonly string[]) => Schema<unknown> | undefined): unknown {
  let inlined = false;
  type Alias = (rest: readonly string[]) => Replacement | undefined;
  // Integers and decimals are added exactly at run time as in an expression;
  // a number is added in floating point, so a sum of numbers is not read.
  const kindAt = (path: readonly string[]) => (schemaAt(path) as { readonly kind?: string } | undefined)?.kind;
  const aliasOf = (value: unknown): Alias | undefined => {
    if (isTerm(value)) {
      const data = termData(value);
      if (data.kind === "position") {
        return data.measure === "value" ? rest => ({ with: rest.length === 0 ? value : positionTerm([...data.path, ...rest], "value") }) : undefined;
      }
      return rest => (rest.length === 0 ? { with: value } : undefined);
    }
    const node = nodeOf(value);
    if (node === undefined) {
      if (atom(value)) return rest => (rest.length === 0 ? { with: value } : undefined);
      return rest => {
        const [key, ...more] = rest;
        if (key === undefined || !Object.hasOwn(value as object, key)) return undefined;
        return aliasOf((value as Record<string, unknown>)[key])?.(more);
      };
    }
    if (node.kind === "construct") return aliasOf(node.value);
    if (node.kind !== "operation" || !["add", "subtract", "multiply", "quotient"].includes(node.operator)) return undefined;
    const kindOf = (side: unknown): "integer" | "decimal" | "either" | undefined => {
      if (typeof side === "number") return Number.isSafeInteger(side) ? "either" : undefined;
      if (isDecimal(side)) return "decimal";
      if (!isTerm(side)) return undefined;
      const data = termData(side);
      if (data.kind === "at") return undefined;
      const kinds = new Set(pathsOf(data).map(path => (path[0]!.startsWith(LOCAL) ? undefined : kindAt(path))));
      if (data.kind === "linear") kinds.add(isDecimal(data.constant) ? "decimal" : "integer");
      return kinds.size === 1 && (kinds.has("integer") || kinds.has("decimal")) ? [...kinds][0] as "integer" | "decimal" : undefined;
    };
    const left = aliasOf(node.left)?.([]), right = aliasOf(node.right)?.([]);
    if (left === undefined || right === undefined || left.over !== undefined || right.over !== undefined) return undefined;
    const [leftKind, rightKind] = [kindOf(left.with), kindOf(right.with)];
    if (leftKind === undefined || rightKind === undefined) return undefined;
    // A decimal and a plain number are no sum the model computes as written.
    if (leftKind !== rightKind && leftKind !== "either" && rightKind !== "either") return undefined;
    if (node.operator !== "multiply" && (leftKind === "decimal" || rightKind === "decimal") && (leftKind === "either" || rightKind === "either")) return undefined;
    if (node.operator === "quotient") {
      // A quotient by a whole number stands in a comparison multiplied out.
      const divisor = right.with;
      return typeof divisor === "number" && Number.isSafeInteger(divisor) && divisor !== 0
        ? rest => (rest.length === 0 ? { with: left.with, over: divisor } : undefined)
        : undefined;
    }
    const combined = node.operator === "multiply"
      ? (Number.isSafeInteger(right.with) ? linearCombination([{ operand: left.with, coefficient: right.with as number }])
        : Number.isSafeInteger(left.with) ? linearCombination([{ operand: right.with, coefficient: left.with as number }]) : undefined)
      : linearCombination([{ operand: left.with, coefficient: 1 }, { operand: right.with, coefficient: node.operator === "add" ? 1 : -1 }]);
    if (combined === undefined) return undefined;
    const decimal = leftKind === "decimal" || rightKind === "decimal";
    const exact = decimal && typeof combined === "number" ? decimalOf(fractionOf(combined)) : combined;
    return rest => (rest.length === 0 ? { with: exact } : undefined);
  };
  // A local is bound once, so a condition, a part of one or a node written in
  // two places is rewritten alike in both, and stands for one rewritten object.
  const rewrittenRules = new Map<Rule, Rule>();
  const rewrittenNodes = new Map<object, unknown>();
  const visit = (value: unknown, aliases: ReadonlyMap<string, Alias>): unknown => {
    const node = nodeOf(value);
    if (node === undefined) return rewrite(value, aliases);
    if (!rewrittenNodes.has(node)) rewrittenNodes.set(node, rewrite(value, aliases));
    return rewrittenNodes.get(node);
  };
  const rewrite = (value: unknown, aliases: ReadonlyMap<string, Alias>): unknown => {
    const replace = (path: readonly string[]) => (path.length > 0 ? aliases.get(path[0]!)?.(path.slice(1)) : undefined);
    if (isTerm(value)) {
      if (aliases.size === 0) return value;
      const found = substitutedOperand(value, replace);
      return found === undefined || found.over !== undefined ? value : found.with;
    }
    const node = nodeOf(value);
    if (node === undefined) {
      if (atom(value)) return value;
      return Array.isArray(value) ? value.map(item => visit(item, aliases))
        : Object.fromEntries(Object.entries(value as object).map(([key, child]) => [key, visit(child, aliases)]));
    }
    switch (node.kind) {
      case "bind": {
        const bound = visit(node.value, aliases);
        const position = isTerm(bound) ? positionData(bound) : undefined;
        if (position !== undefined && position.measure === "value" && position.path.length > 0 && !position.path[0]!.startsWith(LOCAL)) {
          inlined = true;
          // The binding is kept, so the field is still parsed with its schema
          // and a read the field cannot stand in for still reads the local.
          const body = visit(node.body, new Map([...aliases, [node.name, rest => ({ with: positionTerm([...position.path, ...rest], "value") })]]));
          return expression({ ...node, value: bound, body });
        }
        // A computed value bound under a schema with invariants may be one the
        // schema refuses at run time, which the expression it would stand for
        // does not say, so it stays a local of its own.
        const refusable = nodeOf(bound) !== undefined && node.schema.invariants.length > 0;
        const alias = isAnswer(node.name) || refusable ? undefined : aliasOf(bound);
        if (alias !== undefined) inlined = true;
        return expression({ ...node, value: bound, body: visit(node.body, alias === undefined ? aliases : new Map([...aliases, [node.name, alias]])) });
      }
      case "choose": {
        const condition = aliases.size === 0 ? node.condition : substitutedRule(node.condition, replace, rewrittenRules);
        return expression({ ...node, condition, yes: visit(node.yes, aliases), no: visit(node.no, aliases) });
      }
      case "map":
        return expression({ ...node, values: visit(node.values, aliases), body: visit(node.body, aliases) });
      case "fold":
        return expression({ ...node, values: visit(node.values, aliases), initial: visit(node.initial, aliases), body: visit(node.body, aliases) });
      case "call":
        return expression({ ...node, input: visit(node.input, aliases) });
      case "construct":
        return expression({ ...node, value: visit(node.value, aliases) });
      case "operation":
      case "temporal":
        return expression({ ...node, left: visit(node.left, aliases), right: visit(node.right, aliases) });
    }
  };
  const result = visit(template, new Map());
  return inlined ? result : template;
}

export function guardsOf(template: unknown): ModelBody<unknown, unknown, unknown>["guards"] {
  return choicesOf(template).map(node => ({ kind: "guard" as const, condition: node.condition, orElse: () => { throw new Error("Expression guards are interpreted"); } }));
}

// The calls a model makes, by dependency, with the argument each is written with.
export function callsIn(template: unknown): readonly { readonly dependency: string; readonly input: unknown }[] {
  const node = nodeOf(template);
  const own = node?.kind === "call" ? [{ dependency: dependencyName(node.dependency), input: node.input }] : [];
  return [...own, ...childrenOf(template).flatMap(callsIn)];
}

// The input with an argument written so it reads `value`: each field of the
// input the argument reads takes the part of `value` it stands at, and a
// constant must already be `value`. Undefined where the argument is computed
// or reads anything but the input.
export function writtenArgument(input: unknown, argument: unknown, value: unknown): unknown {
  if (isTerm(argument)) {
    const position = positionData(argument);
    if (position === undefined || position.measure !== "value") return undefined;
    const [first] = position.path;
    if (first !== undefined && (first === DEPS || first.startsWith(LOCAL))) return undefined;
    return writePath(input, position.path, value);
  }
  if (nodeOf(argument) !== undefined) return undefined;
  if (atom(argument)) return deepEqualValue(argument, value) ? input : undefined;
  if (typeof value !== "object" || value === null || Array.isArray(argument) !== Array.isArray(value)) return undefined;
  const keys = Object.keys(argument as object);
  if (keys.length !== Object.keys(value).length) return undefined;
  let written: unknown = input;
  for (const key of keys) {
    if (!Object.hasOwn(value, key)) return undefined;
    written = writtenArgument(written, (argument as Record<string, unknown>)[key], (value as Record<string, unknown>)[key]);
    if (written === undefined) return undefined;
  }
  return written;
}

function writePath(value: unknown, path: readonly string[], leaf: unknown): unknown {
  const [key, ...rest] = path;
  if (key === undefined) return leaf;
  const record = (typeof value === "object" && value !== null ? value : {}) as Readonly<Record<string, unknown>>;
  return { ...record, [key]: writePath(record[key], rest, leaf) };
}

function deepEqualValue(left: unknown, right: unknown): boolean {
  return left === right || (isDecimal(left) && isDecimal(right) && left.equals(right));
}

// Every map and fold in a model with the steps the choices around it take to
// reach it, one entry per way of reaching it.
export interface IterationEntry { readonly node: Extract<Node, { kind: "map" | "fold" }>; readonly steps: readonly Step[] }
export function* iterationEntries(template: unknown, steps: readonly Step[] = [], facts: Facts = NO_FACTS): Generator<IterationEntry> {
  const node = nodeOf(template);
  if (node?.kind === "choose") {
    // A choice whose branches hold no iteration is not expanded: its outcomes may be far more than any iteration needs.
    if (iterationsOf(node.yes).length === 0 && iterationsOf(node.no).length === 0) return;
    for (const outcome of outcomesOf(node.condition, facts)) yield* iterationEntries(outcome.result ? node.yes : node.no, [...steps, ...outcome.steps], outcome.facts);
    return;
  }
  if (node?.kind === "map" || node?.kind === "fold") yield { node, steps };
  for (const child of childrenOf(template)) yield* iterationEntries(child, steps, facts);
}

// Every map and fold in a model, each with the body one element is read in.
export function iterationsOf(template: unknown): readonly Extract<Node, { kind: "map" | "fold" }>[] {
  const node = nodeOf(template);
  const own = node?.kind === "map" || node?.kind === "fold" ? [node] : [];
  return [...own, ...childrenOf(template).flatMap(iterationsOf)];
}

// The values a model reads that no input field holds, each under the schema it
// takes, besides a dependency's answer: what a bind holds that is read as a
// value of its own, an element of a map or a fold, and a fold's accumulator.
// `opaque` where the input settles the value in a way no position shows, so a
// way reading it is told only by a row taking it: a computed value, an
// accumulator, and an element of anything but an array the input holds.
export function localsOf(template: unknown, opaque: ReadonlySet<string> = new Set()): readonly { readonly name: string; readonly schema: Schema<unknown>; readonly opaque: boolean }[] {
  const node = nodeOf(template);
  const rootedIn = (value: unknown, seen: ReadonlySet<string>): boolean => {
    const position = isTerm(value) ? positionData(value) : undefined;
    const first = position?.path[0];
    return position !== undefined && position.measure === "value" && first !== undefined && first !== DEPS && !isAnswer(first) && !seen.has(first);
  };
  if (node?.kind === "bind" && !isAnswer(node.name)) {
    const inner = new Set([...opaque, node.name]);
    return [{ name: node.name, schema: node.schema, opaque: true }, ...childrenOf(template).flatMap(child => localsOf(child, inner))];
  }
  if (node?.kind === "map" || node?.kind === "fold") {
    const elementOpaque = !rootedIn(node.values, opaque);
    const own = [{ name: node.name, schema: node.element, opaque: elementOpaque }, ...(node.kind === "fold" ? [{ name: node.accumulator, schema: node.output, opaque: true }] : [])];
    const inner = new Set([...opaque, ...own.filter(local => local.opaque).map(local => local.name)]);
    return [...own, ...childrenOf(template).flatMap(child => localsOf(child, inner))];
  }
  return childrenOf(template).flatMap(child => localsOf(child, opaque));
}

// The top-level input fields a run of the model may turn on: every field it
// reads, since a value computed before a choice may throw on one, less what a
// dependency is asked where `matters` says neither its answer nor its refusal
// of the argument differs with it. Undefined where the model reads the whole
// input.
export function fieldsTurnedOn(template: unknown, matters: (dependency: string, argument: unknown) => boolean = () => true): ReadonlySet<string> | undefined {
  const fields = new Set<string>();
  let whole = false;
  const add = (path: readonly string[]) => {
    if (path.length === 0) whole = true;
    else if (!path[0]!.startsWith(LOCAL) && path[0] !== DEPS) fields.add(path[0]!);
  };
  const visit = (value: unknown): void => {
    if (isTerm(value)) {
      const data = termData(value);
      pathsOf(data).forEach(add);
      return;
    }
    const node = nodeOf(value);
    if (node?.kind === "choose") pathsReadOfRule(node.condition).forEach(add);
    if (node?.kind === "call" && !matters(dependencyName(node.dependency), node.input)) return;
    childrenOf(value).forEach(visit);
  };
  visit(template);
  return whole ? undefined : fields;
}

// The rules and nodes of a rewritten model standing for those of the model as
// written, read off the two trees side by side: the rewrite keeps every node
// and the shape of every condition.
export interface Translation {
  readonly rules: ReadonlyMap<object, object>;
  readonly nodes: ReadonlyMap<object, object>;
}
export function translationOf(written: unknown, rewritten: unknown): Translation {
  const rules = new Map<object, object>();
  const nodes = new Map<object, object>();
  const pairRules = (a: Rule, b: Rule): void => {
    if (a === b) return;
    rules.set(a, b);
    if ((a.kind === "and" || a.kind === "or") && (b.kind === "and" || b.kind === "or")) a.rules.forEach((part, index) => b.rules[index] && pairRules(part, b.rules[index]!));
    if (a.kind === "not" && b.kind === "not") pairRules(a.rule, b.rule);
    if ((a.kind === "all" || a.kind === "any") && (b.kind === "all" || b.kind === "any")) pairRules(a.each, b.each);
  };
  const walk = (a: unknown, b: unknown): void => {
    if (a === b) return;
    const left = nodeOf(a), right = nodeOf(b);
    if (left !== undefined && right !== undefined) {
      nodes.set(left, right);
      if (left.kind === "choose" && right.kind === "choose") pairRules(left.condition, right.condition);
    }
    const [first, second] = [childrenOf(a), childrenOf(b)];
    first.forEach((child, index) => walk(child, second[index]));
  };
  walk(written, rewritten);
  return { rules, nodes };
}
