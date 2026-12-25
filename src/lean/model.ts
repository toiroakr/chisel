import { TERM, compileRule, isTerm, reader, registry, ruleOf, term, withLocal } from "./rule.js";
import type { Choice, KeysOfEvery } from "./rule.js";
import { formatIssues } from "../errors.js";
import type { Schema } from "../schema.js";
import type { Ref, Terms } from "./rule.js";
import { declarationChecks } from "../hooks.js";
import type { Execution, ModelAnswer, ModelBody } from "../behavior.js";
import type { Built as Expression, WrittenFor } from "../model.js";
import type { Rule } from "../rule.js";

const EXPRESSION = Symbol.for("chisel.expression");
const DEPS = "#deps";

export type Template<T, Whole = T> = Ref<T> | Expression<T> | (T extends readonly (infer E)[]
  ? readonly Template<E>[]
  : T extends Date ? T : T extends object
    ? { readonly [K in keyof T]: Template<T[K]> } & { readonly [K in Exclude<KeysOfEvery<Whole>, keyof T>]?: never }
    : T);

const nodeOf = (value: unknown): { readonly kind: string } & Record<string, unknown> | undefined =>
  typeof value === "object" && value !== null ? (value as Record<symbol, never>)[EXPRESSION] : undefined;

const expression = <T>(node: object): Expression<T> => Object.freeze({ [EXPRESSION]: Object.freeze(node) }) as unknown as Expression<T>;

type Branch = boolean | Rule | Choice;
type ResultOf<T> = T extends Choice<infer V> ? V : T;
// Contextual typing as a condition would also admit boolean references.
type ModelContext<T> = [T] extends [Rule | boolean] ? [never] : WrittenFor<T>;
export function choose<Yes, No = Yes>(condition: Rule | Choice, yes: NoInfer<Template<Yes>>, no: NoInfer<Template<No>>, ...written: ModelContext<Yes | No>): Expression<Yes | No>;
export function choose<Yes extends Branch, No extends Branch = Yes>(condition: Rule | Choice, yes: Yes, no: No): Choice<ResultOf<Yes | No>>;
export function choose<Yes extends boolean | Rule, No extends boolean | Rule = Yes>(condition: Rule | Choice, yes: Yes | Choice<Yes>, no: No | Choice<No>): Choice<Yes | No>;
export function choose<Yes, No = Yes>(condition: boolean | Rule | Choice, yes: NoInfer<Template<Yes>>, no: NoInfer<Template<No>>, ...written: ModelContext<Yes | No>): Template<Yes | No>;
export function choose<Yes, No = Yes>(condition: Rule | Choice, yes: NoInfer<Template<Yes>>, no: NoInfer<Template<No>>): Expression<Yes | No>;
export function choose<Yes, No = Yes>(condition: boolean | Rule | Choice, yes: NoInfer<Template<Yes>>, no: NoInfer<Template<No>>): Template<Yes | No>;
export function choose(given: boolean | Rule | Choice, yes: unknown, no: unknown): unknown {
  const condition = ruleOf(given);
  if (typeof condition === "boolean") return condition ? yes : no;
  registry.nodes.choose = (node: { condition: Rule; yes: unknown; no: unknown }, compile) => {
    const [test, then, otherwise] = [compileRule(node.condition), compile(node.yes), compile(node.no)];
    return scope => test(scope) ? then(scope) : otherwise(scope);
  };
  return expression({ kind: "choose", condition, yes, no });
}

let locals = 0;
const parsedBy = (schema: Schema<unknown>, value: unknown): unknown => {
  const result = schema.parse(value);
  if (!result.success) throw new Error(formatIssues("Invalid local construction", result.issues));
  return structuredClone(result.value);
};

export function bind<Value, Result>(schema: Schema<Value>, value: NoInfer<Template<Value>>, build: (value: Terms<Value>) => Template<Result>): Expression<Result> {
  const name = `#local:${locals++}`;
  registry.nodes.bind = (node: { name: string; schema: Schema<unknown>; value: unknown; body: unknown }, compile) => {
    const [bound, body] = [compile(node.value), compile(node.body)];
    return scope => body(withLocal(scope, node.name, parsedBy(node.schema, bound(scope))));
  };
  return expression({ kind: "bind", name, schema, value, body: build(term([name]) as never) });
}

type Iteration = { kind: "map" | "fold"; name: string; accumulator?: string; element: Schema<unknown>; output: Schema<unknown>; values: unknown; initial?: unknown; body: unknown };

function iterate(node: Iteration, compile: (template: unknown) => (scope: unknown) => unknown): (scope: unknown) => unknown {
  const [values, initial, body] = [compile(node.values), node.kind === "fold" ? compile(node.initial) : undefined, compile(node.body)];
  return scope => {
    const items = values(scope);
    if (!Array.isArray(items)) throw new Error("Iteration expects an array");
    let accumulator = initial === undefined ? undefined : parsedBy(node.output, initial(scope));
    const answers: unknown[] = [];
    for (const item of items) {
      const local = withLocal(scope, node.name, parsedBy(node.element, item));
      const answer = parsedBy(node.output, body(initial === undefined ? local : withLocal(local, node.accumulator!, accumulator)));
      if (initial === undefined) answers.push(answer);
      else accumulator = answer;
    }
    return initial === undefined ? answers : accumulator;
  };
}

export function map<Element, Result>(element: Schema<Element>, output: Schema<Result>, values: Template<readonly NoInfer<Element>[]>, build: (value: Terms<Element>) => NoInfer<Template<Result>>): Expression<readonly Result[]> {
  const name = `#local:${locals++}`;
  registry.nodes.map = iterate as never;
  return expression({ kind: "map", name, element, output, values, body: build(term([name]) as never) });
}

export function fold<Element, Accumulator>(element: Schema<Element>, output: Schema<Accumulator>, values: Template<readonly NoInfer<Element>[]>, initial: NoInfer<Template<Accumulator>>, build: (accumulator: Terms<Accumulator>, value: Terms<Element>) => NoInfer<Template<Accumulator>>): Expression<Accumulator> {
  const name = `#local:${locals++}`, accumulator = `#local:${locals++}@accumulator`;
  registry.nodes.fold = iterate as never;
  return expression({ kind: "fold", name, accumulator, element, output, values, initial, body: build(term([accumulator]) as never, term([name]) as never) });
}

type Pair = { left: unknown; right: unknown; operator: string };
const operation = (operator: string, left: unknown, right: unknown, work: (node: Pair, a: never, b: never) => unknown): Expression<never> => {
  registry.nodes.operation = (node: Pair, compile) => {
    const [a, b] = [compile(node.left), compile(node.right)];
    return scope => registry.operations[node.operator]!(node as never, a(scope) as never, b(scope) as never);
  };
  registry.operations[operator] = work as never;
  return expression({ kind: "operation", operator, left, right });
};

// Numbers and bigints; a decimal or a rational is worked out by the method-based runtime.
export function arithmetic<T extends number | bigint>(operator: "add" | "subtract" | "multiply" | "divide", left: Template<T>, right: NoInfer<Template<T>>): Expression<T> {
  const apply = (node: Pair, a: number | bigint, b: number | bigint): unknown => {
    if (typeof a !== typeof b || (typeof a !== "number" && typeof a !== "bigint")) throw new Error("Arithmetic expects matching numeric types");
    if (node.operator === "divide" && (typeof a === "bigint" ? b === 0n || (a as bigint) % (b as bigint) !== 0n : b === 0)) throw new Error(typeof a === "bigint" ? "Integer division must be exact and nonzero" : "Division by zero");
    const answer = ({ add: (x: never, y: never) => (x as number) + (y as number), subtract: (x: never, y: never) => (x as number) - (y as number), multiply: (x: never, y: never) => (x as number) * (y as number), divide: (x: never, y: never) => (x as number) / (y as number) })[node.operator as "add"](a as never, b as never);
    if (typeof answer === "number" && (!Number.isFinite(answer) || (Number.isInteger(answer) && !Number.isSafeInteger(answer)))) throw new Error("Arithmetic result is outside the exact number range");
    return answer;
  };
  return operation(operator, left, right, apply as never) as unknown as Expression<T>;
}

export function concat(left: Template<string>, right: Template<string>): Expression<string> {
  return operation("concat", left, right, ((_node: Pair, a: string, b: string) => {
    if (typeof a !== "string" || typeof b !== "string") throw new Error("concat expects strings");
    return (a + b).normalize("NFC");
  }) as never) as unknown as Expression<string>;
}

function compile(template: unknown): (scope: unknown) => unknown {
  if (typeof template !== "object" || template === null) return () => template;
  if (isTerm(template)) return reader(template);
  if (template instanceof Date) {
    const copy = new Date(template);
    return () => new Date(copy);
  }
  const below = (child: unknown) => compile(child);
  const node = nodeOf(template);
  if (node !== undefined) {
    const build = registry.nodes[node.kind];
    if (build === undefined) throw new Error(`No way to read ${node.kind}`);
    return build(node as never, below);
  }
  if (Array.isArray(template) || Object.getPrototypeOf(template) === Object.prototype) {
    const entries = Object.entries(template).map(([key, item]) => [key, below(item)] as const);
    return Array.isArray(template)
      ? scope => entries.map(([, item]) => item(scope))
      : scope => Object.fromEntries(entries.map(([key, item]) => [key, item(scope)]));
  }
  return () => template;
}

export type LeanModelBody<Input, Result, Effect, Deps> = ModelBody<Input, Result, Effect, Deps> & {
  readonly run: (scope: unknown) => Execution<Result, Effect>;
};

export function model<Input, Result, Effect, Deps = unknown>(
  id: string,
  build: (input: Terms<NoInfer<Input>>, deps: Terms<NoInfer<Deps>>) => Template<ModelAnswer<NoInfer<Result>, NoInfer<Effect>>>,
): LeanModelBody<Input, Result, Effect, Deps> {
  const written = build(term() as never, term([DEPS]) as never);
  // The analyses read the copy the checks make, taken now as what runs is, so the two cannot come apart when the caller changes the template later.
  const template = declarationChecks.template?.(written) ?? written;
  const run = compile(template);
  return Object.freeze({
    kind: "model",
    id,
    expression: template,
    runs: template,
    get guards() {
      return declarationChecks.guards?.(template) ?? [];
    },
    otherwise: () => {
      throw new Error("Expression models are interpreted");
    },
    run,
  }) as unknown as LeanModelBody<Input, Result, Effect, Deps>;
}

export { TERM };
