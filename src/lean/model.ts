import { TERM, compileRule, isTerm, reader, registry, term } from "./rule.js";
import type { Ref, Terms } from "./rule.js";
import { declarationChecks } from "../hooks.js";
import type { Execution, RulesDecision } from "../behavior.js";
import type { Expression } from "../model.js";
import type { Rule } from "../rule.js";

const EXPRESSION = Symbol.for("chisel.expression");
const DEPS = "#deps";

export type Template<T> = Ref<T> | Expression<T> | (T extends readonly (infer E)[]
  ? readonly Template<E>[]
  : T extends Date ? T : T extends object ? { readonly [K in keyof T]: Template<T[K]> } : T);

const nodeOf = (value: unknown): { readonly kind: string } & Record<string, unknown> | undefined =>
  typeof value === "object" && value !== null ? (value as Record<symbol, never>)[EXPRESSION] : undefined;

const expression = <T>(node: object): Expression<T> => Object.freeze({ [EXPRESSION]: Object.freeze(node) }) as unknown as Expression<T>;

export function choose<Yes, No = Yes>(condition: Rule, yes: NoInfer<Template<Yes>>, no: NoInfer<Template<No>>): Expression<Yes | No> {
  registry.children.choose = ["yes", "no"];
  registry.nodes.choose = (node: { condition: Rule; yes: unknown; no: unknown }, compile) => {
    const [test, then, otherwise] = [compileRule(node.condition), compile(node.yes), compile(node.no)];
    return scope => test(scope) ? then(scope) : otherwise(scope);
  };
  return expression({ kind: "choose", condition, yes, no });
}

function frozen(value: unknown, ancestors: ReadonlySet<unknown> = new Set()): unknown {
  if (typeof value === "function" || typeof value === "symbol") throw new Error("Model expressions cannot contain callbacks or symbols");
  if (typeof value !== "object" || value === null || isTerm(value)) return value;
  if (value instanceof Date) return new Date(value.getTime());
  if (ancestors.has(value)) throw new Error("Model expressions cannot contain cycles");
  const parents = new Set(ancestors).add(value);
  const node = nodeOf(value);
  if (node !== undefined) {
    const copy = { ...node };
    for (const key of registry.children[node.kind] ?? []) copy[key] = frozen(node[key], parents);
    return expression(copy);
  }
  if (Array.isArray(value)) return Object.freeze(value.map(item => frozen(item, parents)));
  if (Object.getPrototypeOf(value) !== Object.prototype) return value;
  return Object.freeze(Object.fromEntries(Object.entries(value).map(([key, item]) => [key, frozen(item, parents)])));
}

function compile(template: unknown): (scope: unknown) => unknown {
  if (isTerm(template)) return reader(template);
  const node = nodeOf(template);
  if (node !== undefined) {
    const build = registry.nodes[node.kind];
    if (build === undefined) throw new Error(`No way to read ${node.kind}`);
    return build(node as never, compile);
  }
  if (Array.isArray(template)) {
    const items = template.map(compile);
    return scope => items.map(item => item(scope));
  }
  if (typeof template === "object" && template !== null && Object.getPrototypeOf(template) === Object.prototype) {
    const entries = Object.entries(template).map(([key, item]) => [key, compile(item)] as const);
    return scope => Object.fromEntries(entries.map(([key, item]) => [key, item(scope)]));
  }
  return () => template;
}

export type ModelDecision<Input, Result, Effect, Deps> = RulesDecision<Input, Result, Effect, Deps> & {
  readonly run: (scope: unknown) => Execution<Result, Effect>;
};

export function model<Input, Result, Effect, Deps = unknown>(
  id: string,
  build: (input: Terms<NoInfer<Input>>, deps: Terms<NoInfer<Deps>>) => Template<Execution<NoInfer<Result>, NoInfer<Effect>>>,
): ModelDecision<Input, Result, Effect, Deps> {
  const template = frozen(build(term() as never, term([DEPS]) as never));
  return Object.freeze({
    kind: "rules",
    id,
    expression: template,
    runs: template,
    get guards() {
      return declarationChecks.guards?.(template) ?? [];
    },
    otherwise: () => {
      throw new Error("Expression models are interpreted");
    },
    run: compile(template),
  }) as unknown as ModelDecision<Input, Result, Effect, Deps>;
}

export { TERM };
