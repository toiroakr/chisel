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
  registry.nodes.choose = (node: { condition: Rule; yes: unknown; no: unknown }, compile) => {
    const [test, then, otherwise] = [compileRule(node.condition), compile(node.yes), compile(node.no)];
    return scope => test(scope) ? then(scope) : otherwise(scope);
  };
  return expression({ kind: "choose", condition, yes, no });
}

function compile(template: unknown): (scope: unknown) => unknown {
  if (typeof template !== "object" || template === null) return () => template;
  if (isTerm(template)) return reader(template);
  if (template instanceof Date) {
    const copy = new Date(template.getTime());
    return () => copy;
  }
  const below = (child: unknown) => compile(child);
  const node = nodeOf(template);
  if (node !== undefined) {
    const build = registry.nodes[node.kind];
    if (build === undefined) throw new Error(`No way to read ${node.kind}`);
    return build(node as never, below);
  }
  if (Array.isArray(template)) {
    const items = Object.freeze(template).map(below);
    return scope => items.map(item => item(scope));
  }
  if (Object.getPrototypeOf(template) !== Object.prototype) return () => template;
  const entries = Object.entries(Object.freeze(template)).map(([key, item]) => [key, below(item)] as const);
  return scope => Object.fromEntries(entries.map(([key, item]) => [key, item(scope)]));
}

export type ModelDecision<Input, Result, Effect, Deps> = RulesDecision<Input, Result, Effect, Deps> & {
  readonly run: (scope: unknown) => Execution<Result, Effect>;
};

export function model<Input, Result, Effect, Deps = unknown>(
  id: string,
  build: (input: Terms<NoInfer<Input>>, deps: Terms<NoInfer<Deps>>) => Template<Execution<NoInfer<Result>, NoInfer<Effect>>>,
): ModelDecision<Input, Result, Effect, Deps> {
  const template = build(term() as never, term([DEPS]) as never);
  declarationChecks.template?.(template);
  const run = compile(template);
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
    run,
  }) as unknown as ModelDecision<Input, Result, Effect, Deps>;
}

export { TERM };
