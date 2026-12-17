import { SpecificationError } from "./errors.js";
import { carrySitesWith, nodeOf } from "./model.js";
import { isTerm } from "./rule.js";

// `paths` are the fields of the named record that hold this very object (`undefined`: the named value itself); a leaf held in two fields has two.
export interface Place { readonly name: string; readonly context: unknown; readonly paths: readonly (readonly string[] | undefined)[] }

// Keyed by `Symbol.for` on the global object, not a module constant: the CLI loads a spec file in another module graph, whose copy of this
// file must read the names the machine's own copy wrote.
const REGISTRY = Symbol.for("@toiroakr/chisel/mutation-sites");
const places = (): WeakMap<object, Place> => ((globalThis as Record<symbol, unknown>)[REGISTRY] ??= new WeakMap()) as WeakMap<object, Place>;

const RULE_KINDS = new Set(["compare", "and", "or", "not", "all", "any", "relation"]);
export const isRuleLike = (value: unknown): boolean =>
  typeof value === "object" && value !== null && !isTerm(value) && nodeOf(value) === undefined && RULE_KINDS.has((value as { kind?: string }).kind ?? "");
export const isRecord = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null && !isTerm(value) && nodeOf(value) === undefined && !isRuleLike(value) && !Array.isArray(value) && Object.getPrototypeOf(value) === Object.prototype;

// What `replaced` and `sitesOf` compare by: the node under an expression, the object itself for a term, a record or a rule. A Decimal, a Temporal value or a Date is a constant:
// it has no place of its own, since the same object may stand anywhere in the machine.
export const siteKey = (value: unknown): object | undefined => nodeOf(value) ?? (isTerm(value) || isRuleLike(value) || isRecord(value) ? value as object : undefined);

// Names a place of a machine so that a mutant written by hand can replace it (`checkMachine(specification, { mutants })`). The machine is the same
// with or without the name: the template comes back as it went in, and only the name is kept beside it. Several places may carry one name (a place
// written in a loop): a mutant replaces each of them, and `context` is what that place hands the replacement when it is a function, since the
// terms it was built from (`before` and `after` of the step) are not in reach of the code that writes the mutant. The registry is global, so an
// object is named once: name what the machine's builder makes, not a constant shared between machines.
export function mutationSite<T>(name: string, template: T, context?: unknown): T {
  carrySitesWith(carrySite);
  const key = siteKey(template);
  if (key === undefined) throw new SpecificationError(`A mutation site wraps an expression, a record or a rule, not ${String(template)}`);
  const register = (value: unknown, path: readonly string[] | undefined) => {
    const at = siteKey(value);
    if (at === undefined) return;
    const known = places().get(at);
    if (known !== undefined && known.name !== name) throw new SpecificationError(`Mutation site ${name} wraps what mutation site ${known.name} already wraps`);
    if (known !== undefined && known.context !== context) throw new SpecificationError(`Mutation site ${name} wraps what it already wraps with another context; name a value the machine's builder makes, not one shared between machines`);
    places().set(at, { name, context, paths: [...known?.paths ?? [], path] });
  };
  register(template, undefined);
  // A combinator that chooses between records (`ite`, `select`) takes them apart and chooses leaf by leaf, so the record itself is not in the machine any more: each
  // leaf is named too, by its path, and a replacement that is a record gives each leaf its own. A leaf that is a constant has no identity to name and stays as written.
  const leaves = (value: unknown, path: readonly string[]) => {
    if (!isRecord(value)) return;
    for (const [field, leaf] of Object.entries(value)) {
      register(leaf, [...path, field]);
      leaves(leaf, [...path, field]);
    }
  };
  leaves(template, []);
  return template;
}

export const siteOf = (value: unknown): Place | undefined => {
  const key = siteKey(value);
  return key === undefined ? undefined : places().get(key);
};

// `model()` rebuilds its template node by node to check and freeze it, so the copy of a named place is the same place under the same name.
function carrySite(from: unknown, to: unknown): void {
  const place = siteOf(from);
  const key = siteKey(to);
  if (place !== undefined && key !== undefined) places().set(key, place);
}
