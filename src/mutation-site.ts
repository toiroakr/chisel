import { SpecificationError } from "./errors.js";
import { carrySitesWith, nodeOf } from "./model.js";
import { isTerm } from "./rule.js";

// `paths` are the fields of the named record that hold this very object (`undefined`: the named value itself); a leaf held in two fields has two.
export interface Place { readonly name: string; readonly context: unknown; readonly declaration?: object; readonly paths: readonly (readonly string[] | undefined)[] }

// Keyed by `Symbol.for` on the global object, not a module constant: the CLI loads a spec file in another module graph, whose copy of this
// file must read the names the machine's own copy wrote.
const REGISTRY = Symbol.for("@toiroakr/chisel/mutation-sites");
const places = (): WeakMap<object, Place> => ((globalThis as Record<symbol, unknown>)[REGISTRY] ??= new WeakMap()) as WeakMap<object, Place>;

// Keyed on the global object like the registry above: a site made in one module graph is read by a mutant made in another. A declaration is told apart from another
// only within one machine (`checkMachine`), so independent machines may each declare a site under one name.
const TOKENS = Symbol.for("@toiroakr/chisel/site-tokens");
const tokens = (): WeakMap<object, object> => ((globalThis as Record<symbol, unknown>)[TOKENS] ??= new WeakMap()) as WeakMap<object, object>;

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
  return declaredSite(name, template, context, undefined);
}

function declaredSite<T>(name: string, template: T, context: unknown, declaration: object | undefined): T {
  carrySitesWith(carrySite);
  const key = siteKey(template);
  if (key === undefined) throw new SpecificationError(`A mutation site wraps an expression, a record or a rule, not ${String(template)}`);
  const register = (value: unknown, path: readonly string[] | undefined) => {
    const at = siteKey(value);
    if (at === undefined) return;
    const known = places().get(at);
    if (known !== undefined && known.name !== name) throw new SpecificationError(`Mutation site ${name} wraps what mutation site ${known.name} already wraps`);
    if (known !== undefined && known.context !== context) throw new SpecificationError(`Mutation site ${name} wraps what it already wraps with another context; name a value the machine's builder makes, not one shared between machines`);
    if (known !== undefined && known.declaration !== declaration) throw new SpecificationError(`Mutation site ${name} wraps what another declaration of ${name} already wraps`);
    places().set(at, { name, context, ...declaration === undefined ? {} : { declaration }, paths: [...known?.paths ?? [], path] });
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

// What `site` returns: `mutationSite` under a name fixed once, whose `context` is typed. A site that declares no context takes none.
export interface Site<Context> {
  <T>(template: T, ...context: undefined extends Context ? [Context?] : [Context]): T;
  readonly siteName: string;
}

// Declares a site once, with the type of the context its places hand a replacement, and is used on both sides: in the machine (`scriptSite(value, { before, after })`) and in
// the mutant (`mutant(scriptSite, ({ before, after }) => …)`), so the mutant's argument is typed by the declaration instead of an interface written beside each mutant.
export function site<Context = undefined>(name: string): Site<Context> {
  const declaration = {};
  const place = (template: unknown, context?: unknown) => declaredSite(name, template, context, declaration);
  const made = Object.assign(place, { siteName: name }) as unknown as Site<Context>;
  tokens().set(made, declaration);
  return made;
}

// The declarations a replacement was made for (a set: one replacement may be shared by several sites), so `checkMachine` can refuse one made only for another declaration of
// the same name. Keyed by the replacement, which is an object or a function.
const madeFor = (): WeakMap<object, Set<object>> => ((globalThis as Record<symbol, unknown>)[Symbol.for("@toiroakr/chisel/mutant-tokens")] ??= new WeakMap()) as WeakMap<object, Set<object>>;
export const declarationsOfReplacement = (replacement: unknown): ReadonlySet<object> | undefined =>
  typeof replacement === "object" && replacement !== null || typeof replacement === "function" ? madeFor().get(replacement as object) : undefined;

// One entry of a mutant (`checkMachine(specification, { mutants: { "script after commit": mutant(scriptSite, …) } })`): `replacement` for the places of the site, a function
// of their context or the value itself. Spread several to replace several sites in one mutant. The context is typed by the site alone (`NoInfer`), so a callback annotated
// with a narrower type than the site hands out is refused.
export function mutant<Context>(from: Site<Context>, replacement: (context: NoInfer<Context>) => unknown): Readonly<Record<string, unknown>>;
export function mutant<Replacement extends object>(from: Site<never>, replacement: Replacement extends (...args: never[]) => unknown ? never : Replacement): Readonly<Record<string, unknown>>;
export function mutant(from: Site<never>, replacement: unknown): Readonly<Record<string, unknown>> {
  const declaration = tokens().get(from);
  if (declaration === undefined) throw new SpecificationError(`mutant takes a site made with site(), not ${String(from)}`);
  if (typeof replacement === "object" && replacement !== null || typeof replacement === "function") {
    const known = madeFor().get(replacement as object) ?? new Set<object>();
    madeFor().set(replacement as object, known.add(declaration));
  }
  return { [from.siteName]: replacement };
}

// `model()` rebuilds its template node by node to check and freeze it, so the copy of a named place is the same place under the same name.
function carrySite(from: unknown, to: unknown): void {
  const place = siteOf(from);
  const key = siteKey(to);
  if (place !== undefined && key !== undefined) places().set(key, place);
}
