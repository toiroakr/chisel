import { SpecificationError } from "./errors.js";
import { nodeOf } from "./model.js";

export interface Place { readonly name: string; readonly context: unknown; readonly path?: readonly string[] }

// Keyed by `Symbol.for` on the global object, not a module constant: the CLI loads a spec file in another module graph, whose copy of this
// file must read the names the machine's own copy wrote.
const REGISTRY = Symbol.for("@toiroakr/chisel/mutation-sites");
const places = (): WeakMap<object, Place> => ((globalThis as Record<symbol, unknown>)[REGISTRY] ??= new WeakMap()) as WeakMap<object, Place>;

// What `replaced` and `sitesOf` compare by: the node under an expression, the object itself for a record or a rule.
export const siteKey = (value: unknown): object | undefined => nodeOf(value) ?? (typeof value === "object" && value !== null ? value : undefined);

// Names a place of a machine so that a mutant written by hand can replace it (`checkMachine(specification, { mutants })`). The machine is the same
// with or without the name: the template comes back as it went in, and only the name is kept beside it. Several places may carry one name (a place
// written in a loop): a mutant replaces each of them, and `context` is what that place hands the replacement when it is a function, since the
// terms it was built from (`before` and `after` of the step) are not in reach of the code that writes the mutant.
export function mutationSite<T>(name: string, template: T, context?: unknown): T {
  const key = siteKey(template);
  if (key === undefined) throw new SpecificationError(`A mutation site wraps an expression or a record, not ${String(template)}`);
  const register = (value: unknown, place: Place) => {
    const at = siteKey(value);
    if (at === undefined) return;
    const known = places().get(at);
    if (known !== undefined && known.name !== name) throw new SpecificationError(`Mutation site ${name} wraps what mutation site ${known.name} already wraps`);
    if (known !== undefined && known.context !== place.context) throw new SpecificationError(`Mutation site ${name} wraps what it already wraps with another context`);
    places().set(at, place);
  };
  register(template, { name, context });
  // A combinator that chooses between records (`ite`, `select`) takes them apart and chooses leaf by leaf, so the record itself is not in the machine any more: each
  // leaf is named too, by its path, and a replacement that is a record gives each leaf its own. A leaf that is a constant has no identity to name and stays as written.
  const leaves = (value: unknown, path: readonly string[]) => {
    if (!isRecord(value)) return;
    for (const [field, leaf] of Object.entries(value)) {
      register(leaf, { name, context, path: [...path, field] });
      leaves(leaf, [...path, field]);
    }
  };
  leaves(template, []);
  return template;
}

const isRecord = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null && nodeOf(value) === undefined && !("kind" in value) && !Array.isArray(value) && Object.getPrototypeOf(value) === Object.prototype;

export const siteOf = (value: unknown): Place | undefined => {
  const key = siteKey(value);
  return key === undefined ? undefined : places().get(key);
};
