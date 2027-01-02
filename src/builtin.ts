// What JavaScript itself works out of values, as one operation of a model: the length of a text, a regular expression asked of it, a remainder, a record with one entry more.
// Each calls the very method the source of a plain machine calls (`lift.ts` writes them, and nothing else does), so there is no second account of what it means that could differ.
// A backend that has the same operation writes it; to every other one it is an operation it does not read, or a name for a function nothing is known of.
import type { Expression, Operation } from "./model.js";
import { concatOf, expressionOf, nodeOf, registerEvaluator } from "./model.js";
import { hearRelations, relationHolds } from "./rule.js";

type Any = any; // eslint-disable-line @typescript-eslint/no-explicit-any
const own = (record: Any, key: string): boolean => Object.hasOwn(record as object, key);
// A list of unlike values as an element of a list a model holds: an object with a field for each place, by a name no source gives one.
export const PLACE = "#place";
// An entry of a record as a list of them is walked: what `Object.entries` answers as a pair, with its two places as fields.
const pairs = (record: Any): Record<string, unknown>[] => Object.entries(record as object).map(([key, value]) => ({ [`${PLACE}0`]: key, [`${PLACE}1`]: value as unknown }));
const from = (entries: readonly Any[]): object => Object.fromEntries(entries.map(entry => (Array.isArray(entry) ? [entry[0], entry[1]] : [entry[`${PLACE}0`], entry[`${PLACE}1`]]) as [string, unknown]));
// Made anew each time, so none is left at the place an earlier match ended.
const pattern = (source: string, flags: string): RegExp => new RegExp(source, flags);

const BUILTINS: Readonly<Record<string, (...args: Any[]) => unknown>> = {
  // Two texts as `===` and `<` read them: unit by unit, where a rule compares them in NFC by their characters.
  "text ===": (a, b) => a === b, "text <": (a, b) => a < b, "text <=": (a, b) => a <= b, "text +": (a, b) => a + b,
  ...Object.fromEntries(["charAt", "slice", "substring", "indexOf", "lastIndexOf", "localeCompare", "includes", "startsWith", "endsWith", "toLowerCase", "toUpperCase", "trim", "trimStart", "trimEnd", "padStart", "padEnd", "repeat", "normalize", "split", "replace", "replaceAll"]
    .map(name => [`text ${name}`, (text: Any, ...args: Any[]) => text[name](...args)])),
  "text length": text => text.length,
  "text test": (text, source, flags) => pattern(source, flags).test(text),
  "text split by": (text, source, flags) => text.split(pattern(source, flags)),
  "text search": (text, source, flags) => text.search(pattern(source, flags)),
  "text replace by": (text, source, flags, by) => text.replace(pattern(source, flags), by),
  "text replaceAll by": (text, source, flags, by) => text.replaceAll(pattern(source, flags), by),
  String: value => String(value), toFixed: (value, places) => value.toFixed(places),
  "/": (a, b) => a / b, "%": (a, b) => a % b, "**": (a, b) => a ** b,
  ...Object.fromEntries(["floor", "ceil", "round", "trunc"].map(name => [`Math.${name}`, (value: Any) => (Math as Any)[name](value)])),
  isInteger: value => Number.isInteger(value), toNumber: value => value.toNumber(),
  property: (value, name) => value[name], getTime: value => value.getTime(),
  get: (record, key) => record[key], put: (record, key, value) => ({ ...record, [key]: value }), without: (record, key) => { const { [key]: _gone, ...rest } = record; return rest; },
  spread: (first, second) => ({ ...first, ...second }), keys: record => Object.keys(record as object), values: record => Object.values(record as object), entries: pairs, fromEntries: from,
  size: record => Object.keys(record as object).length,
};
export const isBuiltin = (name: string): boolean => own(BUILTINS, name);
export const runBuiltin = (name: string, args: readonly unknown[]): unknown => BUILTINS[name]!(...args);

// What a run asks of each of these, told to whoever listens while it runs (`hearing`).
export type Heard = (name: string, args: readonly unknown[], other: unknown, answer: unknown) => void;
let heard: Heard | undefined;
// Two texts put together by `concat`, and a relation asked of a text, are told too.
export function hearing<T>(listener: Heard, run: () => T): T {
  const before = heard;
  heard = listener;
  hearRelations((relation, subject, other) => { const answer = relationHolds(relation, subject, other); listener(relation, [subject, other], undefined, answer); return answer; });
  registerEvaluator("concat", ((node: Operation, left: unknown, right: unknown) => { const answer = concatOf(node, left, right); listener("concat", [left, right], undefined, answer); return answer; }) as never);
  try { return run(); } finally { heard = before; hearRelations(); registerEvaluator("concat", concatOf as never); }
}
// A node of these read back: the name, the arguments and what stands for an answer where there is none.
export function builtinOf(value: unknown): { readonly name: string; readonly args: readonly unknown[]; readonly other: unknown } | undefined {
  const node = nodeOf(value);
  return node?.kind === "operation" && node.operator === "builtin" ? { name: node.right as string, args: node.left as readonly unknown[], other: node.other } : undefined;
}
// A whole number JavaScript works out of two: what `%` leaves, or their quotient rounded to a whole number. Of two whole numbers held exactly (below 2^53) the quotient is rounded to a double that lies
// on the same side of every whole number as the quotient does: it is at least 1/b away from one it is not, and the double is nearer to it than a/b * 2^-53. `Math.round` turns at halves, 1/(2b) away, so it asks a/b * 2^-53 < 1/(2b), which is a < 2^52.
export interface Divided { readonly way: "%" | "floor" | "ceil" | "trunc" | "round"; readonly left: unknown; readonly right: unknown; readonly other: unknown }
export function dividedOf(value: unknown): Divided | undefined {
  const node = builtinOf(value);
  if (node?.name === "%") return { way: "%", left: node.args[0], right: node.args[1], other: node.other };
  const inner = node?.name.startsWith("Math.") ? builtinOf(node.args[0]) : undefined;
  return inner?.name === "/" ? { way: node!.name.slice(5) as Divided["way"], left: inner.args[0], right: inner.args[1], other: inner.other } : undefined;
}
// What each answers, by the kind of it; undefined for a list, a record, or a number that need not be whole.
export const answersOf = (name: string): "text" | "number" | "truth" | undefined => ["text ===", "text <", "text <=", "text test", "text includes", "text startsWith", "text endsWith", "isInteger"].includes(name) ? "truth"
  : ["text length", "text indexOf", "text lastIndexOf", "text search", "text localeCompare", "%"].includes(name) ? "number" : name.startsWith("text ") && !name.startsWith("text split") || name === "String" || name === "toFixed" ? "text" : undefined;

// `other`: what stands for an answer where there is none to work out. It is worked out ahead of the place that reads it, so an optional field may be missing, or a divisor nought,
// where the source asks nothing: nothing there reads the answer either.
function answered(name: string, values: readonly unknown[], settled: unknown): unknown {
  const answer = runBuiltin(name, values);
  if (typeof answer !== "number" || Number.isFinite(answer)) return answer;
  if (settled !== undefined && (name === "/" || name === "%") && values[1] === 0) return settled;
  throw new Error("Arithmetic result is outside the exact number range");
}
export function builtin<T>(name: string, args: readonly unknown[], other?: T): Expression<T> {
  if (!isBuiltin(name)) throw new Error(`No built-in named ${name}`);
  registerEvaluator("builtin", ((node: Operation, left: unknown, right: unknown) => {
    const values = left as readonly unknown[], settled = node.other === undefined ? undefined : node.other as unknown;
    const answer = settled !== undefined && values.some(value => value === undefined) ? settled : answered(right as string, values, settled);
    heard?.(right as string, values, settled, answer);
    return answer;
  }) as never);
  return expressionOf({ kind: "operation", operator: "builtin", left: args, right: name, ...other === undefined ? {} : { other } } as never);
}
