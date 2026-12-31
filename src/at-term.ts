// A term that picks an element of a list by a value of the state, `state.steps.$at(state.i).done`. It lives apart from rule.ts so that a bundle that never indexes a list leaves it out; importing this module registers it.
import { OPERATORS, atHooks, movedTerm, pathsOf, comparedTo, describeTerm, isTerm, measured, partsOfMeasure, readLinear, walked, measureOf, readOperand, positionTerm, rootTerm, spreadTraps, termData } from "./rule.js";
import { PICKED } from "./spread.js";
import type { Spread } from "./spread.js";
import type { AtTermData, Term } from "./rule.js";

const TERM = Symbol.for("chisel.term");
const operatorMessage = "A list is indexed by a term with $at(index), not with the index operator";

// The element a value of the state picks out of a list, read as a constant index reads: absent outside the list or where the index is no whole number.
function read(data: AtTermData, value: unknown): unknown {
  const list = walked(data.list, value);
  const at = data.index.kind === "linear" ? readLinear(data.index, value) : readOperand(positionTerm(data.index.path, data.index.measure), value);
  if (!Array.isArray(list) || typeof at !== "number" || !Number.isInteger(at) || at < 0 || at >= list.length) return undefined;
  const found = walked(data.rest, list[at]);
  return found === undefined ? found : measured(found, data.measure);
}

// What the term reads of the element: a field, a length, a transform and a comparison, as a position does.
function term(data: AtTermData, spread?: Spread): Term<unknown> {
  const self: Term<unknown> = new Proxy({} as Term<unknown>, {
    get: (_target, key) => {
      if (key === TERM) return data;
      if (key === Symbol.toPrimitive) return atHooks.primitive;
      if (typeof key !== "string") return undefined;
      if (!key.startsWith("$")) return term({ ...data, rest: [...data.rest, key], measure: "value" }, spread);
      const name = key.slice(1);
      const operator = Object.hasOwn(OPERATORS, name) ? OPERATORS[name] : undefined;
      if (operator !== undefined) return (other: unknown) => comparedTo(operator, self, other);
      switch (name) {
        case "length":
          return () => term({ ...data, measure: measureOf(partsOfMeasure(data.measure).transforms, "length") });
        case "trim":
        case "lowercase":
        case "uppercase":
          return () => term({ ...data, measure: measureOf([...partsOfMeasure(data.measure).transforms, name], "value") });
        default:
          return () => { throw new Error(`${describeTerm(self)} is an element picked by an index, which has no $${name}`); };
      }
    },
    has: (_target, key) => key === TERM,
    ...spread === undefined ? {} : spreadTraps(key => (self as unknown as Record<string, unknown>)[key], () => spread([...data.list.slice(1), PICKED, ...data.rest])),
  });
  return self;
}

function describeAt(data: AtTermData, describe: (term: Term<unknown>) => string): string {
  const picked = [`${describe(positionTerm(data.list, "value"))}[${describe(movedTerm(data.index, key => key))}]`, ...data.rest].join(".");
  return data.measure === "value" ? picked : `${data.measure}(${picked})`;
}

const pick = (path: readonly string[], measure: string, index: unknown, spread?: Spread): Term<unknown> => {
  if (measure !== "value") throw new Error("$at picks an element of a list, not of what a transform reads");
  if (!isTerm(index)) return spread === undefined ? positionTerm([...path, String(index)], "value") : rootTerm(path[0]!, spread, [...path.slice(1), String(index)]);
  const where = termData(index);
  if (where.kind === "at") throw new Error(`${describeTerm(index)} is an element picked by an index, and cannot itself be an index`);
  return term({ kind: "at", list: path, index: where, rest: [], measure: "value" }, spread);
};

// Called by machine(), the one place a term picking an element is built, so a bundle that never builds a machine leaves all of this out.
export function registerAt(): void {
  atHooks.read = read;
  atHooks.term = term;
  atHooks.primitive = () => { throw new Error(operatorMessage); };
  atHooks.pick = pick;
  atHooks.paths = data => [data.list, ...pathsOf(data.index)];
  atHooks.moved = (data, move) => term({ ...data, list: move(data.list), index: termData(movedTerm(data.index, move)) as AtTermData["index"] });
  atHooks.describe = describeAt;
}
