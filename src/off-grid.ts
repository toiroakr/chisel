import type { Decimal } from "decimal.js";
import type { ElementLabels, Operator, Rule, Term } from "./rule.js";
import { counts, describeRule, isDecimal, isTerm, positionData, positionOf, termData } from "./rule.js";
import { schemaAtPath } from "./schema.js";
import type { AnySchema, ArraySchema, DecimalSchema, OptionalSchema } from "./schema.js";
import { decimalLabel } from "./schema.js";

// An equality between a decimal and a value with more digits than it keeps
// settles without a row, so it is written by mistake.
export function holdsNoDecimal(schema: AnySchema, operator: Operator, bound: unknown): boolean {
  const { scale } = schema as DecimalSchema;
  return schema.kind === "decimal" && scale !== undefined && offGrid(scale, operator, bound);
}

function offGrid(scale: number, operator: Operator, bound: unknown): boolean {
  return (operator === "==" || operator === "!=") && isDecimal(bound) && bound.decimalPlaces() > scale;
}

// Says where a rule compares a decimal with such a value, reading each term's
// schema through `resolve` and an element of `all`/`any` through its array.
export function offGridEquality(
  rule: Rule,
  resolve: (path: readonly string[]) => AnySchema | undefined,
  label: string,
  labels: ElementLabels = {},
): string | undefined {
  switch (rule.kind) {
    case "and":
    case "or":
      return rule.rules.map(part => offGridEquality(part, resolve, label, labels)).find(Boolean);
    case "not":
      return offGridEquality(rule.rule, resolve, label, labels);
    case "all":
    case "any": {
      const of = positionOf(rule.of).path;
      const collection = resolve(of);
      const element = collection?.kind === "array" ? (collection as ArraySchema<unknown>).element : undefined;
      const inner = (path: readonly string[]) =>
        path[0] === rule.element ? (element === undefined ? undefined : schemaAtPath(element, path.slice(1))) : resolve(path);
      return offGridEquality(rule.each, inner, label, { ...labels, [rule.element]: `${nameOf(of, label, labels)}[]` });
    }
    // An array of decimals of a scale never includes a value off their grid.
    case "relation": {
      const subject = rule.relation === "includes" && !isTerm(rule.other) ? positionData(rule.subject) : undefined;
      if (subject === undefined || subject.measure !== "value") return undefined;
      const collection = resolve(subject.path);
      const held = collection?.kind === "array" ? (collection as ArraySchema<unknown>).element : undefined;
      let element = held;
      while (element?.kind === "optional") element = (element as OptionalSchema<unknown>).schema;
      return element !== undefined && holdsNoDecimal(element, "==", rule.other)
        ? `compares ${nameOf(subject.path, label, labels)}[] with ${String(rule.other)}, which no ${decimalLabel(element as DecimalSchema)} holds: ${describeRule(rule, label, labels)}`
        : undefined;
    }
    case "compare": {
      const [term, bound] = isTerm(rule.left) ? [rule.left, rule.right] : [rule.right, rule.left];
      if (isTerm(term) && !isTerm(bound) && positionData(term as Term<unknown>) === undefined) {
        return offGridExpression(rule, term as Term<unknown>, bound, resolve, label, labels);
      }
      const position = isTerm(term) && !isTerm(bound) ? positionData(term as Term<unknown>) : undefined;
      if (position === undefined || position.measure !== "value") {
        return undefined;
      }
      const { path } = position;
      const schema = resolve(path);
      return schema !== undefined && holdsNoDecimal(schema, rule.operator, bound)
        ? `compares ${nameOf(path, label, labels)} with ${String(bound)}, which no ${decimalLabel(schema as DecimalSchema)} holds: ${describeRule(rule, label, labels)}`
        : undefined;
    }
  }
}

// An expression of integers and decimals takes only values on the grid of its
// finest decimal, shifted by its constant.
function offGridExpression(
  rule: Rule & { readonly kind: "compare" },
  term: Term<unknown>,
  bound: unknown,
  resolve: (path: readonly string[]) => AnySchema | undefined,
  label: string,
  labels: ElementLabels,
): string | undefined {
  const data = termData(term);
  if (data.kind !== "linear" || !isDecimal(bound)) {
    return undefined;
  }
  const scales = data.parts.map(part => {
    const schema = counts(part.measure) ? undefined : resolve(part.path);
    return counts(part.measure) || schema?.kind === "integer"
      ? 0
      : schema?.kind === "decimal"
        ? (schema as DecimalSchema).scale
        : undefined;
  });
  const decimals = data.parts.filter(part => part.measure === "value" && resolve(part.path)?.kind === "decimal");
  if (decimals.length === 0 || scales.some(scale => scale === undefined)) {
    return undefined;
  }
  const scale = Math.max(...(scales as number[]));
  if (!offGrid(scale, rule.operator, bound.minus(data.constant as Decimal.Value))) {
    return undefined;
  }
  const written = describeRule(rule, label, labels);
  return `compares ${written.slice(0, written.lastIndexOf(` ${rule.operator} `))} with ${String(bound)}, which no decimal(${scale}) holds: ${written}`;
}

function nameOf(path: readonly string[], label: string, labels: ElementLabels): string {
  const [first, ...rest] = path;
  const [base, keys] = first !== undefined && labels[first] !== undefined ? [labels[first]!, rest] : [label, path];
  return [base, ...keys].filter(part => part !== "").join(".");
}

