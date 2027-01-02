import { placeholderForOf, placeholderOf } from "./placeholders.js";
import { Rational, isRational, INT64_MIN, INT64_MAX, decimalOf, fractionOf, isOutOfRoom } from "./exact.js";
import { Decimal } from "./decimal-js.js";
import { digitsOf } from "./tla-decimal.js";
import { deepEqual } from "./equal.js";
import type { AnySchema, AnyVariantsSchema, ArraySchema, Schema, EnumSchema, LiteralSchema, ObjectSchema, ObjectShape, OptionalSchema, RecordSchema, DecimalSchema } from "./schema.js";
import { bordersOf } from "./border.js";
import { carrierOf } from "./partition.js";
import type { Measure, Rule } from "./rule.js";
import { conjuncts, isDecimal, isTerm, positionData, termData, counts } from "./rule.js";

export interface Domain {
  readonly values: readonly unknown[];
  readonly exhaustive: boolean;
}

const hasNegativeZero = (value: unknown): boolean => Object.is(value, -0) ||
  (Array.isArray(value) ? value.some(hasNegativeZero) :
    typeof value === "object" && value !== null && Object.getPrototypeOf(value) === Object.prototype && Object.values(value).some(hasNegativeZero));

// What the rules write as values, read by the domain and the placeholders.
export { constantsOf } from "./rule.js";
import { constantsOf } from "./rule.js";
import { taggedFields } from "./single-input.js";
import { SpecificationError } from "./errors.js";

// The values a rule names where it says that the whole value is one of them (`v == a or v == b`).
function valuesNamed(rule: Rule): readonly unknown[] | undefined {
  if (rule.kind === "or") {
    const each = rule.rules.map(valuesNamed);
    return each.length > 0 && each.every(values => values !== undefined) ? each.flat() : undefined;
  }
  if (rule.kind !== "compare" || rule.operator !== "==" || !isTerm(rule.left) || isTerm(rule.right) || rule.right === undefined) return undefined;
  const at = positionData(rule.left);
  return at !== undefined && at.path.length === 0 && at.measure === "value" ? [rule.right] : undefined;
}

// Whether a comparison with the value is passed by that value alone, among those a schema of the kind holds.
function holdsAlone(kind: AnySchema["kind"], value: unknown): boolean {
  switch (kind) {
    case "integer": case "number": return typeof value === "number";
    case "string": case "enum": return typeof value === "string";
    case "boolean": return typeof value === "boolean";
    case "int64": return typeof value === "bigint";
    case "rational": return isRational(value);
    case "decimal": return isDecimal(value);
    case "jsDate": return value instanceof Date;
    case "instant": case "time": return Object.prototype.toString.call(value) === (kind === "instant" ? "[object Temporal.Instant]" : "[object Temporal.PlainTime]");
    case "object": case "variants": case "array": case "record": return typeof value === "object" && value !== null;
    default: return false;
  }
}

export function domainOf(schema: AnySchema, limit: number, constants: readonly unknown[] = [], options: { signedZero?: boolean; wholeLimit?: number } = {}): Domain {
  if (!Number.isSafeInteger(limit) || limit < 1) throw new Error("Domain limit must be a positive safe integer");
  return read(schema, new Set());

  function read(current: AnySchema, ancestors: ReadonlySet<AnySchema>): Domain {
    if (ancestors.has(current)) return { values: [], exhaustive: false };
    const parents = new Set([...ancestors, current]);
    const nested = (child: AnySchema) => read(child, parents);
    // A whole listing has separate work and storage limits. Nested domains may
    // retain a bounded margin for an enclosing refinement; exhausting it is
    // conservative (the listing is refused, never claimed exhaustive).
    const retained = options.wholeLimit === undefined ? limit : ancestors.size === 0
      ? options.wholeLimit : Math.max(options.wholeLimit, Math.min(limit, 16_384));
    const finish = (values: Iterable<unknown>, exhaustive: boolean | (() => boolean)): Domain => {
      const unique: unknown[] = [];
      const buckets = new Map<string, unknown[]>();
      let tried = 0;
      for (const value of values) {
        if (tried++ === limit) return { values: unique, exhaustive: false };
        const parsed = current.parse(value);
        if (!parsed.success || (options.signedZero === false && hasNegativeZero(parsed.value))) continue;
        const key = JSON.stringify(parsed.value, (_, value) => typeof value === "bigint" ? `${value}n` : value) ?? "undefined";
        const bucket = buckets.get(key) ?? [];
        if (bucket.some(other => deepEqual(other, parsed.value))) continue;
        if (unique.length === retained) return { values: unique, exhaustive: false };
        bucket.push(parsed.value);
        buckets.set(key, bucket);
        unique.push(parsed.value);
      }
      return { values: unique, exhaustive: typeof exhaustive === "function" ? exhaustive() : exhaustive };
    };
    // A schema held to a few values written out is listed by them, however wide what it is made of: an integer with no bound, or a product past the limit.
    const written = current.invariants.flatMap(conjuncts).map(valuesNamed).find(values => values !== undefined);
    // Only where no value but those passes the rule: a comparison takes 1 for the decimal 1, and a date for the same date of another calendar, and a schema of such a rule is read as any other. `-0` and 0 pass alike, so both are listed.
    if (written?.every(value => holdsAlone(current.kind, value))) {
      return finish(written.includes(0) ? [...written.map(value => value === 0 ? 0 : value), ...options.signedZero ? [-0] : []] : written, true);
    }
    switch (current.kind) {
      case "boolean": return finish([false, true], true);
      case "enum": return finish((current as EnumSchema<string>).values, true);
      case "literal": return finish([(current as LiteralSchema<any>).value], true);
      case "optional": {
        const child = nested((current as OptionalSchema<unknown>).schema);
        return finish([undefined, ...child.values], child.exhaustive);
      }
      case "object": {
        const fields = Object.entries((current as ObjectSchema<ObjectShape>).shape);
        const domains = fields.map(([, field]) => nested(field));
        const candidates = function* () {
          for (const values of productOf(domains)) yield Object.fromEntries(fields.flatMap(([key], index) => values[index] === undefined ? [] : [[key, values[index]]]));
        };
        return finish(candidates(), domains.every(domain => domain.exhaustive));
      }
      case "variants": {
        const sum = current as AnyVariantsSchema;
        let exhaustive = true;
        const candidates = function* () {
          for (const tag of sum.variantTags) {
            const child = nested(sum.variants[tag]!);
            exhaustive &&= child.exhaustive;
            for (const value of child.values) yield taggedFields(sum.discriminant, tag, value as object);
          }
        };
        return finish(candidates(), () => exhaustive);
      }
      case "array": {
        const bounds = integralBounds(current, "length");
        // An array held to length zero has one value regardless of whether its
        // element schema itself can be listed.
        if (bounds.upper === 0) return finish([[]], true);
        const child = nested((current as ArraySchema<unknown>).element);
        if (child.values.length === 0) return finish(bounds.lower === 0 ? [[]] : [], child.exhaustive);
        const lengths = [...new Set([bounds.lower, 0, 1, 2, ...constants.filter((value): value is number => typeof value === "number" && Number.isSafeInteger(value) && value >= 0), ...(bounds.upper === undefined ? [] : [bounds.upper])])].filter(length => length >= 0 && length <= limit);
        const exhaustive = child.exhaustive && bounds.upper !== undefined && bounds.upper <= limit;
        const sizes = function* () {
          if (exhaustive) {
            for (let size = bounds.lower; size <= bounds.upper!; size++) yield size;
          } else yield* lengths;
        };
        const candidates = function* () {
          for (const size of sizes()) yield* productOf(Array.from({ length: size }, () => child));
        };
        return finish(candidates(), exhaustive);
      }
      case "record": {
        const bounds = integralBounds(current, "length");
        // A record held to no entry is the empty record alone, however many keys were written.
        if (bounds.upper === 0) return finish([{}], true);
        if (options.wholeLimit !== undefined) return { values: [], exhaustive: false };
        const child = nested((current as RecordSchema<unknown>).value);
        // The keys the rules write ($hasKey) are tried as keys, as `key` is.
        const keys = [...new Set(["key", ...[...constants, ...constantsOf(current.invariants)].filter((value): value is string => typeof value === "string")])];
        const first = child.values[0];
        // A record held to at least n and at most m entries needs as many keys as the longer of them asks, which the rules may not write.
        for (let index = 2; keys.length < Math.min(Math.max(bounds.lower, bounds.upper ?? 0), limit); index++) if (!keys.includes(`key${index}`)) keys.push(`key${index}`);
        const values: unknown[] = [{}];
        // An optional's first value is undefined, a value of its own: only a child with none leaves no record to make.
        if (child.values.length > 0) {
          // The first value of each key and the records the length bounds ask for come first, within the limit, so that the many singletons made of the other values never crowd them out.
          for (const key of keys) values.push({ [key]: first });
          for (const size of new Set([bounds.lower, bounds.upper, keys.length])) {
            if (size !== undefined && size >= 1 && size <= keys.length) values.push(Object.fromEntries(keys.slice(0, size).map(key => [key, first])));
          }
          other: for (const value of child.values.slice(1)) for (const key of keys) {
            if (values.length >= limit) break other;
            values.push({ [key]: value });
          }
        }
        return finish(values, false);
      }
    }
    const local = [...constants, ...constantsOf(current.invariants)];
    const values: unknown[] = [];
    try { values.push(placeholderOf(current)); } catch {}
    const prefix = values.length;
    let finite: Iterable<unknown> = [];
    let exhaustive = false;
    if (current.kind === "integer") {
      const bounds = integralBounds(current, "value");
      if (bounds.upper !== undefined && bounds.lower > -Infinity && bounds.upper - bounds.lower < limit) {
        finite = (function* () {
          for (let index = 0; index < bounds.upper! - bounds.lower + 1; index++) yield bounds.lower + index;
          // Checking consumers observe Object.is when comparing writes.
          if (options.signedZero && bounds.lower <= 0 && bounds.upper! >= 0) yield -0;
        })();
        exhaustive = true;
      }
    }
    if (current.kind === "int64") {
      let lower = INT64_MIN, upper = INT64_MAX;
      for (const rule of current.invariants.flatMap(conjuncts)) {
        if (rule.kind !== "compare" || !isTerm(rule.left) || typeof rule.right !== "bigint") continue;
        const at = positionData(rule.left);
        if (!at || at.path.length || at.measure !== "value") continue;
        const bound = rule.right;
        if ([">=", ">", "=="].includes(rule.operator)) { const next = bound + (rule.operator === ">" ? 1n : 0n); if (next > lower) lower = next; }
        if (["<=", "<", "=="].includes(rule.operator)) { const next = bound - (rule.operator === "<" ? 1n : 0n); if (next < upper) upper = next; }
      }
      if (upper - lower < BigInt(limit)) {
        finite = (function* () { for (let value = lower; value <= upper; value++) yield value; })();
        exhaustive = true;
      }
      values.push(-2n, -1n, 0n, 1n, 2n);
      for (const value of local) if (typeof value === "bigint") values.push(value, value - 1n, value + 1n);
    } else if (current.kind === "rational") {
      values.push(new Rational(-1n), new Rational(0n), new Rational(1n));
      for (const value of local) if (isRational(value)) values.push(value, value.plus(new Rational(1n)), value.minus(new Rational(1n)));
    } else if (current.kind === "integer" || current.kind === "number") {
      values.push(-2, -1, 0, 1, 2);
      // Checking consumers distinguish the two IEEE zeroes. Add the negative
      // representative before refinements and products so nested numbers keep it too.
      if (options.signedZero) values.push(-0);
      for (const value of local) if (typeof value === "number" && Number.isFinite(value)) values.push(value, value - 1, value + 1, value / 2);
    } else if (current.kind === "jsDate") {
      // Two dates read by one rule (a value read twice, a time against a deadline) need every order they can stand in, so each point comes with its neighbours a millisecond and a day either side; the product over the fields then holds before, equal and after.
      const written = local.filter((value): value is Date => value instanceof Date && !Number.isNaN(value.getTime()));
      for (const date of [...(values.filter((value): value is Date => value instanceof Date)), ...written]) {
        for (const offset of [0, -1, 1, -86_400_000, 86_400_000]) values.push(new Date(date.getTime() + offset));
      }
    } else if (current.kind === "string") {
      values.push("", "a", "😀", ...local.filter(value => typeof value === "string"));
      for (const value of local) if (typeof value === "number" && Number.isSafeInteger(value) && value >= 0 && value < limit) values.push("_".repeat(value), "_".repeat(Math.max(0, value - 1)), "_".repeat(value + 1));
      exhaustive = integralBounds(current, "length").upper === 0;
    } else if (current.kind === "decimal") {
      const { scale } = current as DecimalSchema;
      // A decimal of a scale between two bounds is a finite grid: every point of it, when there are few enough.
      const grid = scale === undefined ? undefined : decimalGrid(current, scale, limit);
      if (grid !== undefined) { finite = grid; exhaustive = true; }
      values.push(new Decimal(0), new Decimal(1), new Decimal(-1));
      // Neighbours worked out exactly, as decimal.js rounds a sum to 20 digits.
      for (const value of local) if ((Decimal.isDecimal(value) && value.isFinite()) || (typeof value === "number" && Number.isFinite(value))) {
        values.push(new Decimal(value));
        // A constant past the digits exact arithmetic has room for gives no neighbours.
        try {
          const exact = fractionOf(new Decimal(value));
          const step = scale === undefined ? new Rational(1n, 10n ** BigInt(Math.max(1, new Decimal(value).decimalPlaces() + 1))) : new Rational(1n, 10n ** BigInt(scale));
          values.push(decimalOf(exact.plus(step)), decimalOf(exact.minus(step)));
        } catch (error) {
          if (!isOutOfRoom(error)) throw error;
        }
      }
    }
    for (const border of bordersOf(current.invariants.flatMap(conjuncts), measure => carrierOf(current, measure))) {
      for (const point of border.points) if (point.witness !== undefined) {
        values.push(counts(border.measure) && current.kind === "string" && typeof point.witness === "number" && point.witness >= 0 && point.witness <= limit ? "_".repeat(point.witness) : point.witness);
      }
    }
    return finish((function* () {
      yield* values.slice(0, prefix);
      yield* finite;
      yield* values.slice(prefix);
    })(), exhaustive);
  }
}

// The values of `decimal(scale)` that its bounds leave, counted in units of 10^-scale, when the bounds close it and there are fewer than `limit`.
function decimalGrid(schema: AnySchema, scale: number, limit: number): Iterable<Decimal> | undefined {
  let lower: bigint | undefined, upper: bigint | undefined;
  const floorDiv = (a: bigint, b: bigint): bigint => a / b - (a % b !== 0n && (a < 0n) !== (b < 0n) ? 1n : 0n);
  for (const rule of schema.invariants.flatMap(conjuncts)) {
    if (rule.kind !== "compare" || !isTerm(rule.left)) continue;
    const at = positionData(rule.left);
    const bound = digitsOf(rule.right);
    if (!at || at.path.length || at.measure !== "value" || bound === undefined) continue;
    // The bound in units, rounded to the grid: up for a lower bound and down for an upper one; exactly on it, a strict bound steps in.
    const scaled = bound.places <= scale ? bound.units * 10n ** BigInt(scale - bound.places) : undefined;
    const divisor = 10n ** BigInt(Math.max(0, bound.places - scale));
    const down = scaled ?? floorDiv(bound.units, divisor), up = scaled ?? -floorDiv(-bound.units, divisor);
    const onGrid = scaled !== undefined || bound.units % divisor === 0n;
    const [fromBelow, fromAbove] = [rule.operator === ">=" || rule.operator === ">" || rule.operator === "==", rule.operator === "<=" || rule.operator === "<" || rule.operator === "=="];
    if (fromBelow) { const next = up + (rule.operator === ">" && onGrid ? 1n : 0n); if (lower === undefined || next > lower) lower = next; }
    if (fromAbove) { const next = down - (rule.operator === "<" && onGrid ? 1n : 0n); if (upper === undefined || next < upper) upper = next; }
    if (rule.operator === "==" && !onGrid) return [];
  }
  if (lower === undefined || upper === undefined) return undefined;
  if (upper - lower >= BigInt(limit)) return undefined;
  return (function* () {
    for (let units = lower!; units <= upper!; units++) yield new Decimal(`${units}e-${scale}`);
  })();
}

// Walk the indexes like an odometer (last domain fastest). Only one
// candidate tuple is built at a time; the caller bounds work and retained values.
function* productOf(domains: readonly Domain[]): Generator<unknown[]> {
  if (domains.some(domain => domain.values.length === 0)) return;
  const at = domains.map(() => 0);
  for (;;) {
    yield domains.map((domain, index) => domain.values[at[index]!]);
    let place = domains.length - 1;
    while (place >= 0 && at[place]! + 1 === domains[place]!.values.length) at[place--] = 0;
    if (place < 0) return;
    at[place]!++;
  }
}

export function integralBounds(schema: AnySchema, measure: Measure): { lower: number; upper: number | undefined } {
  let lower = counts(measure) ? 0 : -Infinity;
  let upper = Infinity;
  for (const rule of schema.invariants.flatMap(conjuncts)) {
    if (rule.kind !== "compare" || !isTerm(rule.left) || typeof rule.right !== "number") continue;
    const term = positionData(rule.left);
    if (term === undefined || term.path.length !== 0 || term.measure !== measure) continue;
    const value = rule.right;
    if (rule.operator === ">=") lower = Math.max(lower, Math.ceil(value));
    if (rule.operator === ">") lower = Math.max(lower, Math.floor(value) + 1);
    if (rule.operator === "<=") upper = Math.min(upper, Math.floor(value));
    if (rule.operator === "<") upper = Math.min(upper, Math.ceil(value) - 1);
    if (rule.operator === "==") { lower = Math.max(lower, Math.ceil(value)); upper = Math.min(upper, Math.floor(value)); }
  }
  return { lower, upper: Number.isFinite(upper) ? upper : undefined };
}

// Every value the schema holds, or undefined where it cannot be listed whole or holds more than `limit`.
export function wholeDomain(schema: AnySchema, limit: number, options: { signedZero?: boolean } = {}): readonly unknown[] | undefined {
  if (!Number.isSafeInteger(limit) || limit < 1) throw new SpecificationError(`limit must be a positive integer, but was ${limit}`);
  // Refined finite products can require many more candidates than retained
  // values. Bound candidate work separately while streaming composite candidates
  // and stopping as soon as more than the requested distinct values are found.
  const candidateLimit = Math.min(Number.MAX_SAFE_INTEGER, Math.max(limit + 1024, Math.min(10_000_000, limit * 64 + 1024)));
  const domain = domainOf(schema, candidateLimit, [], { ...options, wholeLimit: limit });
  return domain.exhaustive && domain.values.length <= limit ? domain.values : undefined;
}

export interface ValuesOptions<Value> {
  // The values to keep. It is applied after the schema is listed, so `limit` counts the values before it.
  readonly where?: (value: Value) => boolean;
  // How many values the schema may hold before it is too many to list; 100000 when left out.
  readonly limit?: number;
  // Lists -0 beside 0 where a number takes it, as `compareWith` tries it.
  readonly negativeZero?: boolean;
}

// Every value a finite schema holds, in the order the checks list a machine's commands and starts. A schema that cannot be listed whole is refused, never sampled.
export function valuesOf<Value>(schema: Schema<Value>, options: ValuesOptions<Value> = {}): Value[] {
  if (typeof (schema as { parse?: unknown } | null | undefined)?.parse !== "function") {
    throw new SpecificationError("valuesOf takes a schema, such as machine.command or behavior.input: inputsOf lists the inputs of a behavior");
  }
  const limit = options.limit ?? 100_000;
  const values = wholeDomain(schema as AnySchema, limit, { signedZero: options.negativeZero === true }) as readonly Value[] | undefined;
  if (values === undefined) {
    throw new SpecificationError(`valuesOf cannot enumerate the schema whole (it holds a string, a number without bounds, a record, or more than ${limit} values): narrow the schema, or raise limit`);
  }
  const { where } = options;
  return where === undefined ? [...values] : values.filter(value => kept(where(value), value));
}

// What a `where` answered for one value, as a boolean: a promise would hold for every value, so it is refused.
export function kept(answer: unknown, value: unknown): boolean {
  if (typeof (answer as { then?: unknown } | null | undefined)?.then === "function") {
    Promise.resolve(answer).catch(() => undefined);
    throw new SpecificationError(`where answered a promise for ${writtenValue(value)}: it answers true or false for each value as it is listed`);
  }
  if (typeof answer !== "boolean") throw new SpecificationError(`where must answer a boolean, but answered ${writtenValue(answer)} for ${writtenValue(value)}`);
  return answer;
}

// The value written as the schema holds it, which JSON.stringify cannot do for a bigint.
export const writtenValue = (value: unknown): string => JSON.stringify(value, (_, part) => typeof part === "bigint" ? `${part}n` : part);
