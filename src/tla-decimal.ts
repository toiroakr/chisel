// Decimals in the TLA+ translation: TLA+ has integers only, so a decimal of scale s is written as the integer count of units of 10^-s
// (1.25 in `decimal(2)` is 125). A comparison of two operands is written in units of the finest scale among them, so that it holds of the
// integers exactly where it holds of the decimals; lean/ChiselTla/Decimal.lean proves that.
import { isDecimal } from "./rule.js";
import type { AnySchema, AnyVariantsSchema, ArraySchema, ObjectSchema, ObjectShape } from "./schema.js";

export interface Digits {
  // The value times 10^places, a whole number.
  readonly units: bigint;
  readonly places: number;
}

// The exact digits of a finite number or Decimal: a number is read from its shortest decimal form (what JavaScript prints), which is the
// value `new Decimal(number)` takes, so a number and a Decimal that print alike are one value.
export function digitsOf(value: unknown): Digits | undefined {
  let text: string;
  if (typeof value === "bigint") return { units: value, places: 0 };
  if (typeof value === "number") {
    if (!Number.isFinite(value) || Object.is(value, -0)) return Object.is(value, -0) ? { units: 0n, places: 0 } : undefined;
    text = value.toString();
  } else if (isDecimal(value)) {
    if (!value.isFinite()) return undefined;
    text = value.toFixed();
  } else return undefined;
  const match = /^(-?)(\d+)(?:\.(\d+))?(?:e([+-]\d+))?$/.exec(text);
  if (match === null) return undefined;
  const [, sign, whole, fraction = "", exponent = "+0"] = match;
  const shift = Number(exponent) - fraction.length;
  const digits = BigInt(`${whole}${fraction}`) * (sign === "-" ? -1n : 1n);
  return shift >= 0 ? { units: digits * 10n ** BigInt(shift), places: 0 } : { units: digits, places: -shift };
}

// The value in units of 10^-scale, where it has no more places than that.
export function unitsAt(digits: Digits, scale: number): bigint | undefined {
  return digits.places > scale ? undefined : digits.units * 10n ** BigInt(scale - digits.places);
}

// A value with each Decimal the schema gives a scale replaced by its integer count of units, which `Compiler.value` writes.
export function lowerDecimals(schema: AnySchema, value: unknown): unknown {
  switch (schema.kind) {
    case "decimal": {
      const scale = (schema as unknown as { scale: number | undefined }).scale;
      if (scale === undefined || !isDecimal(value)) return value;
      const digits = digitsOf(value);
      const units = digits === undefined ? undefined : unitsAt(digits, scale);
      return units === undefined ? value : units;
    }
    case "optional": return value === undefined ? value : lowerDecimals((schema as unknown as { schema: AnySchema }).schema, value);
    case "array": return Array.isArray(value) ? value.map(item => lowerDecimals((schema as ArraySchema<unknown>).element as AnySchema, item)) : value;
    case "object": return lowerFields((schema as ObjectSchema<ObjectShape>).shape, value);
    case "variants": {
      const sum = schema as AnyVariantsSchema;
      const tag = value !== null && typeof value === "object" ? (value as Record<string, unknown>)[sum.discriminant] : undefined;
      const variant = typeof tag === "string" ? sum.variants[tag] : undefined;
      return variant === undefined ? value : lowerFields(variant.shape as ObjectShape, value);
    }
    default: return value;
  }
}

function lowerFields(shape: ObjectShape, value: unknown): unknown {
  if (value === null || typeof value !== "object" || Array.isArray(value)) return value;
  return Object.fromEntries(Object.entries(value).map(([key, item]) => [key, shape[key] === undefined ? item : lowerDecimals(shape[key] as AnySchema, item)]));
}

// Whether any decimal of a scale is held anywhere in a schema, which is what makes a position of unknown schema suspect.
export function holdsDecimal(schema: AnySchema): boolean {
  switch (schema.kind) {
    case "decimal": return true;
    case "optional": return holdsDecimal((schema as unknown as { schema: AnySchema }).schema);
    case "array": return holdsDecimal((schema as ArraySchema<unknown>).element as AnySchema);
    case "record": return holdsDecimal((schema as unknown as { value: AnySchema }).value);
    case "object": return Object.values((schema as ObjectSchema<ObjectShape>).shape).some(field => holdsDecimal(field as AnySchema));
    case "variants": return Object.values((schema as AnyVariantsSchema).variants).some(variant => Object.values((variant as { shape: ObjectShape }).shape).some(field => holdsDecimal(field as AnySchema)));
    default: return false;
  }
}
