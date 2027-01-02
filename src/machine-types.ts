// What a value a compiled step works out is known to be, before any run: enough to tell that parsing it with a schema would answer the same value again.
// A type is given only where the value is certainly there, so a place that may be left out, or an element an index may miss, has none.
import { DATA } from "./data.js";
import { deepEqual } from "./equal.js";
import { Rational, isRational } from "./exact.js";
import { PARSER } from "./schema.js";
import type { ObjectShape, Schema } from "./schema.js";

type AnySchema = Schema<unknown>;
export type Type =
  // A value the schema parsed; of a sum, one of the cases `tags` names where some were ruled out.
  | { readonly schema: AnySchema; readonly tags?: readonly string[] }
  | { readonly value: unknown }
  | { readonly kind: "rational" | "integer" }
  | { readonly fields: ReadonlyMap<string, Type> }
  // A list whose elements are all of the type; of no type where it holds none.
  | { readonly list: Type | undefined }
  | { readonly either: readonly Type[] }
  // The same with more known of one of its fields.
  | { readonly of: Type; readonly key: string; readonly is: Type };
type Shaped = AnySchema & { readonly invariants?: readonly unknown[]; readonly shape?: ObjectShape; readonly variants?: Readonly<Record<string, AnySchema>>; readonly variantTags?: readonly string[];
  readonly discriminant?: string; readonly element?: AnySchema; readonly values?: readonly string[]; readonly scale?: number; readonly value?: unknown };

// Read once through, since a list written in a model may hold many thousands of values: each distinct value, schema and type is kept once.
export function eitherOf(types: readonly (Type | undefined)[]): Type | undefined {
  const found: Type[] = [], seen = new Set<unknown>(), schemas = new Map<AnySchema, (readonly string[] | undefined)[]>();
  const isNew = (type: Type): boolean => {
    if ("schema" in type) {
      const tags = schemas.get(type.schema);
      if (tags?.includes(type.tags)) return false;
      if (tags === undefined) schemas.set(type.schema, [type.tags]); else tags.push(type.tags);
      return true;
    }
    // A set takes zero and negative zero for one value, which a schema does not. An object is told apart by identity.
    const key = "value" in type ? Object.is(type.value, -0) ? NEGATIVE_ZERO : type.value : type;
    return seen.size !== seen.add(key).size;
  };
  for (const type of types) {
    if (type === undefined) return undefined;
    for (const item of "either" in type ? type.either : [type]) if (isNew(item)) found.push(item);
  }
  return found.length === 1 ? found[0] : { either: found };
}
const NEGATIVE_ZERO = Symbol("-0");

const tagsOf = (type: { readonly schema: AnySchema; readonly tags?: readonly string[] }) => type.tags ?? (type.schema as Shaped).variantTags ?? [];
const fieldOfShape = (schema: AnySchema | undefined, key: string): Type | undefined => {
  const { shape } = (schema ?? {}) as Shaped;
  return shape !== undefined && Object.hasOwn(shape, key) && shape[key]!.kind !== "optional" ? { schema: shape[key]! } : undefined;
};

export function fieldType(type: Type | undefined, key: string): Type | undefined {
  if (type === undefined) return undefined;
  if ("of" in type) return key === type.key ? type.is : fieldType(type.of, key);
  if ("either" in type) return eitherOf(type.either.map(item => fieldType(item, key)));
  if ("fields" in type) return type.fields.get(key);
  if ("value" in type) {
    const { value } = type;
    return typeof value === "object" && value !== null && Object.getPrototypeOf(value) === Object.prototype && Object.hasOwn(value, key) ? { value: (value as Record<string, unknown>)[key] } : undefined;
  }
  if (!("schema" in type)) return undefined;
  const schema = type.schema as Shaped;
  if (schema.kind === "object") return fieldOfShape(schema, key);
  if (schema.kind !== "variants" || typeof schema.discriminant !== "string") return undefined;
  return eitherOf(tagsOf(type).map(tag => key === schema.discriminant ? { value: tag } : fieldOfShape(schema.variants![tag], key)));
}

export function elementType(type: Type | undefined): Type | undefined {
  if (type === undefined) return undefined;
  if ("of" in type) return elementType(type.of);
  if ("list" in type) return type.list;
  // A list that holds no element says nothing of the elements of the others.
  if ("either" in type) return eitherOf(type.either.filter(item => !isEmpty(item)).map(elementType));
  if ("value" in type) return Array.isArray(type.value) ? eitherOf(type.value.map(value => ({ value }))) : undefined;
  return "schema" in type && type.schema.kind === "array" ? { schema: (type.schema as Shaped).element! } : undefined;
}
const isEmpty = (type: Type): boolean => "value" in type && Array.isArray(type.value) && type.value.length === 0;

// The type where a sum is known to be the case `tag`, or known not to be.
export function narrowed(type: Type, key: string, tag: string, held: boolean): Type | undefined {
  if (!("schema" in type) || type.schema.kind !== "variants" || (type.schema as Shaped).discriminant !== key) return undefined;
  // As a comparison reads two texts, so that a name written in another normal form is the same case.
  const name = tag.normalize("NFC");
  return { schema: type.schema, tags: tagsOf(type).filter(other => (other.normalize("NFC") === name) === held) };
}

// The same of the sum a path of fields leads to.
export function narrowedAt(type: Type, [key, ...rest]: readonly string[], tag: string, held: boolean): Type | undefined {
  if (key === undefined) return undefined;
  if (rest.length === 0) {
    if (!("of" in type)) return narrowed(type, key, tag, held);
    const of = narrowed(baseOf(type), key, tag, held);
    return of === undefined ? undefined : over(type, of);
  }
  const inner = fieldType(type, key), is = inner === undefined ? undefined : narrowedAt(inner, rest, tag, held);
  return is === undefined ? undefined : { of: type, key, is };
}
// The type where the optional field a path leads to is known to be there.
export function presentAt(type: Type, [key, ...rest]: readonly string[]): Type | undefined {
  if (key === undefined) return undefined;
  const inner = fieldType(type, key), is = rest.length > 0 ? inner === undefined ? undefined : presentAt(inner, rest) : inner === undefined ? optionalType(type, key) : undefined;
  return is === undefined ? undefined : { of: type, key, is };
}
// What an optional field holds where it is there; of a sum, in the cases that declare it, which are the ones it is there in.
function optionalType(type: Type, key: string): Type | undefined {
  if ("of" in type) return optionalType(type.of, key);
  if ("either" in type) return withKey(type.either.map(item => "fields" in item && !item.fields.has(key) ? NEVER : fieldType(item, key) ?? optionalType(item, key)));
  if (!("schema" in type)) return undefined;
  const { kind, shape, variants } = type.schema as Shaped;
  const held = (shape: ObjectShape | undefined): Type | undefined => {
    if (shape === undefined || !Object.hasOwn(shape, key)) return NEVER;
    const field = shape[key] as AnySchema, inner = field.kind === "optional" ? heldBy(field) : field;
    return inner === undefined ? undefined : { schema: inner };
  };
  return kind === "object" ? withKey([held(shape)]) : kind === "variants" ? withKey(tagsOf(type).map(tag => held((variants![tag] as Shaped).shape))) : undefined;
}
const NEVER: Type = { either: [] };
const withKey = (types: readonly (Type | undefined)[]): Type | undefined => {
  const all = eitherOf(types);
  return all === undefined || "either" in all && all.either.length === 0 ? undefined : all;
};
const baseOf = (type: Type): Type => "of" in type ? baseOf(type.of) : type;
const over = (type: Type, base: Type): Type => "of" in type ? { ...type, of: over(type.of, base) } : base;

export const schemaIs = (type: Type, schema: AnySchema): boolean => "of" in type ? schemaIs(type.of, schema) : "schema" in type && type.schema === schema;

const invariantsOf = (schema: AnySchema): readonly unknown[] | undefined => (schema as Shaped).invariants;
// Whether a schema parses with the parser it was made with, and not with one a copy of it was given.
const ownParser = (schema: AnySchema): boolean => invariantsOf(schema) !== undefined && (schema.parse as { [PARSER]?: unknown })[PARSER] === invariantsOf(schema);
// Whether a schema does what its kind says and no more: an invariant is read of the value, and one made by `data` or given another parser may do anything.
export const plainSchema = (schema: AnySchema): boolean => invariantsOf(schema)?.length === 0 && !(DATA in schema) && ownParser(schema);

// Tells of a value that `schema` would answer it as it is, without making another to compare. False where it does not know, and the value is then parsed.
type Taken = (value: unknown) => boolean;
const taken = new WeakMap<AnySchema, Taken>();
export function takes(schema: AnySchema): Taken {
  let found = taken.get(schema);
  if (found === undefined) taken.set(schema, found = plainSchema(schema) ? takenBy(schema) : unknownTo);
  return found;
}
const unknownTo: Taken = () => false;
function takenBy(given: AnySchema): Taken {
  const { kind, element, shape, values, discriminant, variants, schema, value: written } = given as Shaped & { readonly schema?: AnySchema };
  switch (kind) {
    case "boolean": return value => typeof value === "boolean";
    case "integer": return value => Number.isSafeInteger(value);
    case "rational": return value => value instanceof Rational && value.denominator > 0n;
    case "enum": { const named = new Set<unknown>(values); return value => named.has(value); }
    case "literal": return value => Object.is(value, written) && typeof value !== "object";
    case "optional": { const inner = takes(schema!); return value => value === undefined || inner(value); }
    case "array": {
      const inner = takes(element!);
      return value => {
        if (!Array.isArray(value)) return false;
        for (const item of value as readonly unknown[]) if (item === undefined || !inner(item)) return false;
        return true;
      };
    }
    case "object": return fieldsTaken(shape!);
    case "variants": {
      if (typeof discriminant !== "string") return unknownTo;
      const cases = new Map(Object.entries(variants!).map(([tag, variant]) => {
        const { shape: fields } = variant as Shaped;
        return [tag as unknown, plainSchema(variant) && !Object.hasOwn(fields!, discriminant) ? fieldsTaken(fields!, discriminant) : unknownTo] as const;
      }));
      return value => typeof value === "object" && value !== null && Object.hasOwn(value, discriminant) && (cases.get((value as Record<string, unknown>)[discriminant]) ?? unknownTo)(value);
    }
    default: return unknownTo;
  }
}
// `beside`: a key the value has beside the fields of the shape.
function fieldsTaken(shape: ObjectShape, beside?: string): Taken {
  const fields = Object.keys(shape).map(key => ({ key, holds: takes(shape[key]!), needed: shape[key]!.kind !== "optional" }));
  return value => {
    if (typeof value !== "object" || value === null || Object.getPrototypeOf(value) !== Object.prototype) return false;
    let found = beside === undefined ? 0 : 1;
    for (const { key, holds, needed } of fields) {
      const item = (value as Record<string, unknown>)[key];
      if (item === undefined ? needed || Object.hasOwn(value, key) : !Object.hasOwn(value, key) || !holds(item)) return false;
      if (item !== undefined) found++;
    }
    return Object.keys(value).length === found;
  };
}
const included = new WeakMap<AnySchema, WeakMap<AnySchema, boolean>>();

// Whether `schema` answers every value of the type as it is. False where it does not follow from the types alone.
export function fits(type: Type, schema: AnySchema): boolean {
  if (schemaIs(type, schema)) return true;
  if ("of" in type) return fits(type.of, schema);
  if ("either" in type) return type.either.length > 0 && type.either.every(item => fits(item, schema));
  if ("value" in type) {
    const result = schema.parse(type.value);
    return result.success && deepEqual(result.value, type.value);
  }
  if (!plainSchema(schema)) return false;
  const target = schema as Shaped;
  if ("kind" in type) return target.kind === type.kind || (type.kind === "integer" && target.kind === "number");
  if ("list" in type) return target.kind === "array" && type.list !== undefined && fits(type.list, target.element!);
  if ("fields" in type) return fieldsFit(type.fields, target);
  if (type.tags !== undefined) return includes(type.schema, schema, type.tags);
  let known = included.get(type.schema);
  if (known === undefined) included.set(type.schema, known = new WeakMap());
  let answer = known.get(schema);
  if (answer === undefined) known.set(schema, answer = includes(type.schema, schema, tagsOf(type)));
  return answer;
}

function fieldsFit(fields: ReadonlyMap<string, Type>, target: Shaped): boolean {
  if (target.kind === "object") return shapeFits(key => fields.get(key), [...fields.keys()], target.shape!);
  if (target.kind !== "variants" || typeof target.discriminant !== "string") return false;
  const tag = fields.get(target.discriminant);
  // A choice between tags is one of the cases that hold the same fields.
  const tags = tag === undefined ? [] : "either" in tag ? tag.either : [tag];
  return tags.length > 0 && tags.every(item => {
    if (!("value" in item) || typeof item.value !== "string" || !Object.hasOwn(target.variants!, item.value)) return false;
    const variant = target.variants![item.value] as Shaped;
    if (variant.kind !== "object" || !plainSchema(variant) || Object.hasOwn(variant.shape!, target.discriminant!)) return false;
    return shapeFits(key => fields.get(key), [...fields.keys()].filter(key => key !== target.discriminant), variant.shape!);
  });
}
const shapeFits = (at: (key: string) => Type | undefined, keys: readonly string[], shape: ObjectShape): boolean =>
  keys.every(key => Object.hasOwn(shape, key)) && Object.keys(shape).every(key => {
    const type = at(key);
    if (shape[key]!.kind !== "optional") return type !== undefined && fits(type, shape[key]!);
    // A field that may be left out is taken where it is known to be there, or known not to be written.
    const inner = heldBy(shape[key]!);
    return inner !== undefined && (type === undefined ? !keys.includes(key) : fits(type, inner));
  });
// What an optional without rules of its own holds.
const heldBy = (schema: AnySchema): AnySchema | undefined => {
  const inner = plainSchema(schema) ? (schema as unknown as { readonly schema: AnySchema }).schema : undefined;
  return inner?.kind === "optional" ? undefined : inner;
};

function includes(source: AnySchema, schema: AnySchema, tags: readonly string[]): boolean {
  const from = source as Shaped, to = schema as Shaped;
  // What another parser answers need not be a value of the kind.
  if (!(DATA in source) && !ownParser(source)) return false;
  if (from.kind === "literal") return fits({ value: from.value }, schema);
  if (from.kind !== to.kind) return from.kind === "integer" && to.kind === "number" || from.kind === "enum" && to.kind === "string";
  switch (from.kind) {
    case "boolean": case "integer": case "number": case "rational": case "int64": case "string": return true;
    case "decimal": return from.scale === to.scale;
    case "enum": return from.values!.every(value => to.values!.includes(value));
    case "literal": return Object.is(from.value, to.value);
    case "array": return fits({ schema: from.element! }, to.element!);
    // A field the source may leave out is not there as `undefined`, since parsing takes it out, so it goes into one that may be left out.
    case "object": return Object.keys(from.shape!).every(key => Object.hasOwn(to.shape!, key)) && Object.entries(to.shape!).every(([key, field]) => {
      const own = Object.hasOwn(from.shape!, key) ? from.shape![key] as AnySchema : undefined, inner = field.kind === "optional" ? heldBy(field) : field as AnySchema;
      if (own === undefined) return field.kind === "optional" && inner !== undefined;
      const held = own.kind === "optional" ? field.kind === "optional" ? heldBy(own) : undefined : own;
      return held !== undefined && inner !== undefined && fits({ schema: held }, inner);
    });
    case "variants": return typeof from.discriminant === "string" && from.discriminant === to.discriminant && tags.every(tag => {
      const mine = from.variants![tag], other = to.variants![tag];
      return mine !== undefined && other !== undefined && fits({ schema: mine }, other);
    });
    default: return false;
  }
}

// Whether every value of the type is a safe integer, or a rational.
export function isOf(type: Type | undefined, kind: "integer" | "rational"): boolean {
  if (type === undefined) return false;
  if ("of" in type) return isOf(type.of, kind);
  if ("either" in type) return type.either.length > 0 && type.either.every(item => isOf(item, kind));
  if ("kind" in type) return type.kind === kind;
  const is = (value: unknown) => kind === "integer" ? Number.isSafeInteger(value) : isRational(value);
  if ("value" in type) return is(type.value);
  if (!("schema" in type) || DATA in type.schema || !ownParser(type.schema)) return false;
  const { kind: of, value } = type.schema as Shaped;
  return of === "literal" ? is(value) : of === kind;
}
