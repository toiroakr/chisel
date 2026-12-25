import { compileRule, describe, gte, length, lte, term } from "./rule.js";
import type { CheckFields, Ref, Terms } from "./rule.js";
import type { ArraySchema, InferShape, LiteralSchema, ObjectSchema, ObjectShape, OptionalSchema, RecordSchema, Schema, ValidationIssue, ValidationResult, VariantTable, VariantsSchema } from "../schema.js";
import type { Rule } from "../rule.js";
import { SINGLE_INPUT, reserved } from "../single-input.js";

const isRecord = (value: unknown): value is Readonly<Record<string, unknown>> => typeof value === "object" && value !== null && !Array.isArray(value);
const ok = <T>(value: T): ValidationResult<T> => ({ success: true, value });
const fail = (path: string, message: string): ValidationResult<never> => ({ success: false, issues: [{ path, message }] });

function leaf<T, K extends string>(
  kind: K,
  accept: (value: unknown) => boolean,
  refuse: (value: unknown) => string,
  copy: (value: never) => T,
): Schema<T> & { readonly kind: K } {
  return { kind, invariants: [], parse: (value, path = "$") => accept(value) ? ok(copy(value as never)) : fail(path, refuse(value)) };
}

const isText = (value: unknown): value is string => typeof value === "string";

export const string = () => leaf("string", value => isText(value) && value.isWellFormed(), value => isText(value) ? "Expected a well-formed Unicode string" : "Expected a string", (value: string) => value.normalize("NFC"));
export const rawString = () => leaf("rawString", isText, () => "Expected a string", (value: string) => value);
export const jsDate = () => leaf("jsDate", value => value instanceof Date && !Number.isNaN(value.getTime()), () => "Expected a valid Date", (value: Date) => new Date(value.getTime()));

// What a schema is, in words: a diagram and a way table read it. It costs a bundle nothing when it is not called.
export function describeSchema<S extends Schema<any>>(schema: S, text: string): S {
  return { ...schema, description: text };
}

export function optional<T>(schema: Schema<T>): OptionalSchema<T> {
  return {
    kind: "optional",
    schema,
    invariants: [],
    ...(schema.description === undefined ? {} : { description: schema.description }),
    parse: (value, path = "$") => value === undefined ? ok(undefined) : schema.parse(value, path),
  } as OptionalSchema<T>;
}

export function object<const Shape extends ObjectShape>(shape: Shape): ObjectSchema<Shape> {
  return {
    kind: "object",
    shape,
    invariants: [],
    parse(value: unknown, path = "$") {
      if (!isRecord(value)) return fail(path, "Expected an object");
      const source = value as Readonly<Record<string, unknown>>;
      const output: Record<string, unknown> = {};
      const issues: ValidationIssue[] = [];
      for (const [key, field] of Object.entries(shape)) {
        const result = field.parse(source[key], `${path}.${key}`);
        if (!result.success) issues.push(...result.issues);
        else if (result.value !== undefined) output[key] = result.value;
      }
      for (const key of Object.keys(source)) if (!Object.hasOwn(shape, key)) issues.push({ path: `${path}.${key}`, message: "Unexpected key" });
      return issues.length > 0 ? { success: false, issues } : ok(output as InferShape<Shape>);
    },
  } as ObjectSchema<Shape>;
}

export function variants<const Discriminant extends string, const Variants extends VariantTable>(discriminant: Discriminant, variants: Variants): VariantsSchema<Discriminant, Variants> {
  if (reserved(discriminant, variants)) throw new Error("#input is a reserved discriminant");
  const variantTags = Object.keys(variants);
  return {
    kind: "variants",
    discriminant,
    variants,
    variantTags,
    invariants: [],
    parse(value: unknown, path = "$") {
      if (!isRecord(value)) return fail(path, "Expected an object");
      const { [discriminant]: written, ...fields } = value as Readonly<Record<string, unknown>>;
      const tag = discriminant === SINGLE_INPUT ? variantTags[0] : written;
      if (typeof tag !== "string" || !Object.hasOwn(variants, tag)) return fail(`${path}.${discriminant}`, `Expected one of ${variantTags.join(", ")}`);
      const variant = variants[tag]!;
      const result = variant.parse(discriminant === SINGLE_INPUT || Object.hasOwn(variant.shape, discriminant) ? value : fields, path);
      return result.success ? ok(discriminant === SINGLE_INPUT ? result.value : { [discriminant]: tag, ...result.value }) : result;
    },
  } as unknown as VariantsSchema<Discriminant, Variants>;
}

export const boolean = () => leaf("boolean", value => typeof value === "boolean", () => "Expected a boolean", (value: boolean) => value);
export const number = () => leaf("number", value => typeof value === "number" && Number.isFinite(value), () => "Expected a finite number", (value: number) => value);
export const int = () => leaf("integer", value => Number.isSafeInteger(value), () => "Expected an integer", (value: number) => value);

const nfc = (value: string) => value.isWellFormed() && value === value.normalize("NFC");

export function literal<const T extends string | number | boolean | null>(expected: T): LiteralSchema<T> {
  if (typeof expected === "string" && !nfc(expected)) throw new Error("Literal declarations must use NFC Unicode text");
  return { ...leaf("literal", value => (typeof value === "string" ? value.normalize("NFC") : value) === expected, () => `Expected ${JSON.stringify(expected)}`, () => expected), value: expected } as unknown as LiteralSchema<T>;
}

export function enumOf<const T extends string>(values: readonly [T, ...T[]], options: { readonly labels?: { readonly [Value in T]?: string } } = {}): Schema<T> & { readonly kind: "enum"; readonly values: readonly T[]; readonly labels?: { readonly [Value in T]?: string } } {
  if (values.some(value => !nfc(value))) throw new Error("Enum declarations must use NFC Unicode text");
  const repeated = values.find((value, index) => values.indexOf(value) !== index);
  if (repeated !== undefined) throw new Error(`enum names ${repeated} twice`);
  const unknown = Object.keys(options.labels ?? {}).find(key => !(values as readonly string[]).includes(key));
  if (unknown !== undefined) throw new Error(`enum labels ${unknown}, which it does not name`);
  return {
    ...leaf("enum", value => typeof value === "string" && (values as readonly string[]).includes(value.normalize("NFC")), () => `Expected one of ${values.map(value => JSON.stringify(value)).join(", ")}`, (value: string) => value.normalize("NFC") as T),
    values,
    ...(options.labels === undefined ? {} : { labels: options.labels }),
  };
}

function collect<T>(entries: Iterable<[string, unknown]>, element: Schema<T>, path: (key: string) => string): ValidationResult<[string, T][]> {
  const output: [string, T][] = [];
  const issues: ValidationIssue[] = [];
  for (const [key, item] of entries) {
    const result = element.parse(item, path(key));
    if (result.success) output.push([key, result.value]);
    else issues.push(...result.issues);
  }
  return issues.length > 0 ? { success: false, issues } : ok(output);
}

export function array<T>(element: Schema<T>): ArraySchema<T> {
  return {
    kind: "array",
    element,
    invariants: [],
    parse(value: unknown, path = "$") {
      if (!Array.isArray(value)) return fail(path, "Expected an array");
      const result = collect(value.map((item, index) => [String(index), item] as [string, unknown]), element, key => `${path}[${key}]`);
      return result.success ? ok(result.value.map(([, item]) => item)) : result;
    },
  } as ArraySchema<T>;
}

export function record<T>(value: Schema<T>): RecordSchema<T> {
  return {
    kind: "record",
    value,
    invariants: [],
    parse(raw: unknown, path = "$") {
      if (!isRecord(raw)) return fail(path, "Expected an object");
      const result = collect(Object.entries(raw), value, key => `${path}.${key}`);
      return result.success ? ok(Object.fromEntries(result.value)) : result;
    },
  } as RecordSchema<T>;
}

export const self = term() as Ref<never>;

export type RuleOn<T> = Rule & { readonly "~on"?: (value: T, fields: NoInfer<CheckFields<T>>) => void };
export function check<T>(name: string, build: (self: Terms<T>) => Rule): RuleOn<T>;
export function check<T>(build: (self: Terms<T>) => Rule): RuleOn<T>;
export function check(...args: readonly unknown[]): Rule {
  const [name, build] = (args.length === 2 ? args : [undefined, args[0]]) as [string | undefined, (self: Ref<never>) => Rule];
  const rule = build(self);
  return name === undefined ? rule : Object.freeze({ ...rule, name }) as Rule;
}
export const min = <T>(bound: T): Rule => gte(self as Ref<T>, bound);
export const max = <T>(bound: T): Rule => lte(self as Ref<T>, bound);
export const minLength = (bound: number): Rule => gte(length(self), bound);
export const maxLength = (bound: number): Rule => lte(length(self), bound);

export function pipe<S extends Schema<any>>(schema: S, ...rules: readonly NoInfer<RuleOn<S extends Schema<infer T> ? T : never>>[]): S;
export function pipe<S extends Schema<any>>(schema: S, ...rules: readonly Rule[]): S {
  return {
    ...schema,
    invariants: [...schema.invariants, ...rules],
    parse(value: unknown, path = "$") {
      const result = schema.parse(value, path);
      if (!result.success) return result;
      const issues = rules.filter(rule => !compileRule(rule)(result.value)).map(rule => ({
        path,
        message: `Invariant ${rule.name === undefined ? "" : `${rule.name} `}violated: ${describe(rule, path)}`,
        ...(rule.name === undefined ? {} : { invariant: rule.name }),
      }));
      return issues.length > 0 ? { success: false as const, issues } : result;
    },
  };
}
