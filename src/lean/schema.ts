import { compileRule, describe, gte, length, lte, term } from "./rule.js";
import type { Ref } from "./rule.js";
import type { InferShape, ObjectSchema, ObjectShape, OptionalSchema, Schema, ValidationIssue, ValidationResult, VariantTable, VariantsSchema } from "../schema.js";
import type { Rule } from "../rule.js";

const ok = <T>(value: T): ValidationResult<T> => ({ success: true, value });
const fail = (path: string, message: string): ValidationResult<never> => ({ success: false, issues: [{ path, message }] });

function leaf<T, K extends string>(
  kind: K,
  accept: (value: unknown) => boolean,
  refuse: (value: unknown) => string,
  copy: (value: never) => T,
  placeholder: (name?: string) => unknown,
): Schema<T> & { readonly kind: K } {
  return { kind, invariants: [], parse: (value, path = "$") => accept(value) ? ok(copy(value as never)) : fail(path, refuse(value)), placeholder };
}

const text = (name = "string") => `<${name}>`;
const isText = (value: unknown): value is string => typeof value === "string";

export const string = () => leaf("string", value => isText(value) && value.isWellFormed(), value => isText(value) ? "Expected a well-formed Unicode string" : "Expected a string", (value: string) => value.normalize("NFC"), text);
export const rawString = () => leaf("rawString", isText, () => "Expected a string", (value: string) => value, text);
export const jsDate = () => leaf("jsDate", value => value instanceof Date && !Number.isNaN(value.getTime()), () => "Expected a valid Date", (value: Date) => new Date(value.getTime()), () => new Date("2000-01-01T00:00:00Z"));

export function optional<T>(schema: Schema<T>): OptionalSchema<T> {
  return {
    kind: "optional",
    schema,
    invariants: [],
    ...(schema.description === undefined ? {} : { description: schema.description }),
    parse: (value, path = "$") => value === undefined ? ok(undefined) : schema.parse(value, path),
    placeholder: () => undefined,
  } as OptionalSchema<T>;
}

export function object<const Shape extends ObjectShape>(shape: Shape): ObjectSchema<Shape> {
  return {
    kind: "object",
    shape,
    invariants: [],
    parse(value: unknown, path = "$") {
      if (typeof value !== "object" || value === null || Array.isArray(value)) return fail(path, "Expected an object");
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
    placeholder: () => Object.fromEntries(Object.entries(shape).flatMap(([key, field]) => {
      const value = field.placeholder(key);
      return value === undefined ? [] : [[key, value]];
    })),
  } as ObjectSchema<Shape>;
}

export function variants<const Discriminant extends string, const Variants extends VariantTable>(discriminant: Discriminant, variants: Variants): VariantsSchema<Discriminant, Variants> {
  const variantTags = Object.keys(variants);
  const placeholderFor = (tag: string) => ({ [discriminant]: tag, ...(variants[tag]!.placeholder() as object) });
  return {
    kind: "variants",
    discriminant,
    variants,
    variantTags,
    invariants: [],
    parse(value: unknown, path = "$") {
      if (typeof value !== "object" || value === null || Array.isArray(value)) return fail(path, "Expected an object");
      const { [discriminant]: tag, ...fields } = value as Readonly<Record<string, unknown>>;
      if (typeof tag !== "string" || !Object.hasOwn(variants, tag)) return fail(`${path}.${discriminant}`, `Expected one of ${variantTags.join(", ")}`);
      const variant = variants[tag]!;
      const result = variant.parse(Object.hasOwn(variant.shape, discriminant) ? value : fields, path);
      return result.success ? ok({ [discriminant]: tag, ...result.value }) : result;
    },
    placeholder: () => placeholderFor(variantTags[0]!),
    placeholderFor,
  } as unknown as VariantsSchema<Discriminant, Variants>;
}

export const self = term() as Ref<never>;

export function check<T>(name: string, build: (self: Ref<T>) => Rule): Rule;
export function check<T>(build: (self: Ref<T>) => Rule): Rule;
export function check(...args: readonly unknown[]): Rule {
  const [name, build] = (args.length === 2 ? args : [undefined, args[0]]) as [string | undefined, (self: Ref<never>) => Rule];
  const rule = build(self);
  return name === undefined ? rule : Object.freeze({ ...rule, name }) as Rule;
}
export const min = <T>(bound: T): Rule => gte(self as Ref<T>, bound);
export const max = <T>(bound: T): Rule => lte(self as Ref<T>, bound);
export const minLength = (bound: number): Rule => gte(length(self), bound);
export const maxLength = (bound: number): Rule => lte(length(self), bound);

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
