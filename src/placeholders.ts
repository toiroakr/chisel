import { declarationChecks } from "./hooks.js";
import type { AnySchema } from "./schema.js";
import { taggedFields } from "./single-input.js";

type Shaped = AnySchema & {
  readonly value?: unknown;
  readonly values?: readonly unknown[];
  readonly element?: AnySchema;
  readonly shape?: Readonly<Record<string, AnySchema>>;
  readonly variants?: Readonly<Record<string, AnySchema>>;
  readonly variantTags?: readonly string[];
  readonly discriminant?: string;
  placeholderFor?(tag: string): unknown;
};

function baseOf(schema: Shaped, name?: string): unknown {
  switch (schema.kind) {
    case "string":
    case "rawString":
      return `<${name ?? "string"}>`;
    case "jsDate":
      return new Date("2000-01-01T00:00:00Z");
    case "boolean":
      return false;
    case "number":
    case "integer":
      return 0;
    case "literal":
      return schema.value;
    case "enum":
      return schema.values?.[0];
    case "array":
      return [placeholderOf(schema.element!, name)];
    case "record":
      return { "<key>": placeholderOf(schema.value as AnySchema, name) };
    case "object":
      return Object.fromEntries(Object.entries(schema.shape!).flatMap(([key, field]) => {
        const value = placeholderOf(field, key);
        return value === undefined ? [] : [[key, value]];
      }));
    case "variants":
      return placeholderForOf(schema, schema.variantTags![0]!);
    default:
      return undefined;
  }
}

// The value a schema stands in with. A function-based schema has no method for it, so the analyses ask here.
export function placeholderOf(schema: AnySchema, name?: string): unknown {
  if (typeof schema.placeholder === "function") return schema.placeholder(name);
  const base = (given?: string) => baseOf(schema as Shaped, given);
  return schema.invariants.length > 0 && declarationChecks.placeholder !== undefined ? declarationChecks.placeholder(schema, base, schema.invariants, name) : base(name);
}

export function placeholderForOf(schema: AnySchema, tag: string): unknown {
  const sum = schema as Shaped;
  return sum.placeholderFor !== undefined ? sum.placeholderFor(tag) : taggedFields(sum.discriminant!, tag, placeholderOf(sum.variants![tag]!) as object);
}
