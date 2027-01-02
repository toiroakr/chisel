import { compare, conditionOf } from "./rule.js";
import type { Infer, Schema } from "./schema.js";

// The schema held to a few of its values, `among(Line, [small, large])`: what a search lists of it is those values, where the product of its fields would be many more or without end.
export function among<S extends Schema<unknown>>(schema: S, values: readonly NoInfer<Infer<S>>[]): S {
  if (!Array.isArray(values) || values.length === 0) throw new Error("among takes the values the schema may hold, such as among(Line, [{ item: 1, quantity: 2 }])");
  if ((schema as { kind?: unknown }).kind === "optional") throw new Error("among takes no optional schema: write among(schema, values).optional()");
  const read = values.map((value, index) => {
    const parsed = schema.parse(value);
    if (!parsed.success) throw new Error(`among: value ${index + 1} is none of the schema: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
    return parsed.value;
  });
  const refined = schema as unknown as { refine(rule: (value: unknown) => unknown): S };
  return refined.refine(value => conditionOf({ kind: "or", rules: read.map(each => compare("==", value, each)) }));
}
