import { SpecificationError } from "./behavior.js";
import type { Schema } from "./schema.js";

/** An optional atomic write enabled whenever the shared state equals before. */
export interface ExternalWrite<State> {
  readonly before: State;
  readonly after: State;
}

export function externalWrites<State>(schema: Schema<State>, edges: readonly ExternalWrite<State>[] = []): ExternalWrite<State>[] {
  if (!Array.isArray(edges)) throw new SpecificationError("Expected external to be an array of writes");
  return Array.from(edges, (edge, index) => {
    const endpoint = (key: "before" | "after") => {
      const name = `External ${key === "before" ? "source" : "target"} at index ${index}`;
      if (edge == null || !Object.hasOwn(edge, key)) throw new SpecificationError(`${name} is missing`);
      const parsed = schema.parse(edge[key]);
      if (!parsed.success) throw new SpecificationError(`${name}: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
      return parsed.value;
    };
    return { before: endpoint("before"), after: endpoint("after") };
  });
}
