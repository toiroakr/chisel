import { behavior, implement, performSync } from "./behavior.js";
import type { AnyBehavior, Behavior, BehaviorDeps, BehaviorInput, BehaviorResult, Effectless, EnsuresBuilder, EnsuresClause, Implementation, NoEffects, SingleInput } from "./behavior.js";
import { InvalidInputError, SpecificationError } from "./errors.js";
import { is } from "./is.js";
import type { Facts } from "./is.js";
import { IS } from "./is-key.js";
import { declarationChecks } from "./hooks.js";
import { SINGLE_INPUT } from "./single-input.js";
import { pathsRead } from "./rule.js";
import { choicesOf, CONSTANT_CASE, expressionOf, model } from "./model.js";
import type { Template } from "./model.js";
import type { Rule, Term, TermOf } from "./rule.js";
import { object } from "./schema.js";
import type { EnumSchema, Infer, ObjectSchema, ObjectShape, Schema } from "./schema.js";

type Decision<I extends ObjectSchema<ObjectShape>, R extends Schema<unknown>> =
  Implementation<Behavior<SingleInput<I>, R, NoEffects> & Effectless>;

export function decision<const I extends ObjectSchema<ObjectShape>, const R extends Schema<unknown>>(name: string, options: {
  readonly input: I;
  readonly result: R;
  readonly description?: string;
  readonly ensures?: (clause: EnsuresBuilder<Infer<I>, R>) => readonly EnsuresClause[];
  readonly model: (input: TermOf<Infer<I>>) => Template<Infer<R>>;
}): Decision<I, R>;
export function decision<const I extends EnumSchema<string>, const R extends Schema<unknown>>(name: string, options: {
  readonly input: I;
  readonly result: R;
  readonly description?: string;
  readonly ensures?: (clause: Pick<EnsuresBuilder<Infer<I>, R>, "always" | "when">) => readonly EnsuresClause[];
  readonly model: (input: TermOf<Infer<I>>) => Template<Infer<R>>;
}): Implementation<Behavior<SingleInput<ObjectSchema<{ value: I }>>, R, NoEffects> & Effectless & { readonly scalarInput: I }>;
export function decision(name: string, options: {
  readonly input: ObjectSchema<ObjectShape> | EnumSchema<string>;
  readonly result: Schema<unknown>;
  readonly description?: string;
  readonly ensures?: (clause: never) => readonly EnsuresClause[];
  readonly model: (input: never) => unknown;
}): Implementation<AnyBehavior> {
  if ("effects" in options || "dependencies" in options || "protocol" in options) {
    throw new SpecificationError("Use behavior and implement for effects, protocols or dependencies");
  }
  const { input, result, model: build, ensures, ...rest } = options;
  if (input.kind === "enum") {
    const value = (read: unknown) => (read as TermOf<{ value: string }>).value;
    const definition = behavior(name, {
      ...rest, input: object({ value: input }), result,
      ...(ensures && { ensures: clause => ensures({
        always: (label, rule) => clause.always(label, (read, answer) => rule(value(read), answer)),
        when: (label, tags, rule) => clause.when(label, tags, (read, answer) => rule(value(read), answer)),
      } satisfies Pick<EnsuresBuilder<string, Schema<unknown>>, "always" | "when"> as never) }),
    });
    return implement({ ...definition, scalarInput: input }, { model: read => build(value(read) as never) });
  }
  const definition = behavior(name, { ...rest, input, result, ...(ensures && { ensures: clause => ensures(clause as never) }) });
  return implement(definition, { model: read => build(read as never) });
}

// A constant case is still an inspectable model.
export function always<const R>(answer: R) {
  const body = model<unknown, R, never>("constant", () => ({ result: answer as Template<R> }));
  return Object.freeze({ ...body, [CONSTANT_CASE]: true });
}

export function decide<B extends AnyBehavior & Effectless>(
  implementation: Implementation<B>,
  input: B extends { readonly scalarInput: infer I } ? Infer<I> : BehaviorInput<B>,
  deps?: BehaviorDeps<B>,
): BehaviorResult<B> {
  if (!implementation.behavior.effectless) throw new SpecificationError("decide requires an effectless behavior");
  if ("scalarInput" in implementation.behavior && typeof input !== "string") {
    throw new InvalidInputError([{ path: "$", message: "Expected an enum string" }]);
  }
  try {
    return performSync(implementation, input as BehaviorInput<B>, deps) as BehaviorResult<B>;
  } catch (error) {
    if (!(error instanceof InvalidInputError)) throw error;
    // Only describe the rejected primitive. Do not stringify the whole request
    // or invoke a getter on invalid input while reporting an error.
    const issues = error.issues.map(issue => {
      if (issue.message === "Unexpected key") return issue;
      let value: unknown = input;
      if (typeof value !== "string") {
        if (!/^\$(\.\w+)*$/.test(issue.path)) return issue;
        for (const part of issue.path.split(".").slice(1)) {
          if (typeof value !== "object" || !value) return issue;
          const property = Object.getOwnPropertyDescriptor(value, part);
          if (!property || !("value" in property)) return issue;
          value = property.value;
        }
      }
      if (typeof value !== "string" && typeof value !== "number" && typeof value !== "boolean") return issue;
      return { ...issue, message: issue.message + ", got " + (typeof value === "string" ? JSON.stringify(value).slice(0, 100) : String(value)) };
    });
    throw new InvalidInputError(issues);
  }
}

// Register only when a table is built so programs that never use one
// do not carry the table validator.
function validateTables(template: unknown, definition: AnyBehavior, tags: readonly string[]) {
  // Partial rules treat missing operands as satisfied. Table rows must
  // therefore read required fields even without the optional check hooks.
  for (const choice of choicesOf(template)) {
    if (!choice.tableRows) continue;
    for (const path of pathsRead(choice.condition)) {
      if (path.length === 1 && path[0] === definition.input.discriminant && path[0] !== SINGLE_INPUT) continue;
      for (const tag of tags) {
        let field: Schema<unknown> = definition.input.variants[tag]!;
        for (const key of path) {
          const shape = field.kind === "object" ? (field as ObjectSchema<ObjectShape>).shape : undefined;
          if (!shape || !Object.hasOwn(shape, key) || shape[key]!.kind === "optional") {
            throw new SpecificationError(`Table condition requires a declared, required field at $.${path.join(".")}`);
          }
          field = shape[key]!;
        }
      }
    }
  }
}

function assertDefined(rule: Rule): void {
  if (rule.kind === "and" || rule.kind === "or") rule.rules.forEach(assertDefined);
  if (rule.kind === "compare" && (rule.left === undefined || rule.right === undefined)) {
    throw new SpecificationError("A table row cannot compare a field to undefined");
  }
}

export const otherwise = Symbol.for("chisel.otherwise");
type Row<I, R> = readonly [Facts<NoInfer<I>>, NoInfer<Template<R>>];
type Fallback<R> = readonly [typeof otherwise, NoInfer<Template<R>>];

// The remaining row count on each choice tells the verifier where the
// table stops even if the last answer is another choice.
export function table<I extends object, const R>(
  input: Term<I>,
  rows: readonly [Row<I, R>, ...Row<I, R>[], Fallback<R>],
): Template<R> {
  declarationChecks.tables = validateTables;
  const last = rows.length - 1;
  if (last < 1 || rows[last]![0] !== otherwise) throw new SpecificationError("A table needs a row and a final otherwise");
  let answer = rows[last]![1];
  for (let index = last - 1; index >= 0; index--) {
    const [facts, yes] = rows[index]!;
    if (facts === otherwise) throw new SpecificationError("Only the final row may be otherwise");
    const condition = is<I>(facts)[IS](input);
    if (typeof condition === "boolean") throw new SpecificationError("A table row needs a condition on a field");
    assertDefined(condition);
    answer = expressionOf<R>({ kind: "choose", condition, yes, no: answer, tableRows: last - index });
  }
  return answer;
}
