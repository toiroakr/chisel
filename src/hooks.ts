import type { AnyBehavior, EnsuresClause, ImplementationCases } from "./behavior.js";
import type { Rule, Term } from "./rule.js";
import type { AnySchema, AnyVariantsSchema, Schema } from "./schema.js";

export interface DeclarationChecks {
  tables?(template: unknown, definition: AnyBehavior, tags: readonly string[]): void;
  cases?(definition: AnyBehavior, cases: Readonly<Record<string, unknown>>, constructs: readonly Schema<unknown>[] | undefined): void;
  template?(template: unknown): unknown;
  behavior?(name: string, ensures: readonly EnsuresClause[], options: Pick<AnyBehavior, "input" | "result" | "effects">): void;
  guards?(template: unknown): readonly never[];
  disregards?(name: string, input: AnyVariantsSchema, written: Readonly<Record<string, ((input: never) => readonly Term<unknown>[]) | undefined>>): Readonly<Record<string, readonly (readonly string[])[]>>;
  analysis?(
    decision: ImplementationCases<AnyBehavior>[string],
    definition: AnyBehavior,
    tags: readonly string[],
  ): { readonly expression: unknown; readonly translate: unknown; readonly guards: never } | undefined;
  parts?(runs: unknown): readonly never[] | undefined;
  placeholder?(schema: AnySchema, base: (name?: string) => unknown, invariants: readonly Rule[], name?: string): unknown;
  run?(decision: unknown, definition: AnyBehavior, tag: string): string | undefined;
  refine?(rule: Rule, schema: AnySchema): string | undefined;
  ensures?(clause: EnsuresClause, definition: Pick<AnyBehavior, "input" | "result">): string | undefined;
  implementation?(
    definition: AnyBehavior,
    decisions: ReadonlyMap<unknown, readonly string[]>,
    constructs: readonly Schema<unknown>[] | undefined,
  ): void;
}

export const declarationChecks: DeclarationChecks = {};
