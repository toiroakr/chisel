import { tagOf, isVariantsSchema } from "./schema.js";
import { independentParts, isIteration, modelPaths, nodeOf, partLabel, partTemplate } from "./model.js";
import { describeRule, describeTerm, isTerm } from "./rule.js";
import { describeWay } from "./ways.js";
import type { Way } from "./ways.js";
import { positiveLimit } from "./machine.js";
import { refuseOlderKinds } from "./behavior.js";
import { reachable, resultText } from "./diagram.js";
import type { Specification, RuleCoverage } from "./specification.js";

export interface WayTableOptions {
  // How each way through the model was met, as `check` reports it in `measures.rules`; without it the column counts the rows of the input case instead.
  readonly coverage?: readonly RuleCoverage[];
  // The most rows written (default 200); past it the table is refused.
  readonly maxRows?: number;
}

export interface WayRow {
  readonly inputCase: string;
  readonly condition: string;
  readonly result: string;
  readonly examples: string;
}

export interface WayTable {
  readonly rows: readonly WayRow[];
  readonly text: string;
}

// A backslash is escaped first, so a literal `\|` in a value does not turn the pipe back into a column separator.
const cell = (text: string): string => text.replace(/\\/g, "\\\\").replace(/\s+/g, " ").replace(/\|/g, "\\|");

const rowsFor = (count: number): string => `${count} row${count === 1 ? "" : "s"}`;

const status: Record<RuleCoverage["status"], string> = {
  met: "a row takes it",
  gap: "no row takes it",
  "answer owed": "a row takes it, its answer is not written",
  "no row owed": "no input can take it",
  undecided: "not decided",
};

// The answer as `field = value`, without the `result=` of the answer's own record and without effects when there are none; a bind or construct around the record is read through, as `resultText` does.
function resultOf(value: unknown, bound: ReadonlyMap<string, unknown> = new Map()): string {
  const held = nodeOf(value);
  if (held?.kind === "bind") return resultOf(held.body, new Map(bound).set(held.name, held.value));
  if (held?.kind === "construct") return resultOf(held.value, bound);
  if (held !== undefined || value === null || typeof value !== "object" || Array.isArray(value) || isTerm(value)) return resultText(value, bound);
  const shown = Object.entries(value as Record<string, unknown>).filter(([key, item]) => key !== "effects" || resultText(item, bound) !== "[]");
  if (!shown.some(([key]) => key === "result")) return resultText(value, bound);
  return shown.map(([key, item]) => key === "result" ? resultText(item, bound) : `${key}=${resultText(item, bound)}`).join(", ");
}

// What chooses the way, in the words `check` uses; the way's exit (`otherwise`) is not a condition.
function conditionOf(way: Way, description?: string): string {
  const steps = way.steps.map(step => step.distinction.kind === "match"
    ? `${describeTerm(step.distinction.on)} is ${String(step.outcome)}`
    : `${describeRule(step.distinction)} ${step.outcome ? "holds" : "fails"}`);
  const text = steps.length === 0 ? description ?? "any input of this case" : steps.join(" and ");
  if (way.within === undefined) return text;
  if (!isIteration(way.within)) return `${partLabel(way.within) ?? "a part"}: ${text}`;
  return `each of ${isTerm(way.within.values) ? `${describeTerm(way.within.values)}[]` : "an element"}: ${text}`;
}

const rendered = (rows: readonly WayRow[]): WayTable => {
  const header = ["| Input case | Condition | Result | Example rows |", "| --- | --- | --- | --- |"];
  const body = rows.map(row => `| ${cell(row.inputCase)} | ${cell(row.condition)} | ${cell(row.result)} | ${cell(row.examples)} |`);
  return { rows, text: `${[...header, ...body].join("\n")}\n` };
};

// A way table from an implementation's cases: for each case of the input, the condition that selects each way, the result it gives, and whether an example row takes it.
export function wayTable(specification: Specification, options: WayTableOptions = {}): WayTable {
  const implementation = specification.implementation;
  if (implementation !== undefined) refuseOlderKinds(implementation);
  if (implementation === undefined) throw new Error(`${specification.name} has no implementation, so there is no way to tabulate`);
  const maxRows = positiveLimit(options.maxRows, 200, "maxRows");
  const input = implementation.behavior.input;
  if (!isVariantsSchema(input)) throw new Error(`${implementation.behavior.name} does not take a sum of cases, so there is no table to write`);
  const rowsPerCase = new Map<string, number>();
  for (const example of specification.examples.rows) {
    const tag = tagOf(input, example.given);
    if (tag !== undefined) rowsPerCase.set(tag, (rowsPerCase.get(tag) ?? 0) + 1);
  }
  const rows: WayRow[] = [];
  // An external implementation and a composition keep no cases of their own, so nothing is missing from them.
  const unreadable = implementation.external !== undefined
    ? `external (${implementation.external.reason}), so its conditions are not in the specification`
    : implementation.pipeline !== undefined ? "a composition of stages; tabulate each stage" : undefined;
  if (unreadable !== undefined) {
    return { ...rendered([{ inputCase: "all", condition: unreadable, result: "not readable", examples: rowsFor(specification.examples.rows.length) }]) };
  }
  const add = (row: WayRow): void => {
    rows.push(row);
    if (rows.length > maxRows) throw new Error(`more than ${maxRows} rows were needed, so the table is not written; raise maxRows (--max-nodes) or tabulate a smaller behavior`);
  };
  for (const tag of input.variantTags) {
    const counted = rowsFor(rowsPerCase.get(tag) ?? 0);
    const decision = implementation.cases[tag];
    if (decision === undefined) {
      add({ inputCase: tag, condition: "no case is written for this input", result: "none", examples: counted });
      continue;
    }
    if (decision.kind === "todo") {
      add({ inputCase: tag, condition: "not decided yet (todo)", result: "none", examples: counted });
      continue;
    }
    if (decision.kind !== "model" || decision.expression === undefined) {
      add({ inputCase: tag, condition: "not written as a model, so the condition is in code the table cannot read", result: "not readable", examples: counted });
      continue;
    }
    const expression = decision.expression;
    const caseDescription = (input.variants[tag] as { readonly description?: string } | undefined)?.description;
    const parts = independentParts(expression);
    const groups: { readonly within: Way["within"]; readonly template: unknown }[] = [
      ...parts === undefined ? [{ within: undefined, template: expression }] : parts.map(part => ({ within: part, template: partTemplate(part) })),
      ...reachable(expression).map(iteration => ({ within: iteration, template: iteration.body })),
    ];
    for (const group of groups) {
      for (const path of modelPaths(group.template)) {
        if (group.within !== undefined && isIteration(group.within) && path.steps.length === 0) continue;
        const way: Way = { steps: path.steps, choices: path.choices, exit: "otherwise", ...group.within === undefined ? {} : { within: group.within } };
        const found = options.coverage?.find(item => item.decision === decision.id && item.way === describeWay(way));
        add({ inputCase: tag, condition: conditionOf(way, caseDescription), result: resultOf(path.value), examples: found !== undefined ? status[found.status] : options.coverage === undefined ? counted : "not measured" });
      }
    }
  }
  return rendered(rows);
}
