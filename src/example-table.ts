import { deepEqual } from "./equal.js";
import { formatTypeScriptValue } from "./codegen.js";
import { isTodo } from "./behavior.js";
import { positiveLimit } from "./machine.js";
import { isVariantsSchema, tagOf } from "./schema.js";
import type { ExampleSet } from "./specification.js";
import type { AnyBehavior } from "./behavior.js";

export interface ExampleSection {
  readonly inputCase: string;
  // Fields that take the same value in every row of the case, written once.
  readonly constants: Readonly<Record<string, string>>;
  // Fields that change from row to row, in the order they first appear.
  readonly columns: readonly string[];
  // `[row name, ...one cell for each column]`; a field a row leaves out is a dash.
  readonly rows: readonly (readonly string[])[];
  // Rows whose answer is still a todo, so their `expect` cells are dashes.
  readonly owed: readonly { readonly row: string; readonly reason: string }[];
}

export interface ExampleTableOptions {
  // The most rows written; more are refused (200 by default).
  readonly maxRows?: number;
}

export interface ExampleTable {
  readonly sections: readonly ExampleSection[];
  readonly text: string;
}

const isPlain = (value: unknown): value is Record<string, unknown> => {
  if (value === null || typeof value !== "object" || Array.isArray(value)) return false;
  const prototype = Object.getPrototypeOf(value);
  return prototype === Object.prototype || prototype === null;
};

// A key that is not an identifier is written in brackets, so `given["a.b"]` and `given.a.b` (a record inside a record) are two different columns.
const keyAt = (key: string): string => /^[\p{ID_Start}_$][\p{ID_Continue}$]*$/u.test(key) ? `.${key}` : `[${JSON.stringify(key)}]`;

// A record is taken apart into one entry for each leaf (`given.address.city`); a decimal, a date, a list and anything else that is not a plain record is a leaf.
function flatten(value: unknown, path: string, into: Map<string, unknown>): void {
  if (isPlain(value) && Object.keys(value).length > 0) {
    for (const [key, item] of Object.entries(value)) flatten(item, `${path}${keyAt(key)}`, into);
    return;
  }
  into.set(path, value);
}

// The formatter's layout is collapsed to one line outside the quoted strings, so a string keeps its own spaces and brackets.
const written = (value: unknown): string =>
  formatTypeScriptValue(value)
    .split(/("(?:[^"\\]|\\.)*")/)
    .map((piece, index) => index % 2 === 1 ? piece : piece.replace(/\s+/g, " ").replace(/([[{]) /g, "$1").replace(/,? ([\]}])/g, "$1"))
    .join("")
    .trim();

const oneLine = (text: string): string => text.replace(/\r\n|\r|\n/g, "<br>");

const escaped = (text: string): string => oneLine(text.replace(/\\/g, "\\\\").replace(/\|/g, "\\|"));

// The example rows of a behavior as one table for each case of the input: only the fields that change from row to row are columns, and a field with one value in every row is written once above the table.
export function exampleTable<B extends AnyBehavior>(examples: ExampleSet<B>, options: ExampleTableOptions = {}): ExampleTable {
  const maxRows = positiveLimit(options.maxRows, 200, "maxRows");
  if (examples.rows.length > maxRows) throw new Error(`${examples.behavior.name} has ${examples.rows.length} example rows, more than ${maxRows}, so the table is not written; raise maxRows (--max-nodes) or tabulate a smaller set`);
  const input = examples.behavior.input;
  if (!isVariantsSchema(input)) throw new Error(`${examples.behavior.name} does not take a sum of cases, so its rows are not grouped`);
  const discriminant = `given${keyAt(String(input.discriminant))}`;
  const byCase = new Map<string, { name: string; cells: Map<string, unknown>; owed: string | undefined }[]>();
  for (const row of examples.rows) {
    const tag = tagOf(input, row.given) ?? "unknown";
    const cells = new Map<string, unknown>();
    flatten(row.given, "given", cells);
    cells.delete(discriminant);
    let owed: string | undefined;
    if (isTodo(row.expect)) owed = row.expect.reason;
    else flatten(row.expect, "expect", cells);
    byCase.set(tag, [...byCase.get(tag) ?? [], { name: row.name, cells, owed }]);
  }
  const sections: ExampleSection[] = [];
  for (const [inputCase, rows] of byCase) {
    // A case with one row has nothing to compare, so every field is a column; "same in every row" is said only of two rows or more.
    // The inputs come before the answer, each in the order its field first appears.
    const paths = [...new Set(rows.flatMap(row => [...row.cells.keys()]))].sort((a, b) => Number(a.startsWith("expect")) - Number(b.startsWith("expect")));
    const constants: Record<string, string> = {};
    const columns: string[] = [];
    for (const path of paths) {
      const first = rows[0]?.cells.get(path);
      // A field a row leaves out (an answer still a todo) is not the same in every row, so it stays a column with a dash.
      const same = rows.length > 1 && rows.every(row => row.cells.has(path) && deepEqual(row.cells.get(path), first));
      if (same) constants[path] = written(first);
      else columns.push(path);
    }
    sections.push({
      inputCase, constants, columns,
      rows: rows.map(row => [row.name, ...columns.map(path => row.cells.has(path) ? written(row.cells.get(path)) : "—")]),
      owed: rows.flatMap(row => row.owed === undefined ? [] : [{ row: row.name, reason: row.owed }]),
    });
  }
  if (sections.length === 0) return { sections, text: "no example rows\n" };
  const blocks = sections.map(section => {
    const lines = [`### ${oneLine(section.inputCase)}`, ""];
    const constants = Object.entries(section.constants);
    if (constants.length > 0) lines.push(`Same in every row: ${constants.map(([path, value]) => `${path} = ${value}`).join(", ")}`, "");
    lines.push(`| ${["row", ...section.columns].map(escaped).join(" | ")} |`, `| ${["---", ...section.columns.map(() => "---")].join(" | ")} |`);
    for (const row of section.rows) lines.push(`| ${row.map(escaped).join(" | ")} |`);
    if (section.owed.length > 0) lines.push("", `Answer not written: ${section.owed.map(item => `${oneLine(item.row)} (${oneLine(item.reason)})`).join(", ")}`);
    return `${lines.join("\n")}\n`;
  });
  return { sections, text: blocks.join("\n") };
}
