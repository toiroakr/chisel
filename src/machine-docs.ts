// The Markdown page `chisel docs` writes for a machine specification. It reads only what the declarations already hold (the schemas,
// their descriptions and enum labels, the names and conditions of the properties, their notes) and is imported by the CLI only.
import type { MachineSpecification } from "./machine-check.js";
import { describeLiteral, describeRule } from "./rule.js";
import type { Rule } from "./rule.js";
import { isRule } from "./guard-scope.js";
import { decimalLabel } from "./schema.js";
import type { AnySchema, DecimalSchema } from "./schema.js";
import type { LawNotes } from "./world.js";

interface Field {
  readonly path: string;
  readonly type: string;
  readonly allowed: string;
  readonly description: string;
}

// A machine may list hundreds of thousands of starts; the page names this many and says how many it left out.
export const INITIAL_STATES_LISTED = 50;

const escape = (text: string): string => text.replaceAll("|", "\\|").replaceAll("\n", " ");
const json = (value: unknown): string => JSON.stringify(value, (_key, item) => typeof item === "bigint" ? String(item) : item) ?? String(value);
const code = (text: string): string => `\`${text.replaceAll("`", "'")}\``;

const isReadable = (holds: unknown): holds is Rule => isRule(holds) || (holds as { kind?: unknown } | null)?.kind === "relation";
const conditionOf = (holds: unknown): string => isReadable(holds) ? code(describeRule(holds)) : "a model expression, not printed";

// A leaf's own type and the values it allows; a container's contents are listed as fields of their own.
function leafOf(schema: AnySchema): { readonly type: string; readonly allowed: string[] } {
  const rules = schema.invariants.map(rule => code(describeRule(rule)));
  switch (schema.kind) {
    case "decimal": return { type: decimalLabel(schema as DecimalSchema), allowed: rules };
    case "enum": {
      const labels = (schema as { labels?: Readonly<Record<string, string>> }).labels ?? {};
      const values = (schema as unknown as { values: readonly unknown[] }).values;
      return { type: "enum", allowed: [...values.map(value => `${code(describeLiteral(value))}${labels[String(value)] === undefined ? "" : ` (${labels[String(value)]})`}`), ...rules] };
    }
    case "literal": return { type: "literal", allowed: [code(describeLiteral((schema as unknown as { value: unknown }).value)), ...rules] };
    case "boolean": return { type: "boolean", allowed: ["true", "false", ...rules] };
    default: return { type: schema.kind, allowed: rules };
  }
}

function fieldsOf(schema: AnySchema, path: string, optional = false): Field[] {
  const description = schema.description ?? "";
  const suffix = optional ? " (may be left out)" : "";
  switch (schema.kind) {
    case "object": {
      const shape = (schema as unknown as { shape: Readonly<Record<string, AnySchema>> }).shape;
      const inner = Object.entries(shape).flatMap(([key, field]) => fieldsOf(field, path === "" ? key : `${path}.${key}`));
      const own = schema.invariants.map(rule => code(describeRule(rule))).join(", ");
      return path === "" && own === "" ? inner : [{ path, type: `object${suffix}`, allowed: own, description: path === "" ? "" : description }, ...inner];
    }
    case "optional": {
      const inner = (schema as unknown as { schema: AnySchema }).schema;
      return fieldsOf(description === "" ? inner : { ...inner, description } as AnySchema, path, true);
    }
    case "array": {
      const element = (schema as unknown as { element: AnySchema }).element;
      const own = schema.invariants.map(rule => code(describeRule(rule))).join(", ");
      return [{ path, type: `array${suffix}`, allowed: own, description }, ...fieldsOf(element, `${path}[]`)];
    }
    case "record": {
      const value = (schema as unknown as { value: AnySchema }).value;
      const own = schema.invariants.map(rule => code(describeRule(rule))).join(", ");
      return [{ path, type: `record${suffix}`, allowed: own, description }, ...fieldsOf(value, `${path}{}`)];
    }
    case "variants": {
      const { discriminant, variants } = schema as unknown as { discriminant: string; variants: Readonly<Record<string, AnySchema>> };
      const tags = Object.keys(variants);
      return [{ path, type: `one of ${tags.map(code).join(", ")}, told apart by ${code(discriminant)}${suffix}`, allowed: schema.invariants.map(rule => code(describeRule(rule))).join(", "), description },
        ...tags.flatMap(tag => fieldsOf(variants[tag]!, `${path}@${tag}`))];
    }
    default: {
      const leaf = leafOf(schema);
      return [{ path, type: `${leaf.type}${suffix}`, allowed: leaf.allowed.join(", "), description }];
    }
  }
}

function table(fields: readonly Field[]): string[] {
  const described = fields.some(field => field.description !== "");
  const head = ["Field", "Type", "Allowed values", ...(described ? ["Description"] : [])];
  return [`| ${head.join(" | ")} |`, `| ${head.map(() => "---").join(" | ")} |`,
    ...fields.map(field => `| ${[escape(code(field.path === "" ? "(the value)" : field.path)), escape(field.type), escape(field.allowed === "" ? "any" : field.allowed), ...(described ? [escape(field.description)] : [])].join(" | ")} |`)];
}

const notesOf = (law: LawNotes): string[] => [
  ...(law.description === undefined ? [] : [`  - Description: ${law.description}`]),
  ...(law.authority === undefined ? [] : [`  - Authority: ${law.authority}`]),
  ...(law.limits === undefined ? [] : [`  - Limits: ${law.limits}`]),
];

export function machineDocs(specification: MachineSpecification<unknown, unknown>): string {
  const { machine } = specification;
  const lines: string[] = [`# ${specification.name}`, ""];
  if (machine.description !== undefined) lines.push(machine.description, "");
  if (machine.name !== specification.name) lines.push(`Machine: ${code(machine.name)}`, "");

  lines.push("## State", "");
  if (machine.state.description !== undefined) lines.push(machine.state.description, "");
  lines.push(...table(fieldsOf(machine.state, "")), "");
  lines.push("Initial states:", "", ...machine.initialFrom === undefined ? [...machine.initial.slice(0, INITIAL_STATES_LISTED).map(state => `- ${code(json(state))}`),
    ...(machine.initial.length > INITIAL_STATES_LISTED ? [`- … ${machine.initial.length - INITIAL_STATES_LISTED} more not listed (${machine.initial.length} initial states in all, the first ${INITIAL_STATES_LISTED} shown)`] : [])] : [machine.initialFrom.build !== undefined ? "- made by a function of the values drawn from the schema `initialFrom`, some of which it may pass over" : "- drawn from the schema `initialFrom`" + (machine.initialFrom.where === undefined ? "" : ` that meets ${conditionOf(machine.initialFrom.where)}`)], "");

  lines.push("## Commands", "");
  const command = machine.command as AnySchema;
  if (command.kind === "variants") {
    const { discriminant, variants } = command as unknown as { discriminant: string; variants: Readonly<Record<string, AnySchema>> };
    lines.push(`Told apart by ${code(discriminant)}.`, "");
    for (const [tag, schema] of Object.entries(variants)) {
      const requires = (specification.requires as Readonly<Record<string, unknown>>)[tag];
      lines.push(`### ${tag}`, "");
      if (schema.description !== undefined) lines.push(schema.description, "");
      const fields = fieldsOf(schema, "");
      lines.push(...(fields.length === 0 ? ["No fields."] : table(fields)), "");
      lines.push(`Precondition (${code("$.state")} is the state before the command, ${code("$.command")} the command): ${requires === undefined ? "none declared" : conditionOf(requires)}`, "");
    }
  } else lines.push(...table(fieldsOf(command, "")), "");

  const section = (title: string, items: readonly string[]) => { if (items.length > 0) lines.push(`## ${title}`, "", ...items, ""); };
  section("Invariants", specification.invariants.flatMap(item => [`- ${code(item.name)}: ${conditionOf(item.holds)}`, ...notesOf(item)]));
  section("Transitions", specification.transitions.flatMap(item => [`- ${code(item.name)}: ${conditionOf(item.holds)}`, ...notesOf(item)]));
  if (machine.event !== undefined) lines.push("## Events", "", "What a command records.", "", ...table(fieldsOf(machine.event as AnySchema, "")), "");
  section("Event laws", (specification.events ?? []).map(item => `- ${code(item.name)}: ${conditionOf(item.holds)}`));
  section("Goals", specification.reaches.flatMap(item => [`- ${code(item.name)}: some run reaches ${conditionOf(item.holds)}`, ...notesOf(item)]));
  section("Liveness", specification.liveness.map(item => item.kind === "leadsTo"
    ? `- ${code(item.name)}: whenever ${conditionOf(item.premise)}, ${conditionOf(item.conclusion)} then or later`
    : `- ${code(item.name)}: ${item.kind} ${conditionOf(item.holds)}`));
  if (specification.terminal !== undefined) section("Terminal states", [`- ${conditionOf(specification.terminal)}`]);
  section("Fairness", [
    ...(specification.fair.length === 0 ? [] : [`- Weakly fair: ${specification.fair.map(code).join(", ")}`]),
    ...(specification.strongFair.length === 0 ? [] : [`- Strongly fair: ${specification.strongFair.map(code).join(", ")}`]),
  ]);
  return `${lines.join("\n").trimEnd()}\n`;
}
