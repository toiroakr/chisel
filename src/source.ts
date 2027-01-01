// Gives a function its source: the transform below writes, beside every function of a file, its text and a way to read the names it uses, so `terms` (`lift.ts`) can read it.
// The functions themselves run as they were written. The parser is Vite's (oxc), which whoever runs Vitest has.
import { parseSync } from "vite";

export interface Written { readonly code: string; readonly file: string; readonly line: number; readonly scope: Readonly<Record<string, unknown>> }
const KEY = Symbol.for("chisel.source");
const store = globalThis as unknown as { [KEY]?: WeakMap<object, Written> & { of?: unknown } };
export const written: WeakMap<object, Written> = store[KEY] ??= new WeakMap<object, Written>();
(written as unknown as { note: unknown }).note = <F extends object>(fn: F, code: string, file: string, line: number, scope: Written["scope"], name?: string): F => {
  written.set(fn, { code, file, line, scope });
  // A function handed to a call takes no name from where it stands, so it is given the one it would have had.
  if (name !== undefined) Object.defineProperty(fn, "name", { value: name, configurable: true });
  return fn;
};

// eslint-disable-next-line @typescript-eslint/no-explicit-any
export type Ast = any;
export const isFunction = (node: Ast): boolean => node.type === "ArrowFunctionExpression" || node.type === "FunctionExpression" || node.type === "FunctionDeclaration";
const childrenOf = (node: Ast): [string, Ast][] => Object.entries(node).flatMap(([key, value]) =>
  Array.isArray(value) ? value.filter(item => item !== null && typeof item === "object" && "type" in item).map(item => [key, item] as [string, Ast])
    : value !== null && typeof value === "object" && "type" in value ? [[key, value] as [string, Ast]] : []);

// The names a function reads: every identifier in it that is no key, property or type. A name it declares itself is read before the scope is asked, so listing it does no harm but to fail to compile,
// which the caller avoids by leaving out what is declared inside.
function namesOf(fn: Ast): string[] {
  const read = new Set<string>(), declared = new Set<string>();
  const declare = (node: Ast): void => {
    if (node === null) return;
    if (node.type === "Identifier") declared.add(node.name);
    else if (node.type === "ObjectPattern") for (const property of node.properties) declare(property.type === "RestElement" ? property.argument : property.value);
    else if (node.type === "ArrayPattern") node.elements.forEach(declare);
    else if (node.type === "AssignmentPattern") declare(node.left);
    else if (node.type === "RestElement") declare(node.argument);
  };
  const visit = (node: Ast): void => {
    // `import.meta`, `new.target`.
    if (node.type === "MetaProperty") return;
    if (isFunction(node)) { node.params.forEach(declare); if (node.id) declared.add(node.id.name); }
    if (node.type === "VariableDeclarator") declare(node.id);
    if (node.type === "Identifier") { read.add(node.name); return; }
    for (const [key, child] of childrenOf(node)) {
      if (child.type.startsWith("TS") && !["TSAsExpression", "TSNonNullExpression", "TSSatisfiesExpression"].includes(child.type)) continue;
      if (key === "typeAnnotation" || key === "returnType" || key === "typeParameters" || key === "typeArguments") continue;
      if ((key === "property" || key === "key") && !node.computed && !(node.type === "Property" && node.shorthand)) continue;
      visit(child);
    }
  };
  visit(fn);
  // A name declared somewhere inside and read elsewhere from outside is left out: `terms` then says that it cannot see it.
  return [...read].filter(name => !declared.has(name) && name !== "undefined" && name !== "arguments");
}

// The name JavaScript gives a function with none of its own, from where it stands.
function nameGiven(parent: Ast, key: string): string | undefined {
  const plain = (node: Ast): string | undefined => node?.type === "Identifier" ? node.name : undefined;
  if (parent?.type === "VariableDeclarator" && key === "init") return plain(parent.id);
  if ((parent?.type === "AssignmentPattern" || parent?.type === "AssignmentExpression") && key === "right") return plain(parent.left);
  if ((parent?.type === "Property" || parent?.type === "PropertyDefinition") && key === "value" && !parent.computed) return parent.key.type === "PrivateIdentifier" ? `#${parent.key.name}` : parent.key.type === "Literal" ? String(parent.key.value) : plain(parent.key);
  return parent?.type === "ExportDefaultDeclaration" ? "default" : undefined;
}

export function attach(code: string, file: string): string {
  const { program, errors } = parseSync(file, code);
  if (errors.length > 0) return code;
  const edits: { at: number; text: string; order: number }[] = [];
  const line = (at: number) => code.slice(0, at).split("\n").length;
  const visit = (node: Ast, parent: Ast, key: string): void => {
    const method = parent !== undefined && (parent.type === "MethodDefinition" || (parent.type === "Property" && (parent.method || parent.kind !== "init")));
    if (isFunction(node) && !node.async && !node.generator && !method && node.body !== null) {
      const names = namesOf(node), named = node.type !== "FunctionDeclaration" && node.id == null ? nameGiven(parent, key) : undefined;
      const args = `, ${JSON.stringify(code.slice(node.start, node.end))}, ${JSON.stringify(file)}, ${line(node.start)}, {${names.map(name => `get ${name}() { return ${name}; }`).join(", ")}}${named === undefined ? "" : `, ${JSON.stringify(named)}`})`;
      // The function is answered where the store does not stand yet: Vitest moves `vi.mock` and `vi.hoisted`, with the functions they are handed, above everything else.
      const note = `(globalThis[Symbol.for("chisel.source")] ?? { note: fn => fn }).note(`;
      if (node.type === "FunctionDeclaration") edits.push({ at: parent.type.startsWith("Export") ? parent.end : node.end, text: node.id ? `;${note}${node.id.name}${args};` : "", order: node.start });
      else edits.push({ at: node.start, text: `(${note}`, order: -node.start }, { at: node.end, text: `${args})`, order: node.start });
    }
    for (const [childKey, child] of childrenOf(node)) visit(child, node, childKey);
  };
  visit(program, undefined, "");
  // Inner functions close before the ones around them.
  edits.sort((a, b) => b.at - a.at || a.order - b.order);
  let out = code;
  for (const { at, text } of edits) out = out.slice(0, at) + text + out.slice(at);
  // The store must stand before the first function is noted, whichever file is loaded first.
  const [, first = "", body = ""] = /^(#![^\n]*\n)?([^]*)$/.exec(out)!;
  return `${first}globalThis[Symbol.for("chisel.source")] ??= Object.assign(new WeakMap(), { note(fn, code, file, line, scope, name) { this.set(fn, { code, file, line, scope }); if (name !== undefined) Object.defineProperty(fn, "name", { value: name, configurable: true }); return fn; } });${body}`;
}

// A Vite and Vitest plugin: gives the source of the functions of every file that writes a plain machine, and of those `include` names (helpers the machine calls).
export function source(options: { readonly include?: readonly (string | RegExp)[] } = {}) {
  return {
    name: "chisel-source", enforce: "pre" as const,
    transform(code: string, id: string) {
      const file = id.split("?")[0]!.replaceAll("\\", "/");
      if (!/\.(?:[cm]?[jt]s|[jt]sx)$/.test(file) || file.includes("/node_modules/")) return undefined;
      const asked = options.include?.some(pattern => typeof pattern === "string" ? file.endsWith(pattern) : file.search(pattern) >= 0) ?? false;
      if (!asked && !/from\s*["'](?:@toiroakr\/chisel\/plain|[./]+src\/plain(?:\.js)?)["']/.test(code)) return undefined;
      return { code: attach(code, file), map: null };
    },
  };
}
