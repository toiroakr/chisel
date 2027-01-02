// The checker takes time with the square of a module's text, and a list of states says the same records and lists over and over. Each value written out in
// more than one place is given a name of its own here, so that the text run is short; what it says is unchanged, and the module a report holds is as written.
const WORTH = 100_000;
const TOKEN = /"(?:[^"\\]|\\.)*"|<<|>>|\|->|[[\]{}(),]|[A-Za-z_][A-Za-z0-9_]*|\d+|\s+|\\[A-Za-z]+|[^]/gy;

interface Group { readonly open: string; readonly parts: (string | Value)[]; closed: boolean }
interface Value { readonly parts: readonly (string | Value)[]; readonly id: number; uses: number; name?: string }

export function sharedValues(source: string): string {
  if (source.length < WORTH) return source;
  const constants = /^CONSTANT Null\n/m.exec(source);
  if (constants === null || /\bShared\d/.test(source)) return source;
  const values = new Map<string, Value>(), order: Value[] = [];
  const top: Group = { open: "", parts: [], closed: false }, stack: Group[] = [top];
  const tokens = source.match(TOKEN) ?? [];
  // What follows a name decides whether it is the name of a field.
  const next = (at: number) => { let index = at + 1; while (/^\s/.test(tokens[index] ?? "")) index++; return tokens[index]; };
  const ENDS: Readonly<Record<string, string>> = { "[": "]", "<<": ">>", "{": "}", "(": ")" };
  for (const [at, token] of tokens.entries()) {
    const group = stack.at(-1)!;
    if (Object.hasOwn(ENDS, token)) { stack.push({ open: token, parts: [token], closed: true }); continue; }
    group.parts.push(token);
    if (group.open !== "" && token === ENDS[group.open]) {
      stack.pop();
      const outer = stack.at(-1)!;
      if (!group.closed) { outer.closed = false; for (const part of group.parts) outer.parts.push(part); continue; }
      // A list, or a record; what stands in brackets without a field is where a value is read.
      if (token === "]" ? !group.parts.includes("|->") : token !== ">>" || group.parts.length < 4) { for (const part of group.parts) outer.parts.push(part); continue; }
      const key = group.parts.map(part => typeof part === "string" ? part : `\u0000${part.id}\u0000`).join("");
      let value = values.get(key);
      if (value === undefined) { values.set(key, value = { parts: group.parts, id: values.size, uses: 0 }); order.push(value); }
      outer.parts.push(value);
      continue;
    }
    // A value is made of texts, numbers, truths, `Null` and the fields of records; anything else, such as a variable, is no value that can be named apart.
    if (!/^(?:"|\||,|-$|\d|\s|TRUE$|FALSE$|Null$)/.test(token) && next(at) !== "|->") group.closed = false;
  }
  if (stack.length !== 1) return source;
  for (const { parts } of [top, ...order]) for (const part of parts) if (typeof part !== "string") part.uses++;
  const text = (parts: readonly (string | Value)[]): string => parts.map(part => typeof part === "string" ? part : part.name ?? text(part.parts)).join("");
  const named: string[] = [];
  // A value is listed after those it holds, so each name is defined before it is read.
  for (const value of order) {
    if (value.uses < 2) continue;
    const written = text(value.parts);
    value.name = `Shared${named.length}`;
    named.push(`${value.name} == ${written}`);
  }
  const after = constants.index + constants[0].length, whole = text(top.parts);
  return whole.startsWith(source.slice(0, after)) ? `${whole.slice(0, after)}${named.join("\n")}\n${whole.slice(after)}` : source;
}
