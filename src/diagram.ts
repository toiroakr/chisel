import { domainOf } from "./domain.js";
import { commandSchemaOf, startingMachine, withinBounds } from "./machine-bounds.js";
import { startsOf } from "./initial.js";
import { deepEqual } from "./equal.js";
import { MachineLimitError, runMachineOutcomes, positiveLimit } from "./machine.js";
import type { MachineStep } from "./machine.js";
import { violationOf } from "./machine-check.js";
import type { MachineSpecification, NamedCondition } from "./machine-check.js";
import { checks as conditionHolds } from "./world.js";
import { textOf } from "./explain.js";
import { tagOf } from "./schema.js";
import type { AnySchema } from "./schema.js";
import { stateKeys } from "./state-key.js";
import type { IterationEntry } from "./model.js";
import { describeOperand, independentParts, isIteration, iterationEntries, iterationsOf, modelPaths, nodeOf, partLabel, partTemplate } from "./model.js";
import { describeLiteral, describeRule, describeTerm, isTerm, positionData } from "./rule.js";
import { DATA } from "./data.js";
import { dotStyle } from "./diagram-dot-style.js";
import { decimalLabel } from "./schema.js";
import type { DecimalSchema } from "./schema.js";
import { describeWay, WAY_LIMIT } from "./ways.js";
import type { Way } from "./ways.js";
import { refuseOlderKinds } from "./behavior.js";
import type { AnyImplementation } from "./behavior.js";
import type { RuleCoverage } from "./specification.js";

export interface DiagramOptions<State> {
  // Folds the states into the nodes drawn: two states with the same view are one node. A string is the node's text as it is; anything else is written as JSON.
  readonly view?: (state: State) => unknown;
  // The most nodes drawn (default 60); past it the diagram is refused, since a picture that large explains nothing.
  readonly maxNodes?: number;
  // The most states explored (default 10000), counted before the view folds them.
  readonly maxStates?: number;
  readonly domainLimit?: number;
  readonly maxCommands?: number;
  readonly maxOutcomes?: number;
  // Also list a command that leaves the state as it was, on the loop arrow of its box, marked `(no change)`.
  readonly showRefusals?: boolean;
  // The most characters of a condition written on an arrow (default: no limit, the whole condition). A longer one is cut at its first connective: the first field of its shortest case, then `and …` where more fields of that case follow, or `or …` where that case is complete and other cases follow; the `// guard` line of the arrow still holds the whole condition.
  readonly guardLimit?: number;
  // Where the legend goes in `text` (default "inline"): in the figure, left out ("none", or false), or alone as a diagram of its own ("only"). The result's `legend` holds that standalone legend whatever this says, so it can be drawn as a separate image beside the figure.
  readonly legend?: boolean | "inline" | "none" | "only";
  // The legend's wording, to replace the English default: `fields` is the line that says what the values in a box are.
  readonly legendText?: { readonly [Key in keyof typeof legendWords]?: string };
}

// The legend's English wording, by the keys `legendText` takes: what `chisel diagram --legend-words` prints for a translator to start from. `{fields}` in `fields` stands for the list of the box's fields, which only the machine knows.
export const legendWords = {
  plain: "a box is a state the machine reaches",
  initial: "a blue box is where the machine starts: the arrow from the dot enters it",
  terminal: "a green box is an end: no command moves the machine out of it",
  fields: "the values in a box are {fields}, in that order",
  arrow: "running the command named on an arrow moves the machine from the box the arrow leaves to the box it points to",
  guards: "the same command can lead to different boxes, and the bracket (or the lines under the command) says what must hold for this arrow",
  groups: "all of lists conditions that must all hold and any of lists conditions of which at least one must hold; a group inside a group is indented below it",
  definitions: "a name on an arrow is a condition of the specification, and the table of definitions says what it stands for",
  cut: "… as the last member of a group means more members of that group follow; the whole condition is in the // guard line of the arrow",
  counterexample: "counterexample N marks the arrows of the shortest way from the start to a red box, N being the order of the step",
  loop: "an arrow that leaves a box and returns to it lists the commands that leave that box as it is, one to a line; a bare command name is one that changed only what the view hides",
  loopsFailed: "the write (effect) of the command failed, and the machine stays in this box",
  loopsDied: "the process died, and the machine stays in this box",
  loopsUnchanged: "the command was accepted and changed nothing",
  stopped: "a dashed box is also reached when a write fails and the run stops there",
  violated: "a red box breaks a law",
} as const;

const NODE_COLUMNS = 24;
const LABEL_COLUMNS = 30;
const LOOP_COLUMNS = 40;

// A label broken at spaces into lines of at most `width` columns, joined by a dot line break (`\n` centres a line, `\l` aligns it left), the lines after the first led by `indent`. A mark in `keep` is never broken inside.
export function dotWrapped(text: string, width: number, indent: string, keep: readonly string[] = [], separator = "\\n"): string {
  const hold = "\u0000";
  let guarded = text;
  for (const mark of keep) guarded = guarded.split(mark).join(mark.replaceAll(" ", hold));
  const lines: string[] = [];
  let line = "";
  for (const word of guarded.split(" ")) {
    const lead = lines.length === 0 ? "" : indent;
    if (line !== "" && widthOf(`${line} ${word}`) > width) { lines.push(line); line = `${indent}${word}`; continue; }
    line = line === "" ? `${lead}${word}` : `${line} ${word}`;
  }
  lines.push(line);
  return lines.join(separator).replaceAll(hold, " ");
}

// The boxes in the last rank of the drawing. Graphviz ranks a box by the longest way to it from a start and draws an arrow back along its own way against the flow, so that arrow is left out of the count. A loop in that rank hangs below its box, where no arrow comes in or goes out.
export function deepestBoxes(count: number, arrows: readonly { readonly from: number; readonly to: number }[], starts: readonly number[]): Set<number> {
  const leaving: number[][] = Array.from({ length: count }, () => []);
  for (const { from, to } of arrows) leaving[from]!.push(to);
  const unseen = 0, onWay = 1, done = 2;
  const state = new Array<number>(count).fill(unseen);
  const forward: number[][] = Array.from({ length: count }, () => []);
  const finished: number[] = [];
  for (const start of starts) {
    if (state[start] !== unseen) continue;
    state[start] = onWay;
    const stack: [number, number][] = [[start, 0]];
    while (stack.length > 0) {
      const top = stack[stack.length - 1]!;
      const next = leaving[top[0]]![top[1]];
      if (next === undefined) { state[top[0]] = done; finished.push(top[0]); stack.pop(); continue; }
      top[1]++;
      if (state[next] === onWay) continue;
      forward[top[0]]!.push(next);
      if (state[next] === unseen) { state[next] = onWay; stack.push([next, 0]); }
    }
  }
  const rank = new Array<number>(count).fill(0);
  for (const node of finished.reverse()) for (const next of forward[node]!) rank[next] = Math.max(rank[next]!, rank[node]! + 1);
  const last = Math.max(0, ...finished.map(node => rank[node]!));
  return new Set(last === 0 ? [] : finished.filter(node => rank[node] === last));
}

// Every line of a label with a space on each side, for the label does not touch the line it sits beside: Graphviz has no padding for an edge label.
export function dotPadded(label: string): string {
  // A backslash takes the character after it with it, so the second of a doubled backslash is never read as the start of a break; a split on `\\n` cannot tell the two apart.
  let padded = "";
  let line = "";
  const flush = (): void => { if (line !== "") padded += ` ${line} `; line = ""; };
  for (let at = 0; at < label.length; at += label[at] === "\\" ? 2 : 1) {
    const next = label[at + 1];
    if (label[at] === "\\" && (next === "n" || next === "l")) { flush(); padded += `\\${next}`; continue; }
    line += label[at] === "\\" ? label[at]! + (next ?? "") : label[at]!;
  }
  flush();
  return padded;
}

// Graphviz stops reading a comment line of some tens of thousands of characters, so a long condition is written as several comment lines that join back into it.
export function dotCommentLines(text: string, width = 2000): string[] {
  const lines: string[] = [];
  // A line break inside the text would end the comment and let the rest be read as DOT, so each physical line is a comment of its own.
  for (const physical of text.split(/\r\n|[\r\n\u2028\u2029]/)) {
    for (let at = 0; at === 0 || at < physical.length; at += width) lines.push(`    // ${physical.slice(at, at + width)}`);
  }
  return lines;
}

const GUARD_SOURCE_LIMIT = 20000;
// A guard longer than the limit the caller gives is cut at its first connective, and the marker says what follows: `and …` more fields of the shortest condition, or `or …` other conditions once it is complete.
const GUARD_KEPT_FIELDS = 1;
const GUARD_DEPTH = 12;

// The leaves of a value as dotted paths with their JSON text, in the order the value declares them.
function leavesOf(value: unknown, path: string, into: Map<string, string>): void {
  if (value !== null && typeof value === "object" && !Array.isArray(value) && Object.getPrototypeOf(value) === Object.prototype) {
    for (const [key, item] of Object.entries(value)) leavesOf(item, path === "" ? key : `${path}.${key}`, into);
    return;
  }
  into.set(path, typeof value === "string" ? value : json(value));
}

// How a condition on one leaf of the state or command reads: `path = value`, or in the model's words where the schema gives them.
// With `raw`, a value that an enum label words is followed by the value itself in brackets, for the whole condition on the `// guard` line.
type GuardWords = (path: string, values: readonly (string | typeof ABSENT)[], raw?: boolean) => string;

interface Taken { readonly leaves: Map<string, string>; readonly edge: number; readonly source: unknown; readonly key: string }

// One condition of a guard: the field at `path` holds one of `values`.
interface Literal { readonly path: string; readonly values: readonly (string | typeof ABSENT)[] }

// A field the state does not hold (an optional left out) is its own value, apart from any text it may hold.
const ABSENT = Symbol("absent");

// A decision tree over the full state and command: each split is a field, each leaf the one arrow taken there. It reads off, per arrow, the conditions that lead to it. Undefined where two sources alike in every field took different arrows (the model is not decided by the state), or where the tree grows past its depth.
function guardTree(items: readonly Taken[], depth: number): Map<number, Literal[][]> | undefined {
  const edges = [...new Set(items.map(item => item.edge))];
  if (edges.length === 1) return new Map([[edges[0]!, [[]]]]);
  if (depth === 0) return undefined;
  const paths = [...new Set(items.flatMap(item => [...item.leaves.keys()]))].filter(path => new Set(items.map(item => item.leaves.get(path))).size > 1);
  let best: { path: string; groups: Map<string | typeof ABSENT, Taken[]>; mixed: number } | undefined;
  for (const path of paths) {
    const groups = new Map<string | typeof ABSENT, Taken[]>();
    for (const item of items) {
      const value = item.leaves.get(path) ?? ABSENT;
      groups.set(value, [...groups.get(value) ?? [], item]);
    }
    const mixed = [...groups.values()].filter(group => new Set(group.map(item => item.edge)).size > 1).reduce((sum, group) => sum + group.length, 0);
    if (best === undefined || mixed < best.mixed) best = { path, groups, mixed };
    if (mixed === 0) break;
  }
  if (best === undefined) return undefined;
  const result = new Map<number, Literal[][]>();
  const pure = new Map<number, (string | typeof ABSENT)[]>();
  for (const [value, group] of best.groups) {
    const sub = guardTree(group, depth - 1);
    if (sub === undefined) return undefined;
    for (const [edge, clauses] of sub) {
      if (clauses.length === 1 && clauses[0]!.length === 0) { pure.set(edge, [...pure.get(edge) ?? [], value]); continue; }
      result.set(edge, [...result.get(edge) ?? [], ...clauses.map((clause): Literal[] => [{ path: best!.path, values: [value] }, ...clause])]);
    }
  }
  for (const [edge, values] of pure) result.set(edge, [...result.get(edge) ?? [], [{ path: best.path, values } satisfies Literal]]);
  return result;
}


const holdsAt = (literal: Literal, item: Taken): boolean => literal.values.includes(item.leaves.get(literal.path) ?? ABSENT);
const matches = (clause: readonly Literal[], item: Taken): boolean => clause.every(literal => holdsAt(literal, item));

// The decision tree splits on one field after another and keeps a condition on a field it split on even where the arrow does not turn on it. A condition is cut to what the sources of the other arrows need: a literal is dropped while no source of another arrow still satisfies the clause, and a clause whose sources another clause already covers is dropped.
function minimal(clauses: readonly Literal[][], own: readonly Taken[], others: readonly Taken[]): Literal[][] {
  const pruned = clauses.map(clause => {
    const kept = [...clause];
    for (let index = kept.length - 1; index >= 0 && kept.length > 1; index -= 1) {
      const without = kept.filter((_, at) => at !== index);
      if (!others.some(item => matches(without, item))) kept.splice(index, 1);
    }
    return kept;
  });
  const covered = (clause: readonly Literal[]): Set<Taken> => new Set(own.filter(item => matches(clause, item)));
  const ranked = pruned.map(clause => ({ clause, covers: covered(clause) })).sort((a, b) => b.covers.size - a.covers.size);
  const result: Literal[][] = [];
  const done = new Set<Taken>();
  for (const { clause, covers } of ranked) {
    if (![...covers].some(item => !done.has(item))) continue;
    result.push(clause);
    covers.forEach(item => done.add(item));
  }
  return result;
}

// The literals of a clause that keep the arrow apart from the others, most decisive first: the one whose field takes the fewest values (a field with two values is a plain either/or, where one with dozens of values only happens to rule the others out), then the one that rules out the most sources of other arrows leads, and as many follow as the cut keeps, so what is written is a condition that tells this arrow from the others and not the first fields the clause happens to name.
function decisive(clause: readonly Literal[], others: readonly Taken[], most: number, own: readonly Taken[] = []): Literal[] {
  const left = new Set(others);
  const valuesAt = new Map<string, number>();
  for (const literal of clause) valuesAt.set(literal.path, new Set([...own, ...others].map(item => item.leaves.get(literal.path) ?? ABSENT)).size);
  const chosen: Literal[] = [];
  const pool = [...clause];
  while (pool.length > 0 && chosen.length < most) {
    let bestAt = 0;
    let bestOut = -1;
    pool.forEach((literal, at) => {
      const out = [...left].filter(item => !holdsAt(literal, item)).length;
      const values = valuesAt.get(literal.path)!;
      const bestValues = bestOut < 0 ? Infinity : valuesAt.get(pool[bestAt]!.path)!;
      if (values < bestValues || (values === bestValues && out > bestOut)) { bestOut = out; bestAt = at; }
    });
    const [literal] = pool.splice(bestAt, 1);
    chosen.push(literal!);
    for (const item of [...left]) if (!holdsAt(literal!, item)) left.delete(item);
  }
  return chosen.sort((a, b) => clause.indexOf(a) - clause.indexOf(b));
}

// A condition as a structure: a group is a heading, `all of` or `any of`, and one member to a line, a group inside a group indented below it. A condition of one member is no group: it stays on the command's line, `command [member]`.
type Shape = string | { readonly kind: "all" | "any"; readonly members: readonly Shape[] };

const MORE = "…";

// The lines of a condition, the first the heading of its group; a condition of one member is that one line. `more` says members of the top group were left out.
function writtenOf(clauses: readonly (readonly string[])[], more: boolean): string[] {
  const members: Shape[] = clauses.map((literals): Shape => literals.length === 1 ? literals[0]! : { kind: "all", members: literals });
  const top: Shape = members.length === 1 && !more ? members[0]! : { kind: "any", members: more ? [...members, MORE] : members };
  const lines = (shape: Shape): string[] => typeof shape === "string" ? [shape] : [`${shape.kind} of`, ...shape.members.flatMap(member => lines(member).map(line => `  ${line}`))];
  return lines(top);
}

// How a guard is written after the command: ` [member]` for a condition of one member, otherwise the member lines are written under it.
const inlineOf = (lines: readonly string[]): string => lines.length === 1 ? ` [${lines[0]}]` : "";
const underOf = (lines: readonly string[]): readonly string[] => lines.length === 1 ? [] : lines;

// What the arrows of one box and one command amount to: how many states and commands they were drawn from, how many each takes, and whether the conditions as drawn hold for exactly one arrow of each of them.
export interface ArrowCheck {
  readonly from: string;
  readonly command: string;
  readonly states: number;
  readonly arrows: readonly { readonly to: string; readonly states: number }[];
  // States and commands for which the conditions drawn on two or more arrows hold, with one of them.
  readonly overlap: { readonly count: number; readonly example?: string };
  // States and commands for which no drawn condition holds, with one of them.
  readonly uncovered: { readonly count: number; readonly example?: string };
  readonly status: "checked" | "not checked";
  readonly reason?: string;
}

interface Arrows {
  readonly guards: Map<Edge, Guard>;
  readonly checks: ArrowCheck[];
  readonly notes: string[];
}

// Arrows that leave one box with one command and arrive at different boxes: a guard says which fields of the whole state and command, including what the view hides, decide between them, the way a statechart writes `event [guard]`. A name the specification gave a condition (`named`) is one more field, true or false, and the arrows are told apart by names alone where they can be.
function guardsOf(edges: readonly Edge[], sources: readonly Map<string, unknown>[], shown: readonly Edge[], say: GuardWords, limit: number, conditions: readonly NamedCondition[], boxes: readonly string[], sourceLimit: number): Arrows {
  const visible = new Set(shown);
  const groups = new Map<string, number[]>();
  edges.forEach((edge, index) => {
    if (!visible.has(edge)) return;
    const key = JSON.stringify([edge.from, edge.command, edge.text]);
    groups.set(key, [...groups.get(key) ?? [], index]);
  });
  const guards = new Map<Edge, Guard>();
  const checks: ArrowCheck[] = [];
  const notes: string[] = [];
  const stated = (item: Taken): string => {
    const source = item.source as { state: unknown; command: unknown };
    const command = source.command !== null && typeof source.command === "object" && Object.keys(source.command).length > 1 ? `, command ${compact(source.command)}` : "";
    // A note is one comment line in the CLI's output, so a line break in a string value is written out.
    return `${compact(source.state)}${command}`.replace(/\r\n|[\r\n\u2028\u2029]/g, "\\n");
  };
  for (const members of groups.values()) {
    if (members.length < 2) continue;
    const head = { from: boxes[edges[members[0]!]!.from]!, command: edges[members[0]!]!.text };
    const unchecked = (reason: string, states: number): void => {
      checks.push({ ...head, states, arrows: [], overlap: { count: 0 }, uncovered: { count: 0 }, status: "not checked", reason });
      notes.push(`${head.command} from ${head.from}: the arrows were not checked for overlap or gaps, ${reason}`);
    };
    const stayingOf = edges.flatMap((other, index) => other.noChange && other.from === edges[members[0]!]!.from && other.command === edges[members[0]!]!.command && other.text === `${edges[members[0]!]!.text} (no change)` ? [index] : []);
    if ([...members, ...stayingOf].some(index => sources[index]!.size >= sourceLimit)) { unchecked(`more than ${sourceLimit} states and commands lead along one of them`, 0); continue; }
    const taken = (index: number, key: string, source: unknown): Taken => {
      const leaves = new Map<string, string>();
      const { state, command } = source as { state: unknown; command: unknown };
      for (const condition of conditions) leaves.set(`condition.${condition.name}`, conditionHolds(condition.holds, { state, command }) ? "true" : "false");
      leavesOf(source, "", leaves);
      return { leaves, edge: index, source, key };
    };
    const all: Taken[] = members.flatMap(index => [...sources[index]!.entries()].map(([key, source]) => taken(index, key, source)));
    const states = new Set(all.map(item => item.key)).size;
    let items = all;
    let tree: Map<number, Literal[][]> | undefined;
    const onlyNamed = (item: Taken): Taken => ({ ...item, leaves: new Map([...item.leaves].filter(([path]) => path.startsWith("condition."))) });
    let namesOnly = false;
    if (conditions.length > 0) {
      const named = all.map(onlyNamed);
      tree = guardTree(named, GUARD_DEPTH);
      if (tree !== undefined) { items = named; namesOnly = true; }
    }
    tree ??= guardTree(items, GUARD_DEPTH);
    if (tree === undefined) { unchecked("the same state and command lead to different boxes, or the difference is deeper than the conditions can be written", states); continue; }
    const text = (literals: readonly Literal[], raw = false): string[] => literals.map(literal => literal.path.startsWith("condition.") ? say(literal.path, literal.values, raw) : say(literal.path, literal.values, raw).replace(/^state\./, ""));
    const shownClauses = new Map<number, Literal[][]>();
    for (const index of members) {
      const own = items.filter(item => item.edge === index);
      const others = items.filter(item => item.edge !== index);
      const clauses = minimal(tree.get(index) ?? [], own, others);
      if (clauses.length === 0) continue;
      const ranked = clauses.map(clause => ({ clause, texts: text(clause) })).sort((a, b) => a.texts.join(" and ").length - b.texts.join(" and ").length);
      const flat = (texts: readonly (readonly string[])[]): number => texts.map(item => item.join(" and ")).join(" or ").length;
      const full = writtenOf(ranked.map(item => item.texts), false);
      const raw = writtenOf(ranked.map(item => text(item.clause, true)), false);
      if (flat(ranked.map(item => item.texts)) <= limit) { guards.set(edges[index]!, { shown: full, full, raw, shownClauses: ranked.map(item => item.clause), fullClauses: ranked.map(item => item.clause) }); shownClauses.set(index, ranked.map(item => item.clause)); continue; }
      // A condition too long is cut at a group boundary: the whole clauses that fit, the first of them reduced to its most decisive field where it alone is too long, and a `…` member in each group that lost members.
      const kept: { literals: Literal[]; texts: string[] }[] = [];
      let used = 0;
      let dropped = false;
      for (const [at, item] of ranked.entries()) {
        const length = item.texts.join(" and ").length + (at > 0 ? 4 : 0);
        if (at === 0 && item.texts.join(" and ").length > limit) {
          const literals = decisive(item.clause, others, GUARD_KEPT_FIELDS, own);
          kept.push({ literals, texts: literals.length < item.clause.length ? [...text(literals), MORE] : text(literals) });
          dropped = ranked.length > 1;
          break;
        }
        if (at > 0 && used + length > limit) { dropped = true; break; }
        kept.push({ literals: item.clause, texts: item.texts });
        used += length;
      }
      const written = writtenOf(kept.map(item => item.texts), dropped);
      const keptClauses = kept.map(item => item.literals);
      guards.set(edges[index]!, { shown: written, full, raw, shownClauses: keptClauses, fullClauses: ranked.map(item => item.clause) });
      shownClauses.set(index, keptClauses);
    }
    const counts = members.map(index => ({ index, states: items.filter(item => item.edge === index).length }));
    const overlapped: { item: Taken; arrows: number[] }[] = [];
    const left: Taken[] = [];
    const seenKeys = new Set<string>();
    const seenStay = new Set<string>();
    for (const item of items) {
      if (seenKeys.has(item.key)) continue;
      seenKeys.add(item.key);
      const taking = members.filter(index => (shownClauses.get(index) ?? []).some(clause => matches(clause, item)));
      if (taking.length > 1) overlapped.push({ item, arrows: taking });
      if (taking.length === 0) left.push(item);
    }
    // The command that changes nothing is an outcome of its own (its arrow is a loop, drawn only with showRefusals, and is grouped apart); the conditions drawn on the arrows may still hold for the states where it stays, and then the arrows do not tell those states from it.
    const staying = stayingOf;
    const STAY = -1;
    for (const index of staying) {
      for (const [key, source] of sources[index]!) {
        if (seenStay.has(key)) continue;
        seenStay.add(key);
        const item = namesOnly ? onlyNamed(taken(STAY, key, source)) : taken(STAY, key, source);
        const taking = members.filter(member => (shownClauses.get(member) ?? []).some(clause => matches(clause, item)));
        if (taking.length > 0) overlapped.push({ item, arrows: [...taking, STAY] });
      }
    }
    const arrows = [...counts].sort((a, b) => b.states - a.states || a.index - b.index).map(item => ({ to: boxes[edges[item.index]!.to]!, states: item.states }));
    const overlap = overlapped.length === 0 ? { count: 0 } : { count: overlapped.length, example: stated(overlapped[0]!.item) };
    const uncovered = left.length === 0 ? { count: 0 } : { count: left.length, example: stated(left[0]!) };
    checks.push({ ...head, states, arrows, overlap, uncovered, status: "checked" });
    if (overlapped.length > 0) {
      const [first] = overlapped;
      const names = first!.arrows.map(index => index === STAY ? "the case where the command changes nothing" : `the arrow to ${boxes[edges[index]!.to]}`);
      const changing = overlapped.filter(item => !item.arrows.includes(STAY)).length;
      const stays = overlapped.length - changing;
      const counted = [...changing > 0 ? [`${changing} of the ${states} states the arrows take`] : [], ...stays > 0 ? [`${stays} of the ${seenStay.size} states where the command changes nothing`] : []];
      notes.push(`${head.command} from ${head.from}: the conditions drawn on the arrows overlap for ${counted.join(" and for ")}, for example ${stated(first!.item)} satisfies the conditions of ${names.join(" and of ")}`);
    }
    if (left.length > 0) notes.push(`${head.command} from ${head.from}: no condition drawn on an arrow holds for ${left.length} of ${states} states, for example ${stated(left[0]!)}`);
  }
  return { guards, checks, notes };
}

export type Diagram =
  | { readonly status: "drawn"; readonly text: string; readonly legend: string; readonly nodes: number; readonly edges: number; readonly violations: readonly string[]; readonly notes: readonly string[]; readonly definitions: readonly { readonly name: string; readonly condition: string }[]; readonly checks: readonly ArrowCheck[] }
  | { readonly status: "refused"; readonly reason: string };

const json = (value: unknown): string => JSON.stringify(value, (_key, item) => typeof item === "bigint" ? `${item}n` : item) ?? "undefined";

// A record is written as its values alone, in field order: a field name in front of each (`step=Start`) makes a box read like a log line, and what the fields are is said once in the legend.
const compactValues = (value: unknown, wording: (key: string | undefined, item: string) => string): string => {
  if (typeof value === "string") return wording(undefined, value);
  if (value !== null && typeof value === "object" && !Array.isArray(value)) {
    return Object.entries(value).map(([key, item]) => typeof item === "string" ? wording(key, item) : json(item)).join(", ");
  }
  return json(value);
};

// The trace diagram keeps the field names: a counterexample states what each field held.
const compact = (value: unknown): string => {
  if (typeof value === "string") return value;
  if (value !== null && typeof value === "object" && !Array.isArray(value)) {
    return Object.entries(value).map(([key, item]) => `${key}=${typeof item === "string" ? item : json(item)}`).join(", ");
  }
  return json(value);
};

interface Fields {
  readonly [key: string]: { readonly labels?: { readonly [value: string]: string | undefined }; readonly values?: readonly string[]; readonly description?: string } | undefined;
}

// The state schema's fields, for the label an enum gives a value and the description a field carries.
const fieldsOf = (schema: unknown): Fields => {
  const shape = (schema as { readonly shape?: Fields } | undefined)?.shape ?? {};
  // An optional field's labels and values are its inner schema's; its description is its own, which `optional()` carries up.
  return Object.fromEntries(Object.entries(shape).map(([key, field]) => {
    const inner = (field as { readonly kind?: string; readonly schema?: Fields[string] } | undefined);
    return [key, inner?.kind === "optional" && inner.schema !== undefined ? { ...inner.schema, ...(field?.description === undefined ? {} : { description: field.description }) } : field];
  }));
};

// A field below the top level of the state, reached by its dotted path through objects, optionals and records: the enum labels and the description it carries, or, where it has none, the nearest described parent's description followed by the rest of the path (`table shape (A)`). Undefined where the path leaves those schemas or nothing on it describes the field, so the path is written as it is.
const nestedFieldAt = (schema: unknown, path: string): Fields[string] => {
  const segments = path.split(".");
  if (segments.length < 2) return undefined;
  let current: { kind?: string; shape?: Fields; value?: unknown; schema?: unknown; description?: string; labels?: { readonly [value: string]: string | undefined }; values?: readonly string[] } | undefined = schema as typeof current;
  let parent: { text: string; rest: number } | undefined;
  for (const [index, segment] of segments.entries()) {
    while (current?.kind === "optional") current = { ...(current.schema as typeof current), ...current.description === undefined ? {} : { description: current.description } };
    const next = current?.kind === "record" ? current.value : (current?.shape as Record<string, unknown> | undefined)?.[segment];
    if (next === undefined) return undefined;
    current = next as typeof current;
    let inner = current;
    while (inner?.kind === "optional") inner = inner.schema as typeof current;
    const text = current?.description ?? inner?.description;
    if (index < segments.length - 1 && text !== undefined) parent = { text, rest: index + 1 };
  }
  while (current?.kind === "optional") current = { ...(current.schema as typeof current), ...current.description === undefined ? {} : { description: current.description } };
  const description = current?.description ?? (parent === undefined ? undefined : `${parent.text} (${segments.slice(parent.rest).join(".")})`);
  if (description === undefined && current?.labels === undefined) return undefined;
  return { ...current?.labels === undefined ? {} : { labels: current.labels }, ...current?.values === undefined ? {} : { values: current.values }, ...description === undefined ? {} : { description } };
};

// Mermaid ends a line at `;` or a newline and a name at a double quote, so a label is written without them.
// A line of the standalone legend is broken into lines of about this many columns (a Japanese character counts as two), since a flowchart label does not wrap by itself. It breaks after a space or a Japanese punctuation mark, and inside a run only where the run alone is longer than a line.
const LEGEND_COLUMNS = 60;
const columnsOf = (char: string): number => /[\u1100-\u115f\u2e80-\ua4cf\uac00-\ud7a3\uf900-\ufaff\ufe30-\ufe6f\uff00-\uff60\uffe0-\uffe6]/.test(char) ? 2 : 1;
const widthOf = (text: string): number => [...text].reduce((sum, char) => sum + columnsOf(char), 0);
function wrapped(text: string): string {
  return text.split("<br/>").map(part => {
    const lines: string[] = [];
    let line = "";
    const push = (piece: string): void => {
      if (line !== "" && widthOf(line) + widthOf(piece) > LEGEND_COLUMNS) { lines.push(line.trimEnd()); line = ""; }
      line += piece;
    };
    for (const piece of part.split(/(?<=[ 、。，．）」])/)) {
      if (widthOf(piece) <= LEGEND_COLUMNS) { push(piece); continue; }
      for (const char of piece) push(char);
    }
    if (line !== "") lines.push(line.trimEnd());
    return lines.join("<br/>");
  }).join("<br/>");
}

// A member line of a condition, indented by the spaces it leads with, broken into lines of at most `width` columns that keep the indent.
const LINE_BREAK = "\u0001";
function memberLine(line: string, width: number): string {
  const lead = line.slice(0, line.length - line.trimStart().length);
  const text = line.trimStart().replace(/\s+/g, " ").replace(/\\/g, "\\\\").replace(/"/g, '\\"');
  return dotWrapped(text, width, "  ", [], LINE_BREAK).split(LINE_BREAK).map(piece => `${lead}${piece}`).join("\\l");
}

const label = (text: string): string => text.replace(/\s+/g, " ").replace(/"/g, "'").replace(/;/g, ",");

interface Edge {
  readonly from: number;
  readonly to: number;
  // The tag of the command, which `text` words with its outcome and so cannot give back.
  readonly command: string;
  readonly text: string;
  readonly noChange: boolean;
  // What the command did where it leaves its box as it is: `unchanged` (accepted, changed nothing), `failed` (a write failed), `died` (the process died), `hidden` (changed only what the view hides).
  readonly kind: "unchanged" | "failed" | "died" | "hidden";
  steps: number[];
}

interface Guard {
  // The condition as drawn on the arrow, cut where the caller asked: the lines of `writtenOf`.
  readonly shown: readonly string[];
  // The whole condition.
  readonly full: readonly string[];
  // The whole condition with the raw value after each label, as the `// guard` line writes it.
  readonly raw: readonly string[];
  // The clauses (any of them holds) of the condition as drawn, and of the whole one, for counting what each arrow takes.
  readonly shownClauses: readonly (readonly Literal[])[];
  readonly fullClauses: readonly (readonly Literal[])[];
}

export function diagramMachine<State, Command>(specification: MachineSpecification<State, Command>, options: DiagramOptions<State> = {}): Diagram {
  const maxNodes = positiveLimit(options.maxNodes, 60, "maxNodes");
  const guardLimit = options.guardLimit === undefined ? Infinity : positiveLimit(options.guardLimit, Infinity, "guardLimit");
  const maxStates = positiveLimit(options.maxStates, 10000, "maxStates");
  const domainLimit = positiveLimit(options.domainLimit, 10000, "domainLimit");
  const maxCommands = positiveLimit(options.maxCommands, 1000, "maxCommands");
  const maxOutcomes = positiveLimit(options.maxOutcomes, 1000, "maxOutcomes");
  const machine = specification.machine;
  const notes: string[] = [];
  const starts = startsOf(startingMachine(specification), domainLimit);
  if (starts.status === "too many") return { status: "refused", reason: `${starts.reason}, so the diagram is not drawn` };
  const commands = domainOf(commandSchemaOf(specification), domainLimit);
  if (!commands.exhaustive) notes.push(`the commands were not all listed (more than domainLimit ${domainLimit}), so a command the diagram lacks may exist`);
  const view = options.view ?? ((state: State) => state);
  const nodeTexts: string[] = [];
  const fields = fieldsOf(machine.state);
  // A value is worded by its enum's label; a view that is a bare string has no field to look it up under, so it is read as the one field whose enum holds it.
  const wording = (key: string | undefined, item: string): string => {
    if (key !== undefined) return fields[key]?.labels?.[item] ?? item;
    const holders = [...Object.values(fields), machine.state as Fields[string]].filter(field => field?.values?.includes(item) === true);
    return holders.length === 1 ? holders[0]!.labels?.[item] ?? item : item;
  };
  // A guard names a field by its description and a value by its enum label, where the model gives them; a field it does not describe keeps its path and value as they are.
  const commandFields: Fields = Object.assign({}, ...Object.values((machine.command as { readonly variants?: Record<string, unknown> } | undefined)?.variants ?? {}).map(fieldsOf));
  const guardWords: GuardWords = (path, values, raw = false) => {
    if (path.startsWith("condition.")) return `${values[0] === "false" ? "not " : ""}${path.slice("condition.".length)}`;
    const key = path.replace(/^(state|command)\./, "");
    const field = path.startsWith("state.") ? fields[key] ?? nestedFieldAt(machine.state, key) : path.startsWith("command.") ? commandFields[key] : undefined;
    const shown = values.map(value => value === ABSENT ? "absent" : field?.labels?.[value] === undefined ? value : raw && field.labels[value] !== value ? `${field.labels[value]} [${value}]` : field.labels[value]!);
    const labelled = field?.labels !== undefined && values.every(value => value !== ABSENT && field.labels![value] !== undefined);
    // Two nested fields often share their labels (a value per table or per checkpoint), so a nested field's label keeps the description that names the field.
    if (labelled && (path.startsWith("command.") || fields[key] !== undefined || field?.description === undefined)) return shown.join(" | ");
    return `${field?.description ?? (path.startsWith("state.") ? key : path)} = ${shown.join(" | ")}`;
  };
  // A node is told apart by the view as written (field names included), never by the words drawn in it: two labels may read alike, and a value may hold the `, ` that separates them.
  const nodeIdentities: string[] = [];
  const nodeViews: unknown[] = [];
  const nodeOf = (state: State): number => {
    const shown = view(state);
    const identity = compact(shown);
    const found = nodeIdentities.indexOf(identity);
    if (found >= 0) return found;
    nodeIdentities.push(identity);
    nodeViews.push(shown);
    nodeTexts.push(compactValues(shown, wording));
    return nodeTexts.length - 1;
  };
  const keys = stateKeys();
  const seen = new Map<string, { state: State; index: number }[]>();
  const known = (state: State): number | undefined => seen.get(keys.of(state).key)?.find(other => deepEqual(other.state, state))?.index;
  const states: State[] = [];
  // How each state was first reached, for the shortest path to a violation.
  const parent: ({ readonly from: number; readonly edge: number } | undefined)[] = [];
  const edges: Edge[] = [];
  const edgeIndex = new Map<string, number>();
  // The full state and command each edge was taken from, which the view may have folded away; read afterwards to say what separates arrows that share a command and a source box.
  const sources: Map<string, unknown>[] = [];
  const stopped = new Set<number>();
  const violated = new Set<number>();
  const violations: string[] = [];
  let pathMarked = false;
  const add = (state: State, from: { readonly from: number; readonly edge: number } | undefined): number => {
    const index = states.length;
    states.push(state);
    parent.push(from);
    const key = keys.of(state).key;
    seen.set(key, [...seen.get(key) ?? [], { state, index }]);
    return index;
  };
  for (const start of starts.states) {
    if (known(start) === undefined) {
      if (states.length >= maxStates) return { status: "refused", reason: `the machine starts from more than ${maxStates} states, so the diagram is not drawn; raise maxStates` };
      add(start, undefined);
    }
    const broken = violationOf(specification, [{ command: undefined as Command, before: start, after: start }]);
    if (broken !== undefined) {
      if (!violations.includes(broken.reason)) violations.push(broken.reason);
      violated.add(nodeOf(start));
      pathMarked = true;
    }
  }
  const startNodes = [...new Set(starts.states.map(nodeOf))];
  let errors = 0;
  let beyondBounds = 0;
  for (let at = 0; at < states.length; at++) {
    const state = states[at]!;
    const fromNode = nodeOf(state);
    if (!withinBounds(specification, state)) { beyondBounds++; continue; }
    for (const command of commands.values as Command[]) {
      const tag = tagOf(machine.command as never, command) ?? (typeof command === "string" ? command : "command");
      const precondition = specification.requires[tag];
      const name = precondition === undefined ? tag : `${tag} [when ${textOf(precondition)}]`;
      for (const outcome of runMachineOutcomes(machine, state, command, { maxCommands, maxOutcomes, crashes: specification.crashes })) {
        if (outcome.result === undefined) {
          if (outcome.error instanceof MachineLimitError) return { status: "refused", reason: `${outcome.error.message}, so the diagram would leave runs out; raise maxCommands or maxOutcomes (--max-commands, --max-outcomes)` };
          errors++;
          continue;
        }
        const steps: readonly MachineStep<State, Command>[] = outcome.result.steps;
        const after = outcome.result.state;
        const cut = steps.find(step => step.performed?.some(item => item.outcome === "failed") || step.died !== undefined);
        const failedEffect = cut?.performed?.find(item => item.outcome === "failed")?.name;
        const toNode = nodeOf(after);
        const noChange = cut === undefined && deepEqual(state, after);
        const kind: Edge["kind"] = cut === undefined ? noChange ? "unchanged" : "hidden" : cut.died !== undefined ? "died" : "failed";
        const how = cut === undefined ? name : cut.died !== undefined
          ? `${name}, died ${cut.died.after === 0 ? "before its first effect" : `after effect ${cut.died.after}`}`
          : `${name}, ${failedEffect} failed`;
        const text = noChange ? `${how} (no change)` : how;
        const id = JSON.stringify([fromNode, toNode, tag, text]);
        let edge = edgeIndex.get(id);
        if (edge === undefined) { edge = edges.length; edges.push({ from: fromNode, to: toNode, command: tag, text, noChange, kind, steps: [] }); sources.push(new Map()); edgeIndex.set(id, edge); }
        if (sources[edge]!.size < GUARD_SOURCE_LIMIT) sources[edge]!.set(json({ state, command }), { state, command });
        if (cut !== undefined) stopped.add(toNode);
        let target = known(after);
        if (target === undefined) {
          if (states.length >= maxStates) {
            return { status: "refused", reason: `more than ${maxStates} states were reached before the search ended, so the diagram is not drawn; give a view that folds them (for example state => state.phase) or raise maxStates` };
          }
          target = add(after, { from: at, edge });
        }
        const broken = violationOf(specification, steps);
        if (broken === undefined) continue;
        if (!violations.includes(broken.reason)) violations.push(broken.reason);
        violated.add(toNode);
        if (pathMarked) continue;
        pathMarked = true;
        const path = [edge];
        for (let walk = at; parent[walk] !== undefined; walk = parent[walk]!.from) path.unshift(parent[walk]!.edge);
        path.forEach((item, order) => { edges[item]!.steps.push(order + 1); });
      }
    }
  }
  if (specification.bounds !== undefined) notes.push(`only the declared bounds were explored${beyondBounds === 0 ? "" : `: no command was run from ${beyondBounds} states outside them`}`);
  if (errors > 0) notes.push(`${errors} runs ended in an error and are not drawn`);
  const nodeCount = nodeTexts.length;
  if (nodeCount > maxNodes) {
    return { status: "refused", reason: `the machine reaches ${states.length} states (${nodeCount} nodes as viewed), more than the ${maxNodes} a diagram can show; give a view that folds them (for example state => state.phase), or raise maxNodes` };
  }
  const shown = edges.filter(edge => options.showRefusals || !edge.noChange);
  const arrowsChecked = guardsOf(edges, sources, shown, guardWords, guardLimit, specification.conditions ?? [], nodeTexts, GUARD_SOURCE_LIMIT);
  const guards = arrowsChecked.guards;
  notes.push(...arrowsChecked.notes);
  const wordedBy = new Set([...guards.values()].flatMap(guard => guard.shownClauses.flat().map(literal => literal.path)));
  const definitions = (specification.conditions ?? []).filter(condition => wordedBy.has(`condition.${condition.name}`)).map(condition => ({ name: condition.name, condition: textOf(condition.holds).split(/("(?:[^"\\]|\\.)*")/).map((part, at) => at % 2 === 1 ? part : part.replaceAll("$.state.", "").replaceAll("$.command.", "command.")).join("").replace(/\s+/g, " ") }));
  const loops = shown.filter(edge => edge.from === edge.to);
  const arrows = shown.filter(edge => edge.from !== edge.to);
  const counterexampleOf = (edge: { steps: number[] }): string => edge.steps.length === 0 ? "" : `counterexample ${edge.steps.join(", ")} - `;
  const dashed = [...stopped].filter(node => !violated.has(node));
  const words: Partial<Record<keyof typeof legendWords, string>> = options.legendText ?? {};
  const say = (key: keyof typeof legendWords): string => words[key] ?? legendWords[key];
  const cutGuards = [...guards.values()].some(guard => guard.shown.join("\n") !== guard.full.join("\n"));
  const groupedGuards = [...guards.values()].some(guard => guard.shown.length > 1);
  // The legend is a key: each mark of the figure that appears is drawn as itself (a box, an arrow with a command name and a condition, a loop, a dashed or a red box), with what it means beside it.
  const fieldKeys = [...new Set(nodeViews.flatMap(shown => shown !== null && typeof shown === "object" && !Array.isArray(shown) ? Object.keys(shown) : []))];
  const stateWords = machine.state.description === undefined ? [] : [machine.state.description];
  const boxWords = [say("plain"), ...fieldKeys.length > 0 ? [say("fields").replaceAll("{fields}", () => fieldKeys.map(key => fields[key]?.description === undefined ? key : `${key} (${fields[key]!.description})`).join(", "))] : []];
  const meanings: { id: string; sample: string; text: string }[] = [];
  if (arrows.length > 0) meanings.push({ id: "legendArrow", sample: "command", text: say("arrow") });
  if (guards.size > 0) meanings.push({ id: "legendGuard", sample: "command [field = value]", text: say("guards") });
  if (groupedGuards) meanings.push({ id: "legendGroups", sample: "command all of a, b", text: say("groups") });
  if (definitions.length > 0) meanings.push({ id: "legendDefinitions", sample: "command [name]", text: say("definitions") });
  if (cutGuards) meanings.push({ id: "legendCut", sample: "command all of a = b …", text: say("cut") });
  if (shown.some(edge => edge.steps.length > 0)) meanings.push({ id: "legendCounterexample", sample: "counterexample 1 - command", text: say("counterexample") });
  const stoppedText = say("stopped");
  const violatedText = say("violated");
  const legendMode = options.legend === false || options.legend === "none" ? "none" : options.legend === "only" ? "only" : "inline";
  const font = dotStyle.font;
  const dotText = (text: string): string => text.replace(/\s+/g, " ").replace(/\\/g, "\\\\").replace(/"/g, '\\"');
  const loopMark: Partial<Record<Edge["kind"], string>> = { failed: " (effect failed)", died: " (died)", unchanged: " (no change)" };
  const marks = Object.values(loopMark).map(mark => mark.trim());
  // A line of a loop arrow is the command (with its mark) and, for a condition of several members, the member lines under it.
  const heldBy = new Map<number, string[][]>();
  for (const edge of loops) {
    const guard = guards.get(edge);
    const written = dotText(`${edge.text}${guard === undefined ? "" : inlineOf(guard.shown)}`);
    const mark = loopMark[edge.kind] ?? "";
    const line = [`${counterexampleOf(edge)}${written}${mark !== "" && written.endsWith(mark) ? "" : mark}`, ...guard === undefined ? [] : underOf(guard.shown)];
    const held = heldBy.get(edge.from) ?? [];
    heldBy.set(edge.from, held.some(other => other.join("\n") === line.join("\n")) ? held : [...held, line]);
  }
  type Role = keyof typeof dotStyle.roles;
  const roleAttributes = (role: Role): string => `fillcolor="${dotStyle.roles[role].fill.join(":")}", gradientangle=270, color="${dotStyle.roles[role].border}", fontcolor="${dotStyle.roles[role].text}"`;
  const leaving = new Set(arrows.map(edge => edge.from));
  const roleOf = (node: number): Role => violated.has(node) ? "violated" : startNodes.includes(node) ? "initial" : leaving.has(node) ? "middle" : "terminal";
  const present = new Set(nodeTexts.map((_, node) => roleOf(node)));
  const deepest = deepestBoxes(nodeCount, arrows, startNodes);
  const defaults = [
    `    node [shape=box, style="rounded,filled", ${roleAttributes("middle")}, fontname="${font}", fontsize=15, penwidth=1.8, margin="0.28,0.16"];`,
    `    edge [color="${dotStyle.line}", fontcolor="${dotStyle.label}", fontname="${font}", fontsize=12, arrowhead=vee, arrowsize=0.85, penwidth=1.5];`,
  ];
  const keyText = (words: readonly string[]): string => `${words.map(word => dotWrapped(dotText(word), LEGEND_COLUMNS, "  ", [], "\\l")).join("\\l")}\\l`;
  const loopWords = [say("loop"), ...(["failed", "died", "unchanged"] as const).filter(kind => loops.some(edge => edge.kind === kind)).map(kind => `${loopMark[kind]!.trim()}: ${say(kind === "failed" ? "loopsFailed" : kind === "died" ? "loopsDied" : "loopsUnchanged")}`)];
  const standaloneDot = ((): string => {
    // Every row is three nodes, a sample, a second sample (or nothing) and what it means, and a column is one rank, so the meanings line up whatever the rows are.
    interface Row { id: string; first: string; second?: { label: string; edge: string }; words: readonly string[] }
    const rows: Row[] = [{ id: "legendBox", first: `, ${roleAttributes("middle")}`, words: [...stateWords, boxWords.join(" · ")] }];
    if (present.has("initial")) rows.push({ id: "legendInitial", first: `, ${roleAttributes("initial")}`, words: [say("initial")] });
    if (present.has("terminal")) rows.push({ id: "legendTerminal", first: `, ${roleAttributes("terminal")}`, words: [say("terminal")] });
    for (const entry of meanings) rows.push({ id: entry.id, first: `, ${roleAttributes("middle")}`, second: { label: "B", edge: `label="${dotText(entry.sample)}"` }, words: [entry.text] });
    if (loops.length > 0) rows.push({ id: "legendLoop", first: `, ${roleAttributes("middle")}`, words: loopWords });
    if (dashed.length > 0) rows.push({ id: "legendStopped", first: `, ${roleAttributes("middle")}, style="rounded,filled,dashed"`, words: [stoppedText] });
    if (violated.size > 0) rows.push({ id: "legendViolated", first: `, ${roleAttributes("violated")}`, words: [violatedText] });
    const lines: string[] = [];
    rows.forEach((row, at) => {
      const height = Math.max(0.5, row.words.reduce((sum, word) => sum + dotWrapped(dotText(word), LEGEND_COLUMNS, "  ").split("\\n").length, 0) * 0.27);
      const inner = [
        `        ${row.id}A [label="A", group=a${row.first}]`,
        row.second === undefined ? `        ${row.id}B [label="", style=invis, width=0.1]` : `        ${row.id}B [label="${row.second.label}"]`,
        `        ${row.id}M [shape=plaintext, style="", group=m, fontsize=13, fixedsize=true, width=7.4, height=${height.toFixed(2)}, margin=0, label="${keyText(row.words)}"]`,
        row.second !== undefined ? `        ${row.id}A -> ${row.id}B [${row.second.edge}]` : row.id === "legendLoop" ? `        ${row.id}A -> ${row.id}A [label=" command ", tailport=e, headport=e, color="${dotStyle.loop.line}", fontcolor="${dotStyle.loop.text}"]` : `        ${row.id}A -> ${row.id}B [style=invis]`,
        ...row.second === undefined && row.id === "legendLoop" ? [`        ${row.id}A -> ${row.id}B [style=invis]`] : [],
        `        ${row.id}B -> ${row.id}M [style=invis]`,
      ];
      lines.push("    {", "        rank=same;", ...inner, "    }");
      if (at > 0) lines.push(`    ${rows[at - 1]!.id}A -> ${row.id}A [style=invis, weight=10]`, `    ${rows[at - 1]!.id}M -> ${row.id}M [style=invis, weight=10]`);
    });
    return ["digraph legend {", `    rankdir=TB; nodesep=0.4; ranksep=0.35; bgcolor="${dotStyle.background}"; pad=0.3;`, ...defaults, ...lines, "}"].join("\n") + "\n";
  })();
  if (legendMode === "only") return { status: "drawn", text: standaloneDot, legend: standaloneDot, nodes: nodeCount, edges: shown.length, violations, notes, definitions, checks: arrowsChecked.checks };
  const inlineLegend = [...stateWords, say("plain"), ...fieldKeys.length > 0 ? [boxWords[1]!] : [], ...present.has("initial") ? [say("initial")] : [], ...present.has("terminal") ? [say("terminal")] : [], ...meanings.map(entry => entry.text), ...loops.length > 0 ? loopWords : [], ...dashed.length > 0 ? [stoppedText] : [], ...violated.size > 0 ? [violatedText] : []];
  const roomy = loops.length > 0;
  const head = ["digraph machine {", `    rankdir=TB; nodesep=${roomy ? 1.6 : 0.7}; ranksep=${roomy ? 1.2 : 0.9}; splines=true; bgcolor="${dotStyle.background}"; pad=0.3;`,
    ...machine.description === undefined ? [] : [`    label="${keyText([machine.name, machine.description])}"; labelloc=t; labeljust=l; fontname="${font}"; fontcolor="${dotStyle.text}"; fontsize=16;`],
    ...defaults];
  const body: string[] = [];
  nodeTexts.forEach((text, index) => {
    const dash = stopped.has(index) && !violated.has(index) ? ', style="rounded,filled,dashed"' : "";
    body.push(`    s${index} [label="${dotWrapped(dotText(text), NODE_COLUMNS, "")}", ${roleAttributes(roleOf(index))}${dash}]`);
  });
  body.push(`    start [shape=circle, label="", width=0.2, style=filled, fillcolor="${dotStyle.roles.initial.border}", color="${dotStyle.roles.initial.border}"]`);
  for (const node of startNodes) body.push(`    start -> s${node}`);
  const toned: Partial<Record<Edge["kind"], string>> = { failed: `, color="${dotStyle.failed.line}", fontcolor="${dotStyle.failed.text}"`, died: `, color="${dotStyle.died.line}", fontcolor="${dotStyle.died.text}", style=dashed` };
  for (const edge of arrows) {
    const guard = guards.get(edge);
    const under = guard === undefined ? [] : underOf(guard.shown);
    const head = `${counterexampleOf(edge)}${dotText(`${edge.text}${guard === undefined ? "" : inlineOf(guard.shown)}`)}`;
    const label = under.length === 0 ? dotWrapped(head, LABEL_COLUMNS, "") : `${dotWrapped(head, LABEL_COLUMNS, "", [], "\\l")}\\l${under.map(line => memberLine(line, LABEL_COLUMNS)).join("\\l")}\\l`;
    body.push(`    s${edge.from} -> s${edge.to} [label="${dotPadded(label)}"${toned[edge.kind] ?? ""}]`);
  }
  for (const [node, lines] of heldBy) {
    const side = deepest.has(node) ? "s" : "e";
    body.push(`    s${node} -> s${node} [label="${dotPadded(`${lines.map(([first, ...rest]) => [dotWrapped(first!, LOOP_COLUMNS, "  ", marks, "\\l"), ...rest.map(line => memberLine(line, LOOP_COLUMNS))].join("\\l")).join("\\l")}\\l`)}", tailport=${side}, headport=${side}, color="${dotStyle.loop.line}", fontcolor="${dotStyle.loop.text}"]`);
  }
  for (const edge of shown) {
    const guard = guards.get(edge);
    if (guard === undefined) continue;
    body.push(...dotCommentLines(`guard s${edge.from} --> s${edge.to}: ${`${edge.text}${inlineOf(guard.raw)}`.replace(/\s+/g, " ")}`));
    for (const line of underOf(guard.raw)) body.push(...dotCommentLines(`  ${line}`));
  }
  for (const item of definitions) body.push(...dotCommentLines(`definition ${item.name} = ${item.condition}`));
  for (const check of arrowsChecked.checks) {
    const split = check.arrows.map(arrow => arrow.states).join(" + ");
    body.push(...dotCommentLines(check.status === "not checked"
      ? `check ${check.from} / ${check.command}: not checked, ${check.reason}`
      : `check ${check.from} / ${check.command}: ${check.states} states, ${split} take the arrows, overlap ${check.overlap.count}, uncovered ${check.uncovered.count}`));
  }
  const commandWords = Object.entries((machine.command as { readonly variants?: Readonly<Record<string, { readonly description?: string }>> }).variants ?? {})
    .filter(([tag, schema]) => schema.description !== undefined && shown.some(edge => edge.command === tag))
    .map(([tag, schema]) => `${tag}: ${schema.description}`);
  if (commandWords.length > 0) {
    body.push("    subgraph cluster_commands {", `        label="commands"; labeljust=l; style="rounded,filled"; fillcolor="${dotStyle.legend.fill}"; color="${dotStyle.legend.border}"; fontcolor="${dotStyle.text}"; fontname="${font}";`, `        commands [shape=plaintext, style="", label="${keyText(commandWords)}"]`, "    }");
  }
  if (definitions.length > 0) {
    const table = definitions.map(item => `${dotWrapped(dotText(`${item.name} = ${item.condition}`), LEGEND_COLUMNS, "  ", [], "\\l")}`).join("\\l");
    body.push("    subgraph cluster_definitions {", `        label="definitions"; labeljust=l; style="rounded,filled"; fillcolor="${dotStyle.legend.fill}"; color="${dotStyle.legend.border}"; fontcolor="${dotStyle.text}"; fontname="${font}";`, `        definitions [shape=plaintext, style="", label="${table}\\l"]`, "    }");
  }
  if (legendMode === "inline") body.push("    subgraph cluster_legend {", `        label="legend"; labeljust=l; style="rounded,filled"; fillcolor="${dotStyle.legend.fill}"; color="${dotStyle.legend.border}"; fontcolor="${dotStyle.text}"; fontname="${font}";`, `        legend [shape=plaintext, style="", label="${keyText(inlineLegend)}"]`, "    }");
  return { status: "drawn", text: [...head, ...body, "}"].join("\n") + "\n", legend: standaloneDot, nodes: nodeCount, edges: shown.length, violations, notes, definitions, checks: arrowsChecked.checks };
}

export interface FlowDiagramOptions {
  // How each way through the model was met, as `check` reports it in `measures.rules`: a way no row takes (`gap`, `answer owed`) is drawn dashed, one no input can take (`no row owed`) greyed out.
  readonly coverage?: readonly RuleCoverage[];
  // The most nodes drawn (default 40); past it the diagram is refused.
  readonly maxNodes?: number;
}

export type FlowDiagram =
  | { readonly status: "drawn"; readonly text: string; readonly nodes: number; readonly ways: number; readonly open: number; readonly coverage: readonly RuleCoverage[]; readonly notes: readonly string[] }
  | { readonly status: "refused"; readonly reason: string };

// A result is written the way a way is: a record by its fields, a computation by its operator and operands. A bound local is replaced by the value it was bound to, so what a result reads of it is shown.
export function resultText(value: unknown, bound: ReadonlyMap<string, unknown> = new Map()): string {
  // A term is a Proxy that holds no entries, so it is read before anything is taken apart as a record.
  if (isTerm(value)) {
    const path = positionData(value)?.path;
    if (path !== undefined && bound.has(path[0]!)) {
      const read = path.slice(1).reduce<unknown>((held, key) => (held as Record<string, unknown> | undefined)?.[key], bound.get(path[0]!));
      return resultText(read, bound);
    }
    return describeOperand(value);
  }
  const node = nodeOf(value);
  if (node?.kind === "construct") return resultText(node.value, bound);
  if (node?.kind === "bind") return resultText(node.body, new Map(bound).set(node.name, node.value));
  if (Array.isArray(value)) return `[${value.map(item => resultText(item, bound)).join(", ")}]`;
  if (value !== null && typeof value === "object" && describeOperand(value) === "…") {
    return Object.entries(value).map(([key, item]) => `${key}=${resultText(item, bound)}`).join(", ");
  }
  return describeOperand(value);
}

// The iterations some way into the model reaches, as `eachWayOf` lists them: one no choice around it lets an input reach has no body to draw.
export function reachable(expression: unknown): readonly ReturnType<typeof iterationsOf>[number][] {
  const entries: IterationEntry[] = [];
  let listed = true;
  for (const entry of iterationEntries(expression)) {
    if (entries.length >= WAY_LIMIT) { listed = false; break; }
    entries.push(entry);
  }
  return [...new Set(iterationsOf(expression))].filter(iteration => !listed || entries.some(entry => entry.node === iteration));
}

export function diagramFlow(implementation: AnyImplementation, options: FlowDiagramOptions = {}): FlowDiagram {
  refuseOlderKinds(implementation);
  const maxNodes = positiveLimit(options.maxNodes, 40, "maxNodes");
  const grouped = new Map<AnyImplementation["cases"][string], string[]>();
  for (const [tag, decision] of Object.entries(implementation.cases)) grouped.set(decision, [...grouped.get(decision) ?? [], tag]);
  const notes: string[] = [];
  const lines: string[] = [];
  const open: string[] = [];
  const impossible: string[] = [];
  const coverage: RuleCoverage[] = [];
  let nodes = 0;
  let ways = 0;
  let id = 0;
  for (const [decision, tags] of grouped) {
    const name = tags.join(", ");
    if (decision.kind !== "model" || decision.expression === undefined) {
      notes.push(`${name}: not a model, so it is not drawn (only model() reads as a flow)`);
      continue;
    }
    const expression = decision.expression;
    // The ways `check` counts are those of the top level, of each independent part and of each iteration body, each keyed by the way it reads (`describeWay`), so each is drawn as a flow of its own.
    const parts = independentParts(expression);
    const groups: { readonly within: Way["within"]; readonly template: unknown; readonly title: string }[] = [
      ...parts === undefined ? [{ within: undefined, template: expression, title: decision.id }] : parts.map(part => ({ within: part, template: partTemplate(part), title: `${decision.id}: ${partLabel(part) ?? "a part"}` })),
      ...reachable(expression).map(iteration => ({ within: iteration, template: iteration.body, title: `${decision.id}: each of ${isTerm(iteration.values) ? `${describeTerm(iteration.values)}[]` : "an element"}` })),
    ];
    for (const group of groups) {
      const body: string[] = [];
      const children = new Map<string, string>();
      const start = `n${id++}`;
      body.push(`    ${start}(["${label(name)}"])`);
      nodes++;
      const waysBefore = ways;
      const conditionIds = new Map<unknown, number>();
      for (const path of modelPaths(group.template)) {
        // A body with no choice is one way with no steps and owes nothing of its own.
        if (group.within !== undefined && isIteration(group.within) && path.steps.length === 0) continue;
        ways++;
        let parent = start;
        let edge = "";
        const arrow = (): string => `${parent} -->${edge === "" ? "" : `|${edge}|`}`;
        // The steps, not the choices: a compound condition (`and`, `or`) is several steps, and each way `check` tells apart is its own path.
        for (const step of path.steps) {
          if (!conditionIds.has(step.distinction)) conditionIds.set(step.distinction, conditionIds.size);
          const key = `${parent}|${edge}|${conditionIds.get(step.distinction)}`;
          let diamond = children.get(key);
          if (diamond === undefined) {
            diamond = `n${id++}`;
            children.set(key, diamond);
            nodes++;
            const asked = step.distinction.kind === "match" ? describeTerm(step.distinction.on) : describeRule(step.distinction);
            body.push(`    ${arrow()} ${diamond}{"${label(asked)}"}`);
          }
          parent = diamond;
          edge = typeof step.outcome === "boolean" ? step.outcome ? "yes" : "no" : label(step.outcome).replace(/\|/g, "/");
        }
        const way = describeWay({ steps: path.steps, choices: path.choices, exit: "otherwise", ...group.within === undefined ? {} : { within: group.within } });
        const found = options.coverage?.find(item => item.decision === decision.id && item.way === way);
        if (found !== undefined) coverage.push(found);
        const result = `n${id++}`;
        nodes++;
        body.push(`    ${arrow()} ${result}["${label(resultText(path.value))}"]`);
        if (found?.status === "gap" || found?.status === "answer owed") open.push(result);
        else if (found?.status === "no row owed") impossible.push(result);
        if (nodes > maxNodes) return { status: "refused", reason: `more than ${maxNodes} nodes were needed to draw the model, so the diagram is not drawn; raise maxNodes (--max-nodes) or split the model into smaller ones` };
      }
      // A group none of whose paths owes a way (an iteration body with no choice) is left out rather than drawn as an empty flow.
      if (ways === waysBefore) { nodes--; continue; }
      lines.push(`  subgraph ${start}s["${label(group.title)}"]`, ...body, "  end");
    }
  }
  if (lines.length === 0) return { status: "refused", reason: `${notes.length === 0 ? "the implementation has no cases" : notes.join("; ")}; there is no model to draw` };
  const styles = [
    ...open.length === 0 ? [] : ["  classDef open stroke-dasharray: 4 3,stroke:#c0392b", `  class ${open.join(",")} open`],
    ...impossible.length === 0 ? [] : ["  classDef impossible stroke:#999,color:#999", `  class ${impossible.join(",")} impossible`],
  ];
  return { status: "drawn", text: `${implementation.behavior.description === undefined ? "" : `---\ntitle: ${JSON.stringify(implementation.behavior.description.replace(/\s+/g, " "))}\n---\n`}flowchart TD\n${[...lines, ...styles].join("\n")}\n`, nodes, ways, open: open.length, coverage, notes };
}

export interface DataDiagramOptions {
  // The most entities drawn (default 40); past it the diagram is refused, since a picture that large explains nothing.
  readonly maxNodes?: number;
}

export type DataDiagram =
  | { readonly status: "drawn"; readonly text: string; readonly nodes: number; readonly edges: number; readonly notes: readonly string[] }
  | { readonly status: "refused"; readonly reason: string };

type Shaped = AnySchema & { readonly shape: Readonly<Record<string, AnySchema>> };

// What the schemas declare, as an erDiagram: an object is an entity, a sum is one entity per case, and an object a field holds, a list or record of objects or a sum field is an edge.
// Constraints sit in the comment of the field they bound; an invariant over several fields has no field to sit in, so it is a note.
export function diagramData(schemas: Readonly<Record<string, AnySchema>>, options: DataDiagramOptions = {}): DataDiagram {
  const maxNodes = positiveLimit(options.maxNodes, 40, "maxNodes");
  const entities = new Map<string, string[]>();
  const edges = new Set<string>();
  const notes: string[] = [];
  const own = new Map<AnySchema, string>();
  const quoted = (name: string) => `"${label(name)}"`;
  const word = (text: string) => label(text).replace(/\s+/g, "_") || "_";
  const dataName = (schema: AnySchema): string | undefined => DATA in schema ? (schema as unknown as { name: string }).name : undefined;
  // An object held at several places is one entity, named where it is first met.
  const nameOf = (schema: AnySchema, fallback: string) => {
    const known = dataName(schema) ?? own.get(schema);
    if (known !== undefined) return known;
    own.set(schema, fallback);
    return fallback;
  };
  const rulesOf = (schema: AnySchema) => schema.invariants.map(rule => describeRule(rule));
  const noteInvariants = (entity: string, schema: AnySchema) => { for (const text of rulesOf(schema)) notes.push(`${entity}: ${text}`); };

  const leafOf = (schema: AnySchema): { readonly type: string; readonly parts: string[] } => {
    const rules = rulesOf(schema);
    switch (schema.kind) {
      case "decimal": return { type: decimalLabel(schema as DecimalSchema), parts: rules };
      case "enum": {
        const labels = (schema as { labels?: Readonly<Record<string, string>> }).labels ?? {};
        const values = (schema as unknown as { values: readonly unknown[] }).values;
        return { type: "enum", parts: [`one of ${values.map(value => `${describeLiteral(value)}${labels[String(value)] === undefined ? "" : ` (${labels[String(value)]})`}`).join(", ")}`, ...rules] };
      }
      case "literal": return { type: "literal", parts: [describeLiteral((schema as unknown as { value: unknown }).value), ...rules] };
      default: return { type: schema.kind, parts: rules };
    }
  };

  const row = (type: string, key: string, parts: readonly string[]): string => {
    const comment = parts.filter(part => part !== "").map(label).join("; ");
    return `${type} ${word(key)}${comment === "" ? "" : ` "${comment}"`}`;
  };

  const edge = (from: string, to: string, arrow: string, text: string) => edges.add(`${quoted(from)} ${arrow} ${quoted(to)} : ${quoted(text)}`);

  const drawObject = (entity: string, schema: AnySchema): void => {
    if (entities.has(entity)) return;
    const rows: string[] = [];
    entities.set(entity, rows);
    noteInvariants(entity, schema);
    for (const [key, field] of Object.entries((schema as Shaped).shape)) drawField(entity, rows, key, field);
  };

  const drawSum = (base: string, schema: AnySchema): string[] => {
    const { discriminant, variants } = schema as unknown as { discriminant: string; variants: Readonly<Record<string, AnySchema>> };
    if (!entities.has(`${base}@${Object.keys(variants)[0]}`)) noteInvariants(base, schema);
    return Object.entries(variants).map(([tag, variant]) => {
      const entity = `${base}@${tag}`;
      if (!entities.has(entity)) {
        drawObject(entity, variant);
        if (!Object.hasOwn((variant as Shaped).shape, discriminant)) entities.get(entity)!.unshift(row("literal", discriminant, [describeLiteral(tag)]));
      }
      return entity;
    });
  };

  const drawField = (owner: string, rows: string[], key: string, declared: AnySchema): void => {
    const optional = declared.kind === "optional";
    const inner = optional ? (declared as unknown as { schema: AnySchema }).schema : declared;
    const described = declared.description ?? inner.description ?? "";
    const left = optional ? ["may be left out"] : [];
    const container = inner.kind === "array" || inner.kind === "record";
    const element = !container ? inner : (inner.kind === "array" ? (inner as unknown as { element: AnySchema }).element : (inner as unknown as { value: AnySchema }).value);
    const held = element.kind === "optional" ? (element as unknown as { schema: AnySchema }).schema : element;
    const where = `${owner}.${key}${inner.kind === "array" ? "[]" : inner.kind === "record" ? "{}" : ""}`;
    const labelOf = [key, described, ...container ? rulesOf(inner) : [], ...left].filter(part => part !== "").join(", ");
    if (held.kind === "object") {
      const target = nameOf(held, where);
      drawObject(target, held);
      edge(owner, target, container ? "||--o{" : optional ? "||--o|" : "||--||", labelOf);
    } else if (held.kind === "variants") {
      for (const target of drawSum(nameOf(held, where), held)) edge(owner, target, container ? "||--o{" : "||--o|", labelOf);
    } else if (container) {
      const leaf = leafOf(held);
      rows.push(row(inner.kind, key, [described, `of ${[leaf.type, ...leaf.parts].join(" ")}`, ...rulesOf(inner), ...left]));
    } else {
      const leaf = leafOf(inner);
      rows.push(row(leaf.type, key, [described, ...leaf.parts, ...left]));
    }
  };

  for (const [key, schema] of Object.entries(schemas)) own.set(schema, dataName(schema) ?? key);
  for (const [key, schema] of Object.entries(schemas)) {
    const entity = nameOf(schema, key);
    if (schema.kind === "object") drawObject(entity, schema);
    else if (schema.kind === "variants") drawSum(entity, schema);
    else notes.push(`${key}: its type is ${schema.kind}, not an object or a sum, so there is no entity to draw`);
  }
  if (entities.size > maxNodes) {
    return { status: "refused", reason: `the schemas make ${entities.size} entities, more than the ${maxNodes} a diagram can show; draw fewer schemas (for example one behavior, --behavior) or raise maxNodes (--max-nodes)` };
  }
  const lines = ["erDiagram", ...[...entities].flatMap(([entity, rows]) => rows.length === 0 ? [`  ${quoted(entity)}`] : [`  ${quoted(entity)} {`, ...rows.map(item => `    ${item}`), "  }"]), ...[...edges].map(item => `  ${item}`)];
  return { status: "drawn", text: `${lines.join("\n")}\n`, nodes: entities.size, edges: edges.size, notes };
}

export interface TraceDiagramOptions {
  // The name the machine is drawn under (the first participant).
  readonly name?: string;
  // The most steps drawn (default 60); past it the diagram is refused.
  readonly maxSteps?: number;
}

export type TraceDiagram =
  | { readonly status: "drawn"; readonly text: string; readonly steps: number; readonly participants: readonly string[] }
  | { readonly status: "refused"; readonly reason: string };

interface TraceLike {
  readonly start: unknown;
  readonly steps: readonly { readonly command: unknown; readonly before: unknown; readonly after: unknown; readonly performed?: readonly { readonly name: string; readonly outcome: string }[]; readonly died?: { readonly after: number } }[];
  readonly reason: string;
  readonly loop?: number;
  readonly loopState?: number;
}

// A counterexample as a sequence: each command is an arrow from the caller to the machine, each effect it ran a round trip to a participant of its own (a failed one ends in a cross),
// what the command changed in the state is a note, and the law that broke is the last note.
export function diagramTrace(trace: TraceLike, options: TraceDiagramOptions = {}): TraceDiagram {
  const maxSteps = positiveLimit(options.maxSteps, 60, "maxSteps");
  if (trace.steps.length > maxSteps) {
    return { status: "refused", reason: `the run has ${trace.steps.length} steps, more than the ${maxSteps} a diagram can show; raise maxSteps (--max-steps) or shorten the run (a smaller domain for the commands)` };
  }
  // Mermaid reads `#35;` as `#`, and a line ends at `;`.
  const text = (value: string) => label(value).replace(/#/g, "#35;");
  const plain = (value: unknown): value is Record<string, unknown> => {
    if (value === null || typeof value !== "object" || Array.isArray(value)) return false;
    const prototype = Object.getPrototypeOf(value);
    return prototype === Object.prototype || prototype === null;
  };
  // A Date or a Temporal value has no enumerable keys, so only a plain record is written field by field.
  const short = (value: unknown) => { const written = plain(value) ? compact(value) : typeof value === "string" ? value : json(value); return written.length > 60 ? `${written.slice(0, 57)}...` : written; };
  // The machine is the first participant, apart from the effects, whatever they are named.
  const machine = "p0";
  const effects = new Map<string, string>();
  const idOf = (name: string) => {
    let id = effects.get(name);
    if (id === undefined) { id = `p${effects.size + 1}`; effects.set(name, id); }
    return id;
  };
  for (const step of trace.steps) for (const effect of step.performed ?? []) idOf(effect.name);
  const changes = (before: unknown, after: unknown): string => {
    if (!plain(before) || !plain(after)) return deepEqual(before, after) ? "no change to the state" : `state: ${short(after)}`;
    const keys = [...new Set([...Object.keys(before), ...Object.keys(after)])].filter(key => !deepEqual(before[key], after[key]));
    return keys.length === 0 ? "no change to the state" : keys.map(key => `${key}: ${short(before[key])} → ${short(after[key])}`).join(", ");
  };
  const lines = ["sequenceDiagram", "  participant caller", `  participant ${machine} as ${text(options.name ?? "machine")}`, ...[...effects].map(([name, id]) => `  participant ${id} as ${text(name)}`)];
  lines.push(`  Note over ${machine}: ${text(`started with ${short(trace.start)}`)}`);
  for (const step of trace.steps) {
    lines.push(`  caller->>${machine}: ${text(short(step.command))}`);
    for (const effect of step.performed ?? []) {
      lines.push(`  ${machine}->>${idOf(effect.name)}: run`);
      lines.push(effect.outcome === "failed" ? `  ${idOf(effect.name)}--x${machine}: failed` : `  ${idOf(effect.name)}-->>${machine}: ${text(effect.outcome)}`);
    }
    if (step.died !== undefined) lines.push(`  Note over ${machine}: ${text(`the process died after ${step.died.after} effect${step.died.after === 1 ? "" : "s"}`)}`);
    lines.push(`  Note over ${machine}: ${text(changes(step.before, step.after))}`);
  }
  // `loop` counts commands and `loopState` states, and a command that emits others takes more than one step, so only the one that is there is named.
  if (trace.loopState !== undefined) lines.push(`  Note over caller,${machine}: ${text(`the run repeats from state ${trace.loopState}`)}`);
  else if (trace.loop !== undefined) lines.push(`  Note over caller,${machine}: ${text(`the run repeats from command ${trace.loop + 1}`)}`);
  lines.push(`  Note over caller,${machine}: ${text(`broken: ${trace.reason}`)}`);
  return { status: "drawn", text: `${lines.join("\n")}\n`, steps: trace.steps.length, participants: [options.name ?? "machine", ...effects.keys()] };
}
