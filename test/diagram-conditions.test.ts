// Issue 423: a state diagram words an arrow by the names the specification gives its conditions, prints a condition as a structure
// (`all of` / `any of`) instead of flat `and` / `or`, and says whether the arrows that leave one box with one command are exclusive and exhaustive.
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { dotAvailable, labelProblems } from "./support/dot-layout.js";

type Drawn = Extract<v.Diagram, { status: "drawn" }>;

const readable = (text: string): string => text.replace(/ *\\[nl] */g, " ");
const drawn = (diagram: v.Diagram): Drawn => {
  if (diagram.status !== "drawn") throw new Error(`expected drawn: ${diagram.reason}`);
  return diagram;
};
const byStep = (state: { step: string }) => state.step;
const guardLines = (text: string): string[] => text.split("\n").filter(line => line.startsWith("    //") && !line.includes("// definition") && !line.includes("// check"));

function shopMachine() {
  const State = c.object({ step: c.enum(["start", "done", "held", "blocked", "pending"] as const), paid: c.boolean(), stocked: c.boolean(), unrestricted: c.boolean(), note: c.boolean() });
  type S = c.Infer<typeof State>;
  const Command = c.variants("type", { advance: c.object({}) });
  const flags = [true, false];
  return c.machine("shop", {
    state: State, command: Command,
    initial: flags.flatMap(a => flags.flatMap(b => flags.flatMap(d => flags.map(n => ({ step: "start" as const, paid: a, stocked: b, unrestricted: d, note: n }))))),
    update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
      advance: () => ({
        state: {
          step: c.choose<S["step"]>(state.step.$eq("start"),
            c.choose<S["step"]>(state.stocked.$eq(false), "blocked",
              c.choose<S["step"]>(state.paid.$eq(false), "held",
                c.choose<S["step"]>(state.unrestricted.$eq(false), "pending", "done"))), state.step),
          paid: state.paid, stocked: state.stocked, unrestricted: state.unrestricted, note: state.note,
        },
        commands: [],
      }),
    } as never),
  });
}

type Shop = c.Infer<ReturnType<typeof shopMachine>["state"]>;
type Term = { readonly [Key in keyof Shop]: { $eq(value: Shop[Key]): unknown } };
const missing = { "stock is missing": (state: Term) => state.stocked.$eq(false) };
const unpaid = { "payment is missing": (state: Term) => state.paid.$eq(false) };
const restricted = { "a restriction applies": (state: Term) => state.unrestricted.$eq(false) };
const unrelated = { "a note was left": (state: Term) => state.note.$eq(true) };

describe("named conditions", () => {
  it("words an arrow by the names of the conditions that tell it from the others, and not by the fields", () => {
    const diagram = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), { conditions: { ...missing, ...unpaid, ...restricted } }), { view: byStep }));
    const text = readable(diagram.text);
    expect(text).toMatch(/ -> s\d+ \[label=" advance \[stock is missing\] "/);
    expect(text).toContain("advance all of not stock is missing payment is missing");
    expect(text).not.toContain("stocked = false");
    expect(text).not.toMatch(/label="[^"]*paid = /);
  });

  it("writes the names in the // guard line too, structured, with the rest of the diagram unchanged", () => {
    const diagram = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), { conditions: { ...missing, ...unpaid, ...restricted } }), { view: byStep }));
    expect(diagram.text).toMatch(/ {4}\/\/ guard s\d+ --> s\d+: advance \[stock is missing\]\n/);
    expect(diagram.text).toContain("    //   all of\n    //     not stock is missing\n    //     payment is missing\n");
  });

  it("lists, in a table of definitions, what each name used on an arrow stands for, once", () => {
    const diagram = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), { conditions: { ...missing, ...unpaid, ...restricted } }), { view: byStep }));
    expect(diagram.definitions.map(item => item.name)).toStrictEqual(["stock is missing", "payment is missing", "a restriction applies"]);
    expect(diagram.definitions[0]).toStrictEqual({ name: "stock is missing", condition: "stocked == false" });
    const text = readable(diagram.text);
    expect(text).toContain("cluster_definitions");
    expect(text).toContain("stock is missing = ");
    expect(text).toContain("payment is missing = ");
    expect(diagram.text.split("\n").filter(line => line.startsWith("    // definition")).map(line => line.replace(/ = .*/, ""))).toStrictEqual([
      "    // definition stock is missing", "    // definition payment is missing", "    // definition a restriction applies"]);
  });

  it("leaves a name out of the table where no arrow is worded by it", () => {
    const diagram = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), { conditions: { ...missing, ...unrelated } }), { view: byStep }));
    expect(diagram.definitions.map(item => item.name)).toStrictEqual(["stock is missing"]);
    expect(readable(diagram.text)).not.toContain("a note was left");
  });

  it("falls back to the fields where the names alone do not tell the arrows apart", () => {
    const diagram = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), { conditions: unrelated }), { view: byStep }));
    expect(diagram.definitions).toStrictEqual([]);
    expect(readable(diagram.text)).toContain("stocked = false");
    expect(readable(diagram.text)).not.toContain("cluster_definitions");
  });

  it("refuses a condition with no name", () => {
    expect(() => v.specifyMachine(shopMachine(), { conditions: { " ": state => state.paid.$eq(false) } })).toThrow("has a condition with no name");
  });

  it("refuses a name a line break, a tab or a doubled space would change on its way to the diagram, since two names could then read alike", () => {
    for (const name of ["two\nlines", "tab\tseparated", "doubled  space", " leading", "trailing "]) {
      expect(() => v.specifyMachine(shopMachine(), { conditions: { [name]: state => state.paid.$eq(false) } })).toThrow("with a line break, a tab, a doubled space, or a space at either end");
    }
  });

  it("refuses a name that starts with not, which an arrow writes for a condition that does not hold", () => {
    expect(() => v.specifyMachine(shopMachine(), { conditions: { "not ready": (state: Term) => state.paid.$eq(false) } })).toThrow("starting with \"not \"");
  });

  it("keeps a string literal of a condition as written in the table of definitions, and a line break in an example state out of a note", () => {
    const State = c.object({ step: c.enum(["start", "a", "b"] as const), label: c.string() });
    type S = c.Infer<typeof State>;
    const Command = c.variants("type", { advance: c.object({}) });
    const literal = "$.state.label";
    const machine = c.machine("literal", {
      state: State, command: Command,
      initial: [{ step: "start" as const, label: literal }, { step: "start" as const, label: "x\ny" }],
      update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
        advance: () => ({ state: { step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(state.label.$eq(literal), "a", "b"), state.step), label: state.label }, commands: [] }),
      } as never),
    });
    const spec = v.specifyMachine(machine, { conditions: { "the label is a path": (state: { label: { $eq(value: string): unknown } }) => state.label.$eq(literal) } as never });
    const diagram = drawn(v.diagramMachine(spec, { view: byStep }));
    expect(diagram.definitions).toStrictEqual([{ name: "the label is a path", condition: `label == "$.state.label"` }]);
  });

  it("writes a line break of an example state in a note out, so the note stays one comment line", () => {
    const State = c.object({ step: c.enum(["start", "a", "b", "c"] as const), p: c.boolean(), q: c.boolean(), note: c.string() });
    type S = c.Infer<typeof State>;
    const Command = c.variants("type", { advance: c.object({}) });
    const flags = [true, false];
    const machine = c.machine("lines", {
      state: State, command: Command,
      initial: flags.flatMap(p => flags.map(q => ({ step: "start" as const, p, q, note: "first\nsecond" }))),
      update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
        advance: () => ({ state: { step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(state.p.$eq(false), "a", c.choose<S["step"]>(state.q.$eq(false), "b", "c")), state.step), p: state.p, q: state.q, note: state.note }, commands: [] }),
      } as never),
    });
    const cut = drawn(v.diagramMachine(v.specifyMachine(machine, {}), { view: byStep, guardLimit: 5 }));
    const overlap = cut.notes.find(note => note.includes("overlap"));
    expect(overlap).toContain("note=first\\nsecond");
    expect(cut.notes.every(note => !/[\r\n]/.test(note))).toBe(true);
  });

  it("refuses a condition that is not a comparison, since a definition could not say what it stands for", () => {
    expect(() => v.specifyMachine(shopMachine(), { conditions: { "is paid": (state: never) => (state as { paid: unknown }).paid } as never })).toThrow("condition is paid must be a comparison");
  });

  it("words a name that starts with state. as it was written, in the arrow and in the table", () => {
    const diagram = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), { conditions: { "state.stock is missing": (state: Term) => state.stocked.$eq(false) } }), { view: byStep }));
    expect(readable(diagram.text)).toMatch(/advance \[state\.stock is missing\]/);
    expect(diagram.definitions[0]!.name).toBe("state.stock is missing");
  });
});

describe("a line break in a comment", () => {
  it("makes each physical line of a comment a comment of its own", async () => {
    const { dotCommentLines } = await import("../src/diagram.js");
    expect(dotCommentLines("a\nb\r\nc")).toStrictEqual(["    // a", "    // b", "    // c"]);
  });
});

describe("conditions as a structure", () => {
  it("prints a condition of several members as a heading and one line per member, in the arrow label and in the // guard line", () => {
    const diagram = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), {}), { view: byStep }));
    expect(readable(diagram.text)).toContain("advance all of stocked = true paid = true unrestricted = true");
    expect(diagram.text).toContain("    //   all of\n    //     stocked = true\n    //     paid = true\n    //     unrestricted = true\n");
    expect(diagram.text).toMatch(/label=" advance \\l all of \\l/);
    expect(diagram.text).not.toMatch(/stocked = true and paid/);
  });

  it("keeps a condition of one member on the command's line", () => {
    const diagram = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), {}), { view: byStep }));
    expect(diagram.text).toMatch(/ {4}\/\/ guard s\d+ --> s\d+: advance \[stocked = false\]\n/);
  });

  it("indents a group inside a group, an `all of` in an `any of`", () => {
    const names = ["priced", "paid", "stocked", "packed", "booked", "printed"] as const;
    const State = c.object({ step: c.enum(["start", "done", "held"] as const), ...Object.fromEntries(names.map(name => [name, c.boolean()])) } as never);
    type S = { step: "start" | "done" | "held" } & Record<(typeof names)[number], boolean>;
    const Command = c.variants("type", { advance: c.object({}) });
    const flags = [true, false];
    const initial = names.reduce<Record<string, unknown>[]>((all, name) => all.flatMap(one => flags.map(flag => ({ ...one, [name]: flag }))), [{ step: "start" }]);
    const machine = c.machine("either", {
      state: State as never, command: Command, initial: initial as never,
      update: ((state: Record<string, any>, command: never) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
        advance: () => ({
          state: {
            step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(
              state.priced.$eq(true).$and(state.paid.$eq(true)).$and(state.stocked.$eq(true)).$or(state.packed.$eq(true).$and(state.booked.$eq(true)).$and(state.printed.$eq(true))), "done", "held"), state.step),
            ...Object.fromEntries(names.map(name => [name, state[name]])),
          },
          commands: [],
        }),
      } as never)) as never,
    });
    const diagram = drawn(v.diagramMachine(v.specifyMachine(machine as never, {}) as never, { view: byStep }));
    expect(diagram.text).toMatch(/ {4}\/\/ guard s\d+ --> s\d+: advance\n {4}\/\/ {3}any of\n {4}\/\/ {5}all of\n {4}\/\/ {7}\w+ = true/);
  });

  it("cuts at a group boundary where guardLimit is given, marks it with … as a member, and keeps the whole condition in the // guard line", () => {
    const diagram = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), {}), { view: byStep, guardLimit: 20 }));
    expect(readable(diagram.text)).toMatch(/ -> s\d+ \[label=" advance all of stocked = true … "/);
    expect(diagram.text).toContain("    //     unrestricted = true\n");
    expect(diagram.legend).toContain("legendCut");
    const whole = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), {}), { view: byStep }));
    expect(whole.legend).not.toContain("legendCut");
  });
});

describe("exclusive and exhaustive arrows", () => {
  it("counts, for each box and command with several arrows, the states, how they split between the arrows, and the overlap and the gaps", () => {
    const diagram = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), { conditions: { ...missing, ...unpaid, ...restricted } }), { view: byStep }));
    expect(diagram.checks).toStrictEqual([{
      from: "start", command: "advance", states: 16,
      arrows: [{ to: "blocked", states: 8 }, { to: "held", states: 4 }, { to: "done", states: 2 }, { to: "pending", states: 2 }],
      overlap: { count: 0 }, uncovered: { count: 0 }, status: "checked",
    }]);
    expect(diagram.text).toContain("    // check start / advance: 16 states, 8 + 4 + 2 + 2 take the arrows, overlap 0, uncovered 0");
    expect(diagram.notes.filter(note => note.includes("overlap") || note.includes("uncovered"))).toStrictEqual([]);
  });

  it("warns, with a state, where the conditions as drawn overlap or leave a state out", () => {
    const diagram = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), {}), { view: byStep, guardLimit: 20 }));
    const check = diagram.checks[0]!;
    expect(check.overlap.count).toBeGreaterThan(0);
    expect(check.overlap.example).toBeDefined();
    const warning = diagram.notes.find(note => note.includes("overlap"))!;
    expect(warning).toContain("advance from start");
    expect(warning).toContain("for example");
    expect(warning).toContain("stocked");
  });

  it("warns of a state no arrow's condition holds for", () => {
    const names = ["a", "b", "c", "d"] as const;
    const State = c.object({ step: c.enum(["start", "done", "held"] as const), a: c.boolean(), b: c.boolean(), c: c.boolean(), d: c.boolean() });
    type S = c.Infer<typeof State>;
    const Command = c.variants("type", { advance: c.object({}) });
    const flags = [true, false];
    const initial = names.reduce<Record<string, unknown>[]>((all, name) => all.flatMap(one => flags.map(flag => ({ ...one, [name]: flag }))), [{ step: "start" }]);
    const machine = c.machine("gap", {
      state: State, command: Command, initial: initial as never,
      update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
        advance: () => ({
          state: { step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(state.a.$eq(true).$and(state.b.$eq(true)).$or(state.c.$eq(true).$and(state.d.$eq(true))), "done", "held"), state.step), a: state.a, b: state.b, c: state.c, d: state.d },
          commands: [],
        }),
      } as never),
    });
    const diagram = drawn(v.diagramMachine(v.specifyMachine(machine, {}), { view: byStep, guardLimit: 25 }));
    expect(diagram.checks[0]!.uncovered.count).toBeGreaterThan(0);
    expect(diagram.notes.some(note => /no condition drawn on an arrow holds for/.test(note) && note.includes("for example"))).toBe(true);
  });

  it("counts a state where the command changes nothing as overlapping, where an arrow's condition holds for it too", () => {
    const State = c.object({ step: c.enum(["start", "a", "b"] as const), f: c.enum(["x", "y"] as const), g: c.boolean() });
    type S = c.Infer<typeof State>;
    const Command = c.variants("type", { advance: c.object({}) });
    const machine = c.machine("stay", {
      state: State, command: Command,
      initial: (["x", "y"] as const).flatMap(f => [true, false].map(g => ({ step: "start" as const, f, g }))),
      update: (state, command) => c.matchValue<typeof Command, { state: S; commands: readonly never[] }>(Command, command, {
        advance: () => ({
          state: { step: c.choose<S["step"]>(state.step.$eq("start"), c.choose<S["step"]>(state.g.$eq(false), "start", c.choose<S["step"]>(state.f.$eq("x"), "a", "b")), state.step), f: state.f, g: state.g },
          commands: [],
        }),
      } as never),
    });
    const diagram = drawn(v.diagramMachine(v.specifyMachine(machine, {}), { view: byStep }));
    expect(diagram.checks[0]!.overlap.count).toBe(2);
    expect(diagram.notes.some(note => note.includes("changes nothing") && note.includes("g=false"))).toBe(true);
  });

  it("checks nothing for a box whose command has one arrow", () => {
    const diagram = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), {}), { view: state => ({ step: state.step, paid: state.paid, stocked: state.stocked, unrestricted: state.unrestricted, note: state.note }) }));
    expect(diagram.checks).toStrictEqual([]);
  });
});

describe.skipIf(!dotAvailable)("structured conditions in the DOT layout", () => {
  it("draws the member lines of a condition, the names and the table of definitions without a label crossing a line or a box", () => {
    for (const options of [{}, { guardLimit: 20 }]) {
      for (const conditions of [undefined, { ...missing, ...unpaid, ...restricted }]) {
        const diagram = drawn(v.diagramMachine(v.specifyMachine(shopMachine(), conditions === undefined ? {} : { conditions }), { view: byStep, ...options }));
        expect(labelProblems(diagram.text)).toStrictEqual([]);
      }
    }
  });
});
