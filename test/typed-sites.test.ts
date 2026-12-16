import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const Step = c.object({ n: c.int().min(0).max(3) });
const below3 = v.invariant<{ n: number }>("n stays below 3", state => state.n.$lt(3));

describe("a mutation site declared once, with the type of its context", () => {
  const target = c.site<{ to: number }>("next");
  const stepping = v.specifyMachine(c.machine("stepping", { state: Step, command: c.enum(["go"] as const), initial: [{ n: 0 }],
    update: state => ({ state: c.choose(state.n.$eq(0), target({ n: 1 as const }, { to: 1 }),
      c.choose(state.n.$eq(1), target({ n: 2 as const }, { to: 2 }), state)) }) as never }), { invariants: [below3] });

  it("names the place like mutationSite does and hands the replacement the context written beside it", () => {
    const own = v.checkMachine(stepping, { mutants: { "keeps its own target": c.mutant(target, context => ({ n: context.to })) } });
    expect(own.mutants).toMatchObject([{ description: "keeps its own target", status: "equivalent" }]);
    const jump = v.checkMachine(stepping, { mutants: { "jumps to three": c.mutant(target, () => ({ n: 3 })) } });
    expect(jump.mutants).toMatchObject([{ description: "jumps to three", status: "killed" }]);
  });

  it("takes the type of the context from the site, so a mutant needs no interface of its own", () => {
    c.mutant(target, context => ({ n: context.to }));
    // @ts-expect-error `to` is a number, so it has no `length`
    c.mutant(target, context => context.to.length);
    // @ts-expect-error the context has no field `from`
    c.mutant(target, context => context.from);
    // @ts-expect-error a function annotated with another context type is refused, not taken as a plain value
    c.mutant(target, (context: string) => context.length);
    c.mutant(target, { n: 3 });
  });

  it("is refused where the context does not match, before the machine is built", () => {
    // @ts-expect-error this site declares a context, so a place must give one
    target({ n: 1 as const });
    const none = c.site("plain");
    expect(() => none({ n: 1 })).not.toThrow();
    // @ts-expect-error this site declares no context
    none({ n: 2 }, { to: 1 });
    const optional = c.site<{ a: number } | undefined>("maybe");
    expect(() => optional({ n: 1 })).not.toThrow();
  });

  it("is the name a mutant replaces, so two sites cannot be mixed up", () => {
    expect(target.siteName).toBe("next");
    expect(c.mutant(target, () => ({ n: 3 }))).toStrictEqual({ next: expect.any(Function) });
  });

  it("composes several sites into one mutant by spreading", () => {
    const other = c.site("again");
    const twice = v.specifyMachine(c.machine("twice", { state: Step, command: c.enum(["go"] as const), initial: [{ n: 0 }],
      update: state => ({ state: c.choose(state.n.$eq(0), target({ n: 1 as const }, { to: 1 }), other({ n: 0 as const })) }) as never }), { invariants: [below3] });
    const report = v.checkMachine(twice, { mutants: { both: { ...c.mutant(target, () => ({ n: 3 })), ...c.mutant(other, () => ({ n: 0 })) } } });
    expect(report.mutants).toMatchObject([{ description: "both", status: "killed" }]);
  });

  it("refuses a second declaration under a name another declaration already placed, so one name never carries two context types", () => {
    const first = c.site<{ a: number }>("shared name");
    const second = c.site<{ b: string }>("shared name");
    first({ n: 1 }, { a: 1 });
    expect(() => second({ n: 2 }, { b: "x" })).toThrow("Mutation site shared name is declared twice");
    expect(() => first({ n: 3 }, { a: 2 })).not.toThrow();
  });

  it("refuses a mutant made from a declaration that another declaration under the same name already claimed, whichever came first", () => {
    const a = c.site<{ to: number }>("claimed");
    const b = c.site<{ label: string }>("claimed");
    a({ n: 1 }, { to: 1 });
    expect(() => c.mutant(b, context => ({ n: context.label.length }))).toThrow("Mutation site claimed is declared twice");
    expect(() => c.mutant(a, context => ({ n: context.to }))).not.toThrow();
  });

  it("takes the context type from the site alone, so a callback cannot narrow a context that may be undefined", () => {
    const optional = c.site<{ a: number } | undefined>("optional context");
    // @ts-expect-error the site permits undefined, so a callback that needs the field is refused
    c.mutant(optional, (context: { a: number }) => ({ n: context.a }));
    c.mutant(optional, context => ({ n: context?.a ?? 0 }));
  });

  it("accepts a site declared in one module graph when its mutant is made in another, as the CLI loads a spec file in a graph of its own", async () => {
    const { vi } = await import("vitest");
    vi.resetModules();
    const first = await import("../src/mutation-site.js");
    vi.resetModules();
    const second = await import("../src/mutation-site.js");
    expect(second.site).not.toBe(first.site);
    const shared = first.site<{ to: number }>("across graphs");
    shared({ n: 1 }, { to: 1 });
    expect(() => second.mutant(shared, context => ({ n: context.to }))).not.toThrow();
  });
});
