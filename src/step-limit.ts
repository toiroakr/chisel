import { fast } from "./fast.js";

// How many steps a template may take. What `terms` reads off functions is larger than a model written by hand: a law that tries every event of a list
// holds one copy of what the functions work out for each, so it is given more room. Kept beside the templates, and for every copy of chisel in the process.
const STEPS = Symbol.for("chisel.steps");
const given = ((globalThis as { [STEPS]?: WeakMap<object, number> })[STEPS] ??= new WeakMap<object, number>());

export const STEP_LIMIT = 100_000;
export const stepLimitOf = (template: unknown): number => (typeof template === "object" && template !== null || typeof template === "function" ? given.get(template) : undefined) ?? STEP_LIMIT;
export function allowSteps(template: unknown, steps: number): void { if (typeof template === "object" && template !== null) given.set(template, steps); }
fast.steps = stepLimitOf;
