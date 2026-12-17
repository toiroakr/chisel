import type { Not } from "./is.js";

// Symbol.for, not Symbol(): the CLI loads spec files in a separate module graph. Kept apart from is.ts, and marked pure, so a bundle that never calls c.is does not carry it.
export const IS = /* @__PURE__ */ Symbol.for("chisel.is");
export const NOT = /* @__PURE__ */ Symbol.for("chisel.not");
export const ONE_OF = /* @__PURE__ */ Symbol.for("chisel.oneOf");
export const negated = <Value>(value: Value): Not<Value> => Object.freeze({ [NOT]: value });
