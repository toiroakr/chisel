import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import "../src/verification.js";
import { holds, rootTerm } from "../src/rule.js";

describe("a read by name once the verification entry is loaded", () => {
  const state = rootTerm<Record<string, unknown>>("state");

  it("reads a name Object.prototype has but the state does not as absent, as the interpreted read does", () => {
    const missing = holds(c.at(state, "missing").$eq("zzz"), { state: { x: true } });
    for (const name of ["toString", "constructor", "valueOf"]) expect(holds(c.at(state, name).$eq("zzz"), { state: { x: true } }), name).toBe(missing);
  });

  it("still reads an own field with such a name", () => {
    expect(holds(c.at(state, "toString").$eq(true), { state: { toString: true } })).toBe(true);
  });
});
