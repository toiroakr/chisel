import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { domainOf } from "../src/domain.js";

describe("listing the values of an array", () => {
  it("lists every length up to a long maximum, one array each", () => {
    const domain = domainOf(c.array(c.literal(true)).max(300) as never, 100000);
    expect(domain.values).toHaveLength(301);
    expect((domain.values as unknown[][]).every((value, length) => value.length === length)).toBe(true);
    expect(domain.exhaustive).toBe(true);
  });

  it("lists the same values in the same order as before", () => {
    const domain = domainOf(c.array(c.enum(["a", "b"])).max(2) as never, 100);
    expect(domain.values).toStrictEqual([[], ["a"], ["b"], ["a", "a"], ["a", "b"], ["b", "a"], ["b", "b"]]);
    expect(domain.exhaustive).toBe(true);
  });

  it("keeps the first values in order and says so when the limit cuts the listing short", () => {
    const domain = domainOf(c.array(c.enum(["a", "b"])).min(3).max(3) as never, 5);
    expect(domain.values).toStrictEqual([["a", "a", "a"], ["a", "a", "b"], ["a", "b", "a"], ["a", "b", "b"], ["b", "a", "a"]]);
    expect(domain.exhaustive).toBe(false);
  });
});
