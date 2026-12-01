import { beforeEach, describe, expect, it, vi } from "vitest";

beforeEach(() => vi.resetModules());

const leftOutRead = (c: Pick<typeof import("../src/runtime.js"), "object" | "int">) => () => c.object({ a: c.int().optional() }).refine(v => v.a.$gte(1));

describe("declaration checks", () => {
  it("are left out by the package root alone", async () => {
    const c = await import("../src/runtime.js");
    expect(leftOutRead(c)).not.toThrow();
  });

  it("run once the checks entry has been imported", async () => {
    await import("../src/checks.js");
    const c = await import("../src/runtime.js");
    expect(leftOutRead(c)).toThrow("which may be left out");
  });

  it("run through the full entry", async () => {
    const c = await import("../src/index.js");
    expect(leftOutRead(c)).toThrow("which may be left out");
  });

  it("leave a placeholder at its kind's value in the root, and make it keep the invariants once imported", async () => {
    const root = await import("../src/runtime.js");
    expect(root.int().min(5).placeholder()).toBe(0);
    await import("../src/checks.js");
    expect(root.int().min(5).placeholder()).toBe(5);
  });
});
