import { describe, expect, it } from "vitest";
import { type LockEntry, runtimeChanged } from "../.github/scripts/runtime-lock-changed.mjs";

const lock = (packages: Record<string, LockEntry>) => ({ lockfileVersion: 3, packages });
const base = {
  "": { name: "@toiroakr/chisel", dependencies: { "decimal.js": "^10.6.0" }, devDependencies: { vitest: "^5.0.1" } },
  "node_modules/decimal.js": { version: "10.6.0", resolved: "https://r/decimal.js-10.6.0.tgz", integrity: "sha512-a" },
  "node_modules/vitest": { version: "5.0.1", resolved: "https://r/vitest-5.0.1.tgz", integrity: "sha512-b", dev: true },
};

describe("runtime-lock-changed", () => {
  it("ignores a change to a package only development installs", () => {
    const after = { ...base, "node_modules/vitest": { ...base["node_modules/vitest"], version: "5.0.2", integrity: "sha512-c" } };
    expect(runtimeChanged(lock(base), lock(after))).toBe(false);
  });

  it("tells a runtime dependency moved to another version", () => {
    const after = { ...base, "node_modules/decimal.js": { version: "10.6.1", resolved: "https://r/decimal.js-10.6.1.tgz", integrity: "sha512-d" } };
    expect(runtimeChanged(lock(base), lock(after))).toBe(true);
  });

  it("tells a range the package declares changed, and a runtime package added", () => {
    expect(runtimeChanged(lock(base), lock({ ...base, "": { ...base[""], dependencies: { "decimal.js": "^10.7.0" } } }))).toBe(true);
    expect(runtimeChanged(lock(base), lock({ ...base, "node_modules/zod": { version: "4.6.7" } }))).toBe(true);
  });

  it("tells an optional dependency the package declares added", () => {
    expect(runtimeChanged(lock(base), lock({ ...base, "": { ...base[""], optionalDependencies: { fsevents: "^2.3.3" } } }))).toBe(true);
  });
});
