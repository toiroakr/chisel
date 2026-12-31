import { defineConfig } from "vitest/config";
import { source } from "./src/source.js";

export default defineConfig({
  // What `terms` reads of the machines the tests write with values.
  plugins: [source()],
  test: {
    include: ["test/**/*.test.ts"],
    setupFiles: ["test/support/temporal.ts", "test/support/checks.ts"],
    coverage: {
      provider: "v8",
      include: ["src/**"],
    },
  },
});
