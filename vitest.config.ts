import { defineConfig } from "vitest/config";

export default defineConfig({
  test: {
    include: ["test/**/*.test.ts"],
    setupFiles: ["test/support/temporal.ts", "test/support/checks.ts"],
    coverage: {
      provider: "v8",
      include: ["src/**"],
    },
  },
});
