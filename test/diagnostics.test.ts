import { spawnSync } from "node:child_process";
import { readFileSync, readdirSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { resolve } from "node:path";
import { runCommand } from "@politty/zod";
import type { RunResult } from "@politty/zod";
import { describe, expect, it } from "vitest";
import { cli } from "../src/cli.js";
import { diagnostics, findDiagnostic, searchDiagnostics } from "../src/diagnostics.js";

const repoRoot = fileURLToPath(new URL("..", import.meta.url));
const run = (argv: string[]): Promise<RunResult> => runCommand(cli, argv, { captureLogs: true });
const stdoutOf = (result: RunResult): string => result.logs.entries.filter(entry => entry.stream === "stdout").map(entry => entry.message).join("\n");

// Every code written anywhere in src/ outside the table itself is a code the CLI can print.
function printedCodes(): string[] {
  const codes = new Set<string>();
  for (const file of readdirSync(resolve(repoRoot, "src"), { recursive: true, encoding: "utf8" })) {
    if (!file.endsWith(".ts") || file === "diagnostics.ts") continue;
    for (const match of readFileSync(resolve(repoRoot, "src", file), "utf8").matchAll(/\bCHISEL\d{3}\b/g)) codes.add(match[0]);
  }
  return [...codes].sort();
}

describe("the table of diagnostic codes", () => {
  it("has an entry for every code the CLI can print, and prints every entry", () => {
    expect(diagnostics.map(entry => entry.code).sort()).toStrictEqual(printedCodes());
  });

  it("gives every entry a meaning, an example and a fix", () => {
    for (const entry of diagnostics) {
      expect(entry.code).toMatch(/^CHISEL\d{3}$/);
      for (const text of [entry.title, entry.command, entry.meaning, entry.example, entry.fix]) expect(text.trim()).not.toBe("");
      expect(entry.example).toContain(entry.code);
    }
  });

  it("explains the code a real diagnostic line carries", async () => {
    const verify = await run(["verify", resolve(repoRoot, "test/fixtures/run-implementation-only.ts")]);
    const code = /error (CHISEL\d{3}):/.exec(stdoutOf(verify))?.[1];
    expect(findDiagnostic(code ?? "")?.command).toBe("verify");
  });
});

describe("chisel doc", () => {
  it("prints the meaning, an example and the fix of a code, whatever its case", async () => {
    for (const code of ["CHISEL001", "chisel001"]) {
      const result = await run(["doc", code]);
      expect(result.exitCode).toBe(0);
      expect(stdoutOf(result)).toContain("CHISEL001: A construction guarantee is not proved");
      for (const heading of ["Meaning", "Example", "Fix"]) expect(stdoutOf(result)).toContain(`\n${heading}\n`);
      expect(stdoutOf(result)).toContain("write the case with `model(id, builder)`");
    }
    const equivalent = await run(["doc", "CHISEL002"]);
    expect(equivalent.exitCode).toBe(0);
    expect(stdoutOf(equivalent)).toContain("CHISEL002: Two implementations are not proved equivalent");
    for (const heading of ["Meaning", "Example", "Fix"]) expect(stdoutOf(equivalent)).toContain(`\n${heading}\n`);
    expect(stdoutOf(equivalent)).toContain("install Lean 4");
  });

  it("lists the codes that match --search and fails when none does", async () => {
    const found = await run(["doc", "--search", "lean"]);
    expect(found.exitCode).toBe(0);
    expect(stdoutOf(found)).toContain("CHISEL002");
    expect(stdoutOf(found)).not.toContain("CHISEL001");
    expect(searchDiagnostics("model()").map(entry => entry.code)).toStrictEqual(["CHISEL001", "CHISEL002"]);
    const none = await run(["doc", "--search", "no such text"]);
    expect(none.exitCode).toBe(1);
    expect(String(none.error)).toContain("Known codes: CHISEL001, CHISEL002");
  });

  it("does not search by code or command, and refuses a code given with --search", async () => {
    expect(searchDiagnostics("CHISEL001")).toStrictEqual([]);
    const both = await run(["doc", "CHISEL001", "--search", "lean"]);
    expect(both.error?.name).toBe("UsageError");
  });

  it("refuses an unknown code, or none, naming the known codes", async () => {
    for (const argv of [["doc", "CHISEL999"], ["doc"]]) {
      const result = await run(argv);
      expect(result.error?.name).toBe("UsageError");
      expect(String(result.error)).toContain("Known codes: CHISEL001, CHISEL002");
    }
  });

  it("exits 2 for an unknown code from the executable", () => {
    const result = spawnSync(process.execPath, ["--import", "tsx", "src/cli.ts", "doc", "CHISEL999"], { cwd: repoRoot, encoding: "utf8" });
    expect(result.status).toBe(2);
    expect(result.stderr).toContain("Unknown diagnostic code CHISEL999. Known codes: CHISEL001, CHISEL002");
  }, 30_000);
});
