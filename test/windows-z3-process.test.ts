import { describe, expect, it, vi } from "vitest";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { executeZ3 } from "../src/smt-machine.js";
import { runIsolated } from "../src/isolated.js";

const binary = process.env.CHISEL_TEST_Z3_FIXTURE;
function fixtureBinary(): string {
  if (!binary) throw new Error("CHISEL_TEST_Z3_FIXTURE must be set");
  return binary;
}

describe.skipIf(process.platform !== "win32" || !binary)("native Windows solver process lifecycle", () => {
  it.each(["extra", "stderr"])("rejects an unexpected response: %s", async mode => {
    vi.stubEnv("CHISEL_TEST_Z3_FIXTURE_MODE", mode);
    try {
      await expect(executeZ3({ binary: fixtureBinary(), query: "(assert true)", timeout: 5000 })).rejects.toThrow("Unexpected Z3 response");
    } finally { vi.unstubAllEnvs(); }
  });

  it("reports the fixture's nonzero exit", async () => {
    vi.stubEnv("CHISEL_TEST_Z3_FIXTURE_MODE", "exit");
    try {
      await expect(executeZ3({ binary: fixtureBinary(), query: "(assert true)", timeout: 5000 })).rejects.toMatchObject({ code: 1 });
    } finally { vi.unstubAllEnvs(); }
  });

  async function withHangingSolver(run: (marker: string) => Promise<void>) {
    const dir = await mkdtemp(join(tmpdir(), "chisel-z3-win-"));
    const marker = join(dir, "pid");
    vi.stubEnv("CHISEL_TEST_Z3_FIXTURE_MODE", "hang");
    vi.stubEnv("CHISEL_TEST_Z3_FIXTURE_PID", marker);
    let completed = false;
    try { await run(marker); completed = true; }
    finally {
      vi.unstubAllEnvs();
      // Clean up our fixture if a regression leaves it running.
      const pid = Number(await readFile(marker, "utf8").catch(() => ""));
      if (!completed && Number.isSafeInteger(pid) && pid > 0) {
        try { process.kill(pid, "SIGKILL"); } catch { /* already gone */ }
      }
      await rm(dir, { recursive: true, force: true });
    }
  }

  async function assertExited(marker: string) {
    const pid = Number(await readFile(marker, "utf8"));
    expect(Number.isSafeInteger(pid) && pid > 0).toBe(true);
    expect(() => process.kill(pid, 0)).toThrow(expect.objectContaining({ code: "ESRCH" }));
  }

  async function waitForFixture(marker: string) {
    await vi.waitFor(async () => expect(Number(await readFile(marker, "utf8"))).toBeGreaterThan(0), { timeout: 5000 });
  }

  it("terminates the solver at the proof deadline", async () => {
    await withHangingSolver(async marker => {
      const result = executeZ3({ binary: fixtureBinary(), query: "(assert true)", timeout: 10000 });
      const rejected = expect(result).rejects.toThrow();
      try { await waitForFixture(marker); } finally { await rejected; }
      await assertExited(marker);
    });
  }, 20000);

  it("terminates the solver on explicit abort", async () => {
    await withHangingSolver(async marker => {
      const abort = new AbortController();
      const result = executeZ3({ binary: fixtureBinary(), query: "(assert true)", timeout: 30000 }, abort.signal);
      const rejected = expect(result).rejects.toThrow();
      try {
        await waitForFixture(marker);
      } finally { abort.abort(); await rejected; }
      await assertExited(marker);
    });
  }, 10000);

  it("terminates the solver when the isolated CLI times out", async () => {
    await withHangingSolver(async marker => {
      const path = fileURLToPath(new URL("../examples/open-machine.spec.ts", import.meta.url));
      const result = runIsolated(["prove-machine", path, "--backend", "smt", "--z3", fixtureBinary(), "--timeout", "30000"], 15000);
      try { await waitForFixture(marker); } finally { expect((await result).error).toContain("worker was terminated"); }
      await assertExited(marker);
    });
  }, 30000);
});
