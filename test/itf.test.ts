import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { runCommand } from "@politty/zod";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { cli } from "../src/cli.js";
import { fromItf, toItf } from "../src/verification.js";

import { broken } from "./fixtures/itf-counter.spec.js";

const counterexample = () => {
  const report = v.checkMachine(broken);
  if (report.counterexample === undefined) throw new Error("expected a counterexample");
  return report.counterexample;
};

describe("ITF loop", () => {
  const lasso = { start: { n: 0 }, steps: [{ after: { n: 1 } }, { after: { n: 2 } }, { after: { n: 1 } }] };
  it("writes loopState as loop and reads it back", () => {
    const document = toItf({ ...lasso, loopState: 1 });
    expect(document.loop).toBe(1);
    expect(fromItf(JSON.stringify(document)).loop).toBe(1);
    expect(Object.keys(document)).toStrictEqual(["#meta", "vars", "loop", "states"]);
  });
  it("leaves loop out of a finite trace", () => {
    expect("loop" in toItf(lasso)).toBe(false);
    expect("loop" in fromItf(JSON.stringify(toItf(lasso)))).toBe(false);
  });
  it("takes the command index as the state only when each command is one step", () => {
    expect(toItf({ ...lasso, commands: [1, 2, 3], loop: 1 }).loop).toBe(1);
    expect(() => toItf({ ...lasso, commands: [1, 2], loop: 1 })).toThrow("loopState");
    expect(toItf({ ...lasso, commands: [1, 2], loop: 2, loopState: 1 }).loop).toBe(1);
  });
  it("refuses a loop that is no state", () => {
    for (const loopState of [4, -1, 1.5]) expect(() => toItf({ ...lasso, loopState })).toThrow("no state");
    expect(() => toItf({ ...lasso, loopState: 0 })).toThrow("not a lasso");
    expect(() => fromItf({ "#meta": { format: "ITF" }, vars: ["n"], states: [{ n: 1 }], loop: 1 })).toThrow("no index");
  });
});

describe("ITF trace export", () => {
  it("writes the shortest counterexample with one more state than it has steps", () => {
    const trace = counterexample();
    const document = toItf(trace, { source: "two steps" });
    expect(document["#meta"]).toMatchObject({ format: "ITF", status: "violation", source: "two steps", description: "Invariant at most one failed" });
    expect(document.states.length).toBe(trace.steps.length + 1);
    expect(document.vars).toStrictEqual(["state"]);
    expect(document.states.map(state => state["state"])).toStrictEqual([{ "#bigint": "0" }, { "#bigint": "1" }, { "#bigint": "2" }].slice(0, trace.steps.length + 1));
    expect(document.states.map(state => state["#meta"])).toStrictEqual(document.states.map((_, index) => ({ index })));
  });

  it("reads back the states it wrote", () => {
    const trace = { start: { n: 0, label: "a", ok: true, list: [1, 2], nested: { k: 3 }, big: 2n ** 70n }, reason: "r", steps: [
      { after: { n: 1, label: "b", ok: false, list: [], nested: { k: 4 }, big: -(2n ** 70n), note: undefined } }] };
    const text = JSON.stringify(toItf(trace));
    expect(fromItf(text).states).toStrictEqual([
      { n: 0, label: "a", ok: true, list: [1, 2], nested: { k: 3 }, big: 2n ** 70n },
      { n: 1, label: "b", ok: false, list: [], nested: { k: 4 }, big: -(2n ** 70n) }]);
    expect(fromItf(text, { integers: "bigint" }).states[0]!["n"]).toBe(0n);
    expect(fromItf(JSON.stringify(toItf(counterexample()))).states.map(state => state["state"])).toStrictEqual([0, 1, 2].slice(0, counterexample().steps.length + 1));
  });

  it("writes the tags Quint 0.35.0 writes for integers, lists and records", () => {
    expect(toItf({ start: { n: 0, l: [1], r: { a: true } }, steps: [] }).states[0]).toStrictEqual(
      { "#meta": { index: 0 }, l: [{ "#bigint": "1" }], n: { "#bigint": "0" }, r: { a: true } });
  });

  it("fails loudly on a value with no ITF tag", async () => {
    const { Decimal } = await import("decimal.js");
    const state = (value: unknown) => ({ start: { v: value }, steps: [] });
    expect(() => toItf(state(new Decimal("1.5")))).toThrow("no tag for a decimal, found at state 0.v");
    expect(() => toItf(state(1.5))).toThrow("no tag for the number 1.5");
    expect(() => toItf(state(null))).toThrow("no tag for null");
    expect(() => toItf(state(new Date(0)))).toThrow("no tag for");
    expect(() => toItf(state([undefined]))).toThrow("state 0.v[0]");
    expect(() => toItf(state({ "#bigint": "1" }))).toThrow("starting with #");
    expect(() => toItf({ start: { v: 1 }, steps: [{ after: { v: 1, extra: 2 } }] }, { vars: ["v"] })).toThrow("would be lost");
    expect(() => toItf({ start: 1, steps: [{ after: { v: 1 } }] })).toThrow("some states are objects");
    expect(() => fromItf(JSON.stringify({ "#meta": { format: "ITF" }, vars: ["a"], states: [{ a: { "#unserializable": "x" } }] }))).toThrow("#unserializable");
    expect(() => toItf({ start: { v: 1 }, steps: [] }, { vars: ["v", "typo"] })).toThrow('"typo", which no state holds');
    expect(() => fromItf("{}")).toThrow("Not an ITF document");
  });

  it("lists a field only some states hold", () => {
    const document = toItf({ start: { phase: "a" }, steps: [{ after: { phase: "b", extra: true } }] });
    expect(document.vars).toStrictEqual(["extra", "phase"]);
    expect(document.states.map(state => "extra" in state)).toStrictEqual([false, true]);
  });

  it("is written by model-check --out-itf", async () => {
    const directory = await mkdtemp(join(tmpdir(), "chisel-itf-"));
    try {
      const out = join(directory, "violation.itf.json");
      const file = fileURLToPath(new URL("fixtures/itf-counter.spec.ts", import.meta.url));
      const result = await runCommand(cli, ["model-check", file, "--out-itf", out], { captureLogs: true });
      expect(result.exitCode).toBe(1);
      const document = JSON.parse(await readFile(out, "utf8"));
      expect(document["#meta"].format).toBe("ITF");
      expect(document.states.length).toBe(3);
      const shop = fileURLToPath(new URL("fixtures/interleave-shop.spec.ts", import.meta.url));
      const interleaved = join(directory, "shop.itf.json");
      await runCommand(cli, ["model-check", shop, "--name", "unguarded shop", "--out-itf", interleaved], { captureLogs: true });
      expect(JSON.parse(await readFile(interleaved, "utf8")).states).toHaveLength(5);
      const tlaOut = join(directory, "tla.itf.json");
      const tla = await runCommand(cli, ["model-check", file, "--engine", "tla", "--out-itf", tlaOut], { captureLogs: true });
      expect(tla.exitCode).toBe(1);
      expect(String(tla.error)).not.toContain("--out-itf");
      expect(JSON.parse(await readFile(tlaOut, "utf8")).states.length).toBe(3);
    } finally { await rm(directory, { recursive: true, force: true }); }
  });
});
