import { describe, expect, it } from "vitest";
import { fileURLToPath } from "node:url";
import { runCommand } from "@politty/zod";
import * as c from "../src/index.js";
import { cli } from "../src/cli.js";
import { specification as verified } from "../examples/verified.spec.js";
import { validate } from "./support/json-schema.js";
import schema from "../schema/report.schema.json" with { type: "json" };

const fixture = (path: string) => fileURLToPath(new URL(`../${path}`, import.meta.url));
const stages = ["disregards", "pairs", "ways", "walks", "constructions", "stops"];

describe("check --level", () => {
  it("answers satisfied for a spec the full level certifies, and undetermined naming the skipped stages for light", async () => {
    expect((await c.check(verified)).verdict).toBe("satisfied");
    const light = await c.check(verified, { level: "light" });
    expect(light.verdict).toBe("undetermined");
    expect(light.adequate).toBe(false);
    expect(light.skipped).toStrictEqual(stages);
  });

  it("leaves the report as it was without a level: no skipped field, and `full` is the same", async () => {
    const plain = await c.check(verified);
    expect("skipped" in plain).toBe(false);
    expect(await c.check(verified, { level: "full" })).toStrictEqual(plain);
  });

  it("does not enter the skipped phases", async () => {
    const phases: string[] = [];
    await c.check(verified, { level: "light", progress: phase => phases.push(phase) });
    expect(phases).toHaveLength(1);
  });

  it("keeps what rows show: a failing row is still not_satisfied in light", async () => {
    const average = c.behavior("average", {
      input: c.variants("kind", { request: c.object({ total: c.int().min(0).max(10), count: c.int().min(0).max(3) }) }),
      result: c.rational(),
      effects: c.variants("kind", {}),
    });
    const divide = c.implement(average, {
      cases: { request: c.model("divide", input => ({ result: c.quotient(input.total, input.count), effects: [] })) },
    });
    const specification = c.spec("average", { examples: c.examples(average, {}), implementation: divide });
    const full = await c.check(specification);
    const light = await c.check(specification, { level: "light" });
    expect(full.stops.map(stop => stop.status)).toStrictEqual(["may stop"]);
    expect(light.stops).toStrictEqual([]);
    expect(light.verdict).toBe("not_satisfied");
  });

  it("is a CLI option: light prints the skipped stages and exits 0 under --strict only where full would not certify", async () => {
    const light = await runCommand(cli, ["check", fixture("examples/verified.spec.ts"), "--level", "light"], { captureLogs: true });
    expect(light.exitCode).toBe(0);
    const text = light.logs.entries.map(entry => String(entry.message)).join("\n");
    expect(text).toContain("skipped stages (--level light): " + stages.join(", "));
    expect(text).toContain("adequacy: undetermined");
    const strict = await runCommand(cli, ["check", fixture("examples/verified.spec.ts"), "--level", "light", "--strict"], { captureLogs: true });
    expect(strict.exitCode).toBe(1);
    const full = await runCommand(cli, ["check", fixture("examples/verified.spec.ts"), "--strict"], { captureLogs: true });
    expect(full.exitCode).toBe(0);
    expect(full.logs.entries.map(entry => String(entry.message)).join("\n")).not.toContain("skipped stages");
  });

  it("writes skipped into the JSON document, which the schema accepts", async () => {
    const light = await runCommand(cli, ["check", fixture("examples/verified.spec.ts"), "--level", "light", "--json"], { captureLogs: true });
    const document = JSON.parse(String(light.logs.entries[0]!.message));
    expect(document.reports[0].skipped).toStrictEqual(stages);
    expect(validate(schema as never, document)).toStrictEqual([]);
  });

  it("refuses a level it does not know as a command line error", async () => {
    const result = await runCommand(cli, ["check", fixture("examples/verified.spec.ts"), "--level", "medium"], { captureLogs: true });
    expect(result.exitCode).toBe(2);
  });
});
