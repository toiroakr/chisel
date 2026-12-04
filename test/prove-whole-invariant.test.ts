import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

describe("an inductive proof of a state and a command with an invariant on the whole record", () => {
  const State = c.object({ phase: c.enum(["open", "closed"] as const), onHand: c.int().min(0), reserved: c.int().min(0) })
    .refine("reserved within on hand", state => state.reserved.$lte(state.onHand));
  const Command = c.object({ amount: c.int().min(0), limit: c.int().min(0) })
    .refine("amount within limit", command => command.amount.$lte(command.limit));
  const initial = [{ phase: "open" as const, onHand: 5, reserved: 2 }];
  const invariants: never[] = [];

  it("proves a step that writes fields the invariant on the state keeps", async () => {
    const declaration = c.machine("whole kept", { state: State, command: Command, initial,
      update: state => ({ state: { phase: "closed" as const, onHand: state.onHand, reserved: state.reserved } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "proved" });
  }, 60_000);

  // The machine above with only the written fields changed is "proved", which tells a refuted step from an unrelated failure.
  it("does not claim a proof of a step that writes fields the invariant on the state refuses", async () => {
    const declaration = c.machine("whole broken", { state: State, command: Command, initial,
      update: () => ({ state: { phase: "closed" as const, onHand: 4, reserved: 5 } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof.status).toBe("undetermined");
    expect(proof.obligations.map(item => item.name)).toStrictEqual(["initial", "state contract", "emitted commands"]);
    for (const item of proof.obligations) {
      expect(item.status).toBe("undetermined");
      expect(item.reason).toEqual(expect.any(String));
      expect(item.reason).not.toBe("");
    }
  }, 180_000);

  // The state keeps `used <= cap` only because the command does: the step copies both fields of the command, so it is proved with the
  // invariant on the command and not without it.
  const Level = c.object({ used: c.int().min(0), cap: c.int().min(0) }).refine("used within cap", level => level.used.$lte(level.cap));
  const levelInitial = [{ used: 1, cap: 3 }];
  const copy = (command: { amount: unknown; limit: unknown }) => ({ state: { used: command.amount as never, cap: command.limit as never } });

  it("uses the invariant on the command to prove a step that relies on it", async () => {
    const declaration = c.machine("command relied on", { state: Level, command: Command, initial: levelInitial,
      update: (_state, command) => copy(command) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "proved" });
  }, 60_000);

  it("does not claim that proof when the command has no such invariant", async () => {
    const Loose = c.object({ amount: c.int().min(0), limit: c.int().min(0) });
    const declaration = c.machine("command not relied on", { state: Level, command: Loose, initial: levelInitial,
      update: (_state, command) => copy(command) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof.status).toBe("undetermined");
  }, 180_000);
});
