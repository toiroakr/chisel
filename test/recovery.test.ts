import { describe, expect, it } from "vitest";
import { checkRecovery } from "../src/verification.js";

// A release that creates a table, gives it a permission and records that it is done.
interface Remote { table: boolean; permission: boolean; done: boolean }
const EMPTY: Remote = { table: false, permission: false, done: false };

function release(plan: (remote: Remote, write: (name: string, change: Partial<Remote>) => void) => void | Promise<void>) {
  let remote = { ...EMPTY };
  return {
    reset: (state: Remote) => { remote = { ...state }; },
    read: () => ({ ...remote }),
    run: (wrote: (name: string) => void) => plan({ ...remote }, (name, change) => {
      remote = { ...remote, ...change };
      wrote(name);
    }),
  };
}

const rerunnable = release((remote, write) => {
  if (!remote.table) write("create table", { table: true });
  if (!remote.permission) write("create permission", { permission: true });
  if (!remote.done) write("record", { done: true });
});

describe("checkRecovery", () => {
  it("passes when every rerun ends where the uninterrupted run does", async () => {
    expect(await checkRecovery(rerunnable, { start: EMPTY })).toStrictEqual({
      status: "passed", states: 4, interruptions: 6, accepted: 0, settled: { table: true, permission: true, done: true },
    });
  });

  it("names the writes before the death after which a rerun ends elsewhere", async () => {
    const forgetsPermission = release((remote, write) => {
      if (!remote.table) {
        write("create table", { table: true });
        write("create permission", { permission: true });
      }
      if (!remote.done) write("record", { done: true });
    });

    const report = await checkRecovery(forgetsPermission, { start: EMPTY });

    expect(report).toMatchObject({
      status: "failed",
      failure: {
        interrupted: [["create table"]],
        rerun: ["record"],
        actual: { table: true, permission: false, done: true },
        reason: "Interrupted after create table, the rerun ends in {\"table\":true,\"permission\":false,\"done\":true}, not in {\"table\":true,\"permission\":true,\"done\":true}",
      },
    });
  });

  it("finds what only a second interruption breaks", async () => {
    // The rerun repairs the permission last, so only a death between its record and the repair leaves it missing for good.
    const repairsLate = release((remote, write) => {
      if (remote.done) return;
      if (!remote.table) {
        write("create table", { table: true });
        write("create permission", { permission: true });
      }
      write("record", { done: true });
      if (!remote.permission && remote.table) write("repair permission", { permission: true });
    });

    const report = await checkRecovery(repairsLate, { start: EMPTY });

    expect(report).toMatchObject({ status: "failed", failure: { interrupted: [["create table"], ["record"]], rerun: [] } });
  });

  it("reports a rerun that refuses, with what it threw", async () => {
    const refusal = new Error("drift");
    const refuses = release((remote, write) => {
      if (remote.table && !remote.done) throw refusal;
      if (!remote.table) write("create table", { table: true });
      if (!remote.done) write("record", { done: true });
    });

    const report = await checkRecovery(refuses, { start: EMPTY });

    expect(report.status === "failed" && report.failure.threw).toBe(refusal);
    expect(report).toMatchObject({ failure: { interrupted: [["create table"]], reason: "Interrupted after create table, the rerun threw \"drift\"" } });
  });

  it("counts a stop the caller accepts apart from a recovery", async () => {
    const refuses = release((remote, write) => {
      if (remote.table && !remote.done) throw new Error("settle first");
      if (!remote.table) write("create table", { table: true });
      if (!remote.done) write("record", { done: true });
    });

    const report = await checkRecovery(refuses, {
      start: EMPTY,
      accepts: ({ threw, state }) => state.table && threw instanceof Error && threw.message === "settle first",
    });

    expect(report).toMatchObject({ status: "passed", accepted: 1 });
  });

  it("lists up to maxFailures states a rerun does not recover from", async () => {
    const neverAgain = release((remote, write) => {
      if (remote.table) throw new Error("exists");
      write("create table", { table: true });
      write("create permission", { permission: true });
      write("record", { done: true });
    });

    const all = await checkRecovery(neverAgain, { start: EMPTY, maxFailures: 10 });
    const two = await checkRecovery(neverAgain, { start: EMPTY, maxFailures: 2 });

    expect(all.status === "failed" && all.failures.map(failure => failure.interrupted)).toStrictEqual([
      [["create table"]],
      [["create table", "create permission"]],
      [["create table", "create permission", "record"]],
    ]);
    expect(two.status === "failed" && two.failures.length).toBe(2);
  });

  it("is undetermined, not passed, when maxStates cuts the search", async () => {
    expect(await checkRecovery(rerunnable, { start: EMPTY, maxStates: 2 })).toMatchObject({
      status: "undetermined", reason: "maxStates (2) was reached with states left to rerun from",
    });
  });

  it("throws when the uninterrupted run fails, since nothing says where a rerun should end", async () => {
    const broken = release(() => { throw new Error("no login"); });

    await expect(checkRecovery(broken, { start: EMPTY })).rejects.toThrow("The run threw \"no login\" without an interruption");
  });

  it("throws when the outside changed without the run telling it", async () => {
    let remote = { ...EMPTY };
    const silent = {
      reset: (state: Remote) => { remote = { ...state }; },
      read: () => remote,
      run: (wrote: (name: string) => void) => {
        remote = { ...remote, table: true };
        wrote("create table");
        remote = { ...remote, done: true };
      },
    };

    await expect(checkRecovery(silent, { start: EMPTY })).rejects.toThrow("The state changed after create table without a call of wrote");
  });

  it("keeps the state each write left, whatever later writes do to the same object", async () => {
    const log: string[] = [];
    const appends = {
      reset: (state: string[]) => { log.splice(0, log.length, ...state); },
      read: () => log,
      run: async (wrote: (name: string) => void) => {
        for (const name of ["a", "b"]) {
          await Promise.resolve();
          if (log.includes(name)) continue;
          log.push(name);
          wrote(name);
        }
      },
    };

    expect(await checkRecovery(appends, { start: [] })).toMatchObject({ status: "passed", states: 3, settled: ["a", "b"] });
  });

  it("refuses a state it cannot copy, even where the run catches what its fakes throw", async () => {
    const tables = new Map<string, boolean>();
    const swallows = {
      reset: () => { tables.clear(); },
      read: () => tables.size === 0 ? {} : { tables },
      run: (wrote: (name: string) => void) => {
        tables.set("A", true);
        try { wrote("create A"); } catch { /* the command goes on */ }
      },
    };

    await expect(checkRecovery<object>(swallows, { start: {} })).rejects.toThrow("$.tables of the state is a Map, which is not copied");
  });

  it("refuses an accepts that does not answer a boolean", async () => {
    const refuses = release((remote, write) => {
      if (remote.table) throw new Error("exists");
      write("create table", { table: true });
    });

    await expect(checkRecovery(refuses, { start: EMPTY, accepts: (() => undefined) as never })).rejects.toThrow("accepts must answer a boolean");
  });

  it("throws for a write after the run ended, even where the command catches it", async () => {
    let remote = { created: false, logged: false };
    let logged = Promise.resolve();
    const forgetsToWait = {
      reset: async (state: typeof remote) => { await logged; remote = { ...state }; },
      read: () => ({ ...remote }),
      run: (wrote: (name: string) => void) => {
        remote = { ...remote, created: true };
        wrote("create");
        logged = new Promise<void>(resolve => setTimeout(resolve, 1)).then(() => {
          remote = { ...remote, logged: true };
          try { wrote("log"); } catch { /* the command goes on */ }
        });
      },
    };

    await expect(checkRecovery(forgetsToWait, { start: remote })).rejects.toThrow("log was written after the run ended");
  });

  it("throws when reset leaves a part of the state of the run before", async () => {
    let remote = { ...EMPTY };
    const forgetful = {
      reset: ({ table, done }: Remote) => { remote = { ...remote, table, done }; },
      read: () => ({ ...remote }),
      run: (wrote: (name: string) => void) => {
        if (!remote.table) {
          remote = { ...remote, table: true };
          wrote("create table");
          remote = { ...remote, permission: true };
          wrote("create permission");
        }
      },
    };

    await expect(checkRecovery(forgetful, { start: EMPTY })).rejects.toThrow("reset did not put back the state it was given");
  });

  it("takes a write that leaves null", async () => {
    let remote: number | null = 1;
    const clears = {
      reset: (state: number | null) => { remote = state; },
      read: () => remote,
      run: (wrote: (name: string) => void) => { remote = null; wrote("clear"); },
    };

    expect(await checkRecovery<number | null>(clears, { start: 1 })).toMatchObject({ status: "passed", settled: null });
  });

  it.each([
    ["an object", { [Symbol("checkpoint")]: 1 }],
    ["an array", Object.assign([], { [Symbol("checkpoint")]: 1 })],
  ])("refuses a field of %s keyed by a symbol, which is not copied", async (_holder, start) => {
    const idle = { reset: () => {}, read: () => start, run: () => {} };

    await expect(checkRecovery<object>(idle, { start })).rejects.toThrow("$ of the state has a field keyed by Symbol(checkpoint)");
  });

  it("writes both states whole, so the reason shows a difference far into them", async () => {
    const tables = "x".repeat(2000);
    let remote = { tables: "", checkpoint: 0 };
    const forgetsCheckpoint = {
      reset: (state: typeof remote) => { remote = state; },
      read: () => remote,
      run: (wrote: (name: string) => void) => {
        if (remote.tables !== "") return;
        remote = { ...remote, tables };
        wrote("create tables");
        remote = { ...remote, checkpoint: 1 };
        wrote("record");
      },
    };

    const report = await checkRecovery(forgetsCheckpoint, { start: remote });

    expect(report.failure?.reason).toContain('","checkpoint":0}, not in {');
    expect(report.failure?.reason).toMatch(/"checkpoint":1\}$/u);
  });
});

describe("checkRecovery with writeErrors", () => {
  const writeErrors = { refused: (name: string) => new Error(`${name} refused`), lost: (name: string) => new Error(`${name} timed out`) };

  // The outside as a client the command calls, which throws as the real one would.
  function command(run: (write: (name: string, change: Partial<Remote>) => void, read: () => Remote) => void) {
    let remote = { ...EMPTY };
    return {
      reset: (state: Remote) => { remote = { ...state }; },
      read: () => ({ ...remote }),
      run: (wrote: (name: string) => void, writing: (name: string) => void) => run((name, change) => {
        writing(name);
        remote = { ...remote, ...change };
        wrote(name);
      }, () => ({ ...remote })),
    };
  }
  const inOrder = command((write, read) => {
    if (!read().table) write("create table", { table: true });
    if (!read().permission) write("create permission", { permission: true });
    if (!read().done) write("record", { done: true });
  });

  it("passes a command that stops at the error and is run again", async () => {
    expect(await checkRecovery(inOrder, { start: EMPTY, writeErrors })).toStrictEqual({
      status: "passed", states: 4, interruptions: 6, writeFailures: 12, accepted: 0, settled: { table: true, permission: true, done: true },
    });
  });

  it("finds a run that ends without an error though a write was refused", async () => {
    const swallows = command((write, read) => {
      if (!read().table) write("create table", { table: true });
      if (!read().permission) try { write("create permission", { permission: true }); } catch { /* warned, and goes on */ }
      if (!read().done) write("record", { done: true });
    });

    expect((await checkRecovery(swallows, { start: EMPTY })).status).toBe("passed");
    expect(await checkRecovery(swallows, { start: EMPTY, writeErrors })).toMatchObject({
      status: "failed",
      failure: {
        interrupted: [], rerun: ["create table", "record"],
        failedWrites: [{ name: "create permission", kind: "refused", run: 0, after: 1 }],
        reason: "The run where create permission was refused ends without an error in {\"table\":true,\"permission\":false,\"done\":true}, not in {\"table\":true,\"permission\":true,\"done\":true}",
      },
    });
  });

  it("finds a state only the handler of a failed write leaves", async () => {
    // The handler takes the table back but leaves the permission, which a rerun does not expect without its table.
    const undoes = command((write, read) => {
      if (read().permission && !read().table) throw new Error("a permission with no table");
      if (!read().table) write("create table", { table: true });
      if (!read().permission) write("create permission", { permission: true });
      if (!read().done) try { write("record", { done: true }); } catch (error) {
        if (!read().done) write("drop table", { table: false });
        throw error;
      }
    });

    expect((await checkRecovery(undoes, { start: EMPTY })).status).toBe("passed");
    expect((await checkRecovery(undoes, { start: EMPTY, writeErrors: { lost: writeErrors.lost } })).status).toBe("passed");
    expect(await checkRecovery(undoes, { start: EMPTY, writeErrors })).toMatchObject({
      status: "failed",
      failure: {
        interrupted: [["create table", "create permission", "drop table"]], rerun: [],
        failedWrites: [{ name: "record", kind: "refused", run: 0, after: 2 }],
        reason: "Interrupted after drop table in a run where record was refused, the rerun threw \"a permission with no table\"",
      },
    });
  });

  it("finds a handler that takes a lost answer for a refusal", async () => {
    const assumesRefused = command((write, read) => {
      if (read().done) return;
      if (!read().table) write("create table", { table: true });
      if (!read().permission) write("create permission", { permission: true });
      try { write("record", { done: true }); } catch { write("drop permission", { permission: false }); throw new Error("rolled back"); }
    });

    expect((await checkRecovery(assumesRefused, { start: EMPTY, writeErrors: { refused: writeErrors.refused } })).status).toBe("passed");
    const report = await checkRecovery(assumesRefused, { start: EMPTY, writeErrors });

    expect(report).toMatchObject({ failure: { failedWrites: [{ name: "record", kind: "lost", run: 0, after: 2 }], interrupted: [["create table", "create permission", "record", "drop permission"]] } });
    expect(report.failure?.reason).toMatch(/^Interrupted after drop permission in a run where the answer to record was lost, the rerun ends in /u);
  });

  it("leaves out a write no error is answered for, and takes a retry of the failed write", async () => {
    const retries = command((write, read) => {
      const twice = (name: string, change: Partial<Remote>) => { try { write(name, change); } catch { write(name, change); } };
      if (!read().table) twice("create table", { table: true });
      if (!read().done) twice("record", { done: true });
    });

    expect(await checkRecovery(retries, { start: EMPTY, writeErrors: { refused: name => name === "record" ? new Error("busy") : undefined } }))
      .toMatchObject({ status: "passed", states: 3, writeFailures: 2 });
  });

  it("hands accepts the failed writes", async () => {
    const swallows = command((write, read) => {
      if (!read().table) write("create table", { table: true });
      try { if (!read().done) write("record", { done: true }); } catch { /* the next run records it */ }
    });

    expect(await checkRecovery(swallows, {
      start: EMPTY, writeErrors, accepts: ({ failedWrites, interrupted }) => failedWrites?.some(({ name, run }) => name === "record" && run === interrupted.length) ?? false,
    })).toMatchObject({ status: "passed", accepted: 2 });
  });

  it("throws for a fake that does not call writing, for a run that writes in another order, and for no kind of error", async () => {
    let turn = 0;
    const shuffles = command(write => { for (const name of turn++ % 2 === 0 ? ["a", "b"] : ["b", "a"]) write(name, name === "a" ? { table: true } : { done: true }); });

    await expect(checkRecovery(rerunnable, { start: EMPTY, writeErrors })).rejects.toThrow("create table was written without a call of writing right before it");
    await expect(checkRecovery(shuffles, { start: EMPTY, writeErrors })).rejects.toThrow("did not write in the same order twice, so a could not be made to fail");
    await expect(checkRecovery(inOrder, { start: EMPTY, writeErrors: {} })).rejects.toThrow("writeErrors takes refused, lost or both");
  });
});

describe("checkRecovery with groupBy", () => {
  interface Tables { a: boolean; b: boolean; c: boolean; done: boolean }
  const START: Tables = { a: false, b: false, c: false, done: false };
  let tables = START;
  // Refuses to go on from a half-made set of tables, and forgets nothing else.
  const halfMade = {
    reset: (state: Tables) => { tables = state; },
    read: () => tables,
    run: (wrote: (name: string) => void) => {
      if (tables.done) return;
      if (tables.c) throw new Error("not recorded");
      if (tables.a) throw new Error("drift");
      for (const name of ["a", "b", "c", "done"] as const) { tables = { ...tables, [name]: true }; wrote(name); }
    },
  };

  it("keeps the first failure of each outcome and counts the rest", async () => {
    const report = await checkRecovery(halfMade, { start: START, groupBy: "outcome" });

    expect(report.failures?.map(({ group, alike, interrupted }) => ({ group, alike, interrupted }))).toStrictEqual([
      { group: "threw \"drift\"", alike: 1, interrupted: [["a"]] },
      { group: "threw \"not recorded\"", alike: 0, interrupted: [["a", "b", "c"]] },
    ]);
  });

  it("names the places an end differs at", async () => {
    let remote: { tables: Record<string, boolean>; log: number[] } = { tables: {}, log: [] };
    const forgets = {
      reset: (state: typeof remote) => { remote = state; },
      read: () => remote,
      run: (wrote: (name: string) => void) => {
        if (remote.log.length > 0) return;
        remote = { ...remote, log: [1] }; wrote("log");
        remote = { ...remote, tables: { a: true } }; wrote("a");
        remote = { ...remote, log: [2] }; wrote("log again");
      },
    };

    expect((await checkRecovery(forgets, { start: remote, groupBy: "outcome" })).failures?.map(({ group }) => group)).toStrictEqual(["differs at $.log[0], $.tables.a", "differs at $.log[0]"]);
  });

  it("groups by what the caller answers, up to maxFailures groups", async () => {
    const all = await checkRecovery(halfMade, { start: START, groupBy: () => "refuses" });
    const one = await checkRecovery(halfMade, { start: START, groupBy: "outcome", maxFailures: 1 });

    expect(all).toMatchObject({ failure: { group: "refuses", alike: 2 }, failures: [{}] });
    expect(one.failures).toHaveLength(1);
    await expect(checkRecovery(halfMade, { start: START, groupBy: (() => 1) as never })).rejects.toThrow("groupBy must answer a string");
    await expect(checkRecovery(halfMade, { start: START, groupBy: "cause" as never })).rejects.toThrow("groupBy must be \"outcome\"");
  });
});
