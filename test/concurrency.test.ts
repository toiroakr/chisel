import { describe, expect, it } from "vitest";
import { checkConcurrency, type ConcurrencySide, type ConcurrencyStep } from "../src/verification.js";

interface Stock { onHand: number; sold: string[] }
type Operation = (tx: Tx) => Promise<unknown>;
interface Tx {
  read(): Promise<Stock>;
  write(change: Partial<Stock>): Promise<void>;
  lock(name?: string): Promise<void>;
  commit(): Promise<void>;
}

// A store whose rows are read as they are, with locks held until the commit.
function store(start: Stock, asksWaiting = true) {
  let opened = 0;
  let closed = 0;
  return {
    counts: () => ({ opened, closed }),
    open: () => {
      opened++;
      let stock: Stock = structuredClone(start);
      const holders = new Map<string, ConcurrencySide>();
      const waits: Record<ConcurrencySide, boolean> = { first: false, second: false };
      return {
        read: () => structuredClone(stock),
        close: () => { closed++; },
        ...(asksWaiting ? { waiting: (side: ConcurrencySide) => waits[side] } : {}),
        run: async (operation: Operation, step: ConcurrencyStep, side: ConcurrencySide) => {
          const release = () => { for (const [name, holder] of holders) if (holder === side) holders.delete(name); };
          try {
            return await operation({
              read: () => step("read", () => structuredClone(stock)),
              write: change => step("write", () => { stock = { ...stock, ...change }; }),
              commit: () => step("commit", release),
              lock: (name = "stock") => step(`lock ${name}`, async () => {
                while (holders.has(name) && holders.get(name) !== side) { waits[side] = true; await new Promise(resolve => setTimeout(resolve, 1)); }
                waits[side] = false;
                holders.set(name, side);
              }),
            });
          } finally { release(); }
        },
      };
    },
  };
}

const sell = (count: number, locks: boolean): Operation => async tx => {
  if (locks) await tx.lock();
  const { onHand } = await tx.read();
  if (onHand < count) throw new Error("sold out");
  await tx.write({ onHand: onHand - count });
  await tx.commit();
  return "sold";
};
const START: Stock = { onHand: 5, sold: [] };

describe("checkConcurrency", () => {
  it("finds an update lost between a read and the write that follows it", async () => {
    const report = await checkConcurrency(store(START), { operations: { sellOne: sell(1, false), sellTwo: sell(2, false) }, pairs: [["sellOne", "sellTwo"]] });

    expect(report).toMatchObject({
      status: "failed",
      orders: 4,
      pairs: [{ operations: ["sellOne", "sellTwo"], orders: 4, failed: 2, accepted: 0 }],
      failure: {
        kind: "state",
        stopped: { side: "first", after: 1, before: "write" },
        state: { onHand: 4 },
        answers: [{ value: "sold" }, { value: "sold" }],
        serial: [{ state: { onHand: 2 } }, { state: { onHand: 2 } }],
        alike: 1,
        reason: "With sellTwo run while sellOne was held before its step 2 (write), the state is one neither serial order ends in: it differs at $.onHand",
      },
    });
    expect(report.failure?.steps.map(({ side, name }) => `${side} ${name}`)).toStrictEqual(["first read", "second read", "second write", "second commit", "first write", "first commit"]);
  });

  it("passes when a lock makes one wait for the other, for each pair and each operation with itself", async () => {
    const subject = store(START);
    const report = await checkConcurrency(subject, { operations: { sellOne: sell(1, true), sellTwo: sell(2, true) } });

    expect(report).toStrictEqual({
      status: "passed",
      orders: 18,
      pairs: [["sellOne", "sellOne"], ["sellOne", "sellTwo"], ["sellTwo", "sellTwo"]].map(operations => ({ operations, orders: 6, failed: 0, accepted: 0 })),
    });
    expect(subject.counts().closed).toBe(subject.counts().opened);
  });

  it("reports the same whether worlds are open one at a time or several", async () => {
    const operations = { sellOne: sell(1, false), locked: sell(2, true) };
    expect(await checkConcurrency(store(START), { operations, parallel: 4 })).toStrictEqual(await checkConcurrency(store(START), { operations }));
  });

  it("tells an answer no serial order gives from a state none ends in, and lets the caller accept it", async () => {
    // Refused by a unique index, and not by the check before it: the state is right, and the error is not the business one.
    const register: Operation = async tx => {
      if ((await tx.read()).sold.includes("A")) throw new Error("already registered");
      await tx.lock();
      const { sold } = await tx.read();
      if (sold.includes("A")) throw new Error("unique violation");
      await tx.write({ sold: ["A"] });
      await tx.commit();
      return "registered";
    };
    const operations = { register };
    const report = await checkConcurrency(store(START), { operations });
    expect(report).toMatchObject({ status: "failed", failures: [{ kind: "answer" }] });
    expect(report.failure?.reason).toContain("the answers are none a serial order gives: register threw \"unique violation\"");

    const accepted = await checkConcurrency(store(START), { operations,
      accepts: ({ kind, answers }) => kind === "answer" && answers.some(({ threw }) => threw instanceof Error && threw.message === "unique violation") });
    expect(accepted).toMatchObject({ status: "passed", pairs: [{ failed: 0, accepted: report.pairs[0]!.failed }] });
  });

  it("takes the state one leaves alone as right where the other threw", async () => {
    let asked = 0;
    const conflict: Operation = async tx => {
      const before = await tx.read();
      await tx.lock();
      if ((await tx.read()).onHand !== before.onHand) throw new Error("conflict");
      await tx.write({ onHand: before.onHand - 1 });
      await tx.commit();
      return "sold";
    };
    await checkConcurrency(store(START), { operations: { conflict }, accepts: ({ kind, state }) => { asked++; expect([kind, state.onHand]).toStrictEqual(["answer", 4]); return true; } });
    expect(asked).toBeGreaterThan(0);
  });

  it("reports two operations that wait for each other for ever", async () => {
    const both = (one: string, two: string): Operation => async tx => { await tx.lock(one); await tx.lock(two); await tx.commit(); };
    const report = await checkConcurrency(store(START), { operations: { ab: both("a", "b"), ba: both("b", "a") }, pairs: [["ab", "ba"]], stepTimeout: 60 });

    expect(report).toMatchObject({ status: "failed", failures: [{ kind: "stuck", stopped: { side: "first", after: 1, before: "lock b" }, alike: 1 }] });
    expect(report.failure?.reason).toBe("With ba run while ab was held before its step 2 (lock b), each waits for the other and neither goes on");
  });

  it("counts an operation refused in both serial orders, since little of it was tried", async () => {
    const report = await checkConcurrency(store(START), { operations: { tooMany: sell(9, true), sellOne: sell(1, true) }, pairs: [["tooMany", "sellOne"]] });
    expect(report).toMatchObject({ status: "passed", pairs: [{ refused: ["tooMany"] }] });
  });

  it("does not call a check cut short by maxOrders passed", async () => {
    const report = await checkConcurrency(store(START), { operations: { sellOne: sell(1, true) }, maxOrders: 2 });
    expect(report).toMatchObject({ status: "undetermined", orders: 2, reason: "maxOrders (2) was reached with orders left to try" });
  });

  describe("with texts made anew by each run", () => {
    interface Row { id: string; parent?: string; name: string }
    let made = 0;
    const id = () => `id-${++made}`;
    const rows = (change: (all: Row[]) => void) => ({
      open: () => {
        const all: Row[] = [{ id: "id-0", name: "root" }];
        return {
          read: () => ({ rows: structuredClone(all) }),
          run: async (operation: (all: Row[], step: ConcurrencyStep) => Promise<unknown>, step: ConcurrencyStep) => {
            const answer = await operation(all, step);
            change(all);
            return answer;
          },
        };
      },
    });
    const add = (name: string) => async (all: Row[], step: ConcurrencyStep) => {
      const own = id();
      await step("insert parent", () => { all.push({ id: own, parent: "id-0", name }); });
      await step("insert child", () => { all.push({ id: id(), parent: own, name: "child" }); });
      return own;
    };

    it("compares what refers to what, whatever the texts and the order of the rows", async () => {
      expect(await checkConcurrency(rows(() => {}), { operations: { addX: add("x"), addY: add("y") }, generated: /id-\d+/ })).toMatchObject({ status: "passed", orders: 6 });
    });

    it("finds a row that refers to the wrong one", async () => {
      // The child is hung under the last parent added, which may be the other operation's.
      const hangs = (name: string) => async (all: Row[], step: ConcurrencyStep) => {
        await step("insert parent", () => { all.push({ id: id(), parent: "id-0", name }); });
        await step("insert child", () => { all.push({ id: id(), parent: all.findLast(row => row.parent === "id-0")!.id, name: "child" }); });
      };
      const report = await checkConcurrency(rows(() => {}), { operations: { addX: hangs("x"), addY: hangs("y") }, pairs: [["addX", "addY"]], generated: /id-\d+/ });
      expect(report).toMatchObject({ status: "failed", failure: { kind: "state" } });
    });

    it("says where two like runs end apart when they are not named", async () => {
      await expect(checkConcurrency(rows(() => {}), { operations: { addX: add("x") } })).rejects.toThrow(/addX and then addX, run twice, ended apart at \$\.rows\[1\]\.id, .*generated/);
    });
  });

  it("names no more places than can be read", async () => {
    const report = await checkConcurrency({
      open: () => {
        let taken = 0;
        const seen: Record<string, number> = {};
        return {
          read: () => seen,
          run: async (side: string, step: ConcurrencyStep) => {
            const before = await step("read", () => taken);
            await step("write", () => { taken = before + 1; for (let place = 0; place < 12; place++) seen[`${side}${place}`] = taken; });
          },
        };
      },
    }, { operations: { a: "a", b: "b" }, pairs: [["a", "b"]] });
    expect(report.failure?.reason).toMatch(/it differs at (\$\.\w+(, )?){8} and 4 more places$/);
  });

  it("refuses a subject that would hide what it is asked to find", async () => {
    const operations = { sellOne: sell(1, true) };
    await expect(checkConcurrency(store(START, false), { operations, stepTimeout: 50 })).rejects.toThrow("sellOne came to no further step in 50 ms after lock stock: where it waits for the other operation, waiting has to say so");
    await expect(checkConcurrency(store(START), { operations: { idle: async () => 1 } })).rejects.toThrow("idle ended without calling step");
    await expect(checkConcurrency(store(START), { operations: { hasty: async (tx: Tx) => { void tx.read().then(() => tx.commit()).catch(() => {}); await tx.read(); } } })).rejects.toThrow("commit was left when hasty ended: run must wait for its steps");
    await expect(checkConcurrency(store(START), { operations, pairs: [["sellOne", "sellSix"]] })).rejects.toThrow("pairs names \"sellSix\", which operations does not hold");
    await expect(checkConcurrency(store(START), { operations: {} })).rejects.toThrow("operations names no operation");
  });

  describe("on a subject written for one mistake", () => {
    interface Small { n: number; last?: string; rows: { id: string; name: string }[] }
    type Act = (all: Small, step: ConcurrencyStep, side: ConcurrencySide) => Promise<unknown>;
    const small = (start: () => Small = () => ({ n: 0, rows: [] }), world: (running: Promise<unknown>[]) => object = () => ({})) => ({
      open: () => {
        const all = start();
        const running: Promise<unknown>[] = [];
        return {
          read: () => structuredClone(all),
          run: (operation: Act, step: ConcurrencyStep, side: ConcurrencySide) => {
            const run = operation(all, step, side);
            running.push(run.catch(() => {}));
            return run;
          },
          ...world(running),
        };
      },
    });
    const spin = new WeakMap<Small, string>();
    // Takes a lock by asking again and again, as with `nowait`, so that nothing waits in the database.
    const trying: Act = async (all, step, side) => {
      while (!await step("try lock", () => { if (spin.has(all)) return false; spin.set(all, side); return true; })) { /* again */ }
      const n = await step("read", () => all.n);
      await step("write", () => { all.n = n + 1; });
      await step("unlock", () => { spin.delete(all); });
    };

    it("lets an operation that tries again and again give way to the one that holds the lock", async () => {
      expect(await checkConcurrency(small(), { operations: { add: trying } })).toMatchObject({ status: "passed", orders: 6 });
    });

    it("ends what it gives up, so that a close waiting for the operations does not hide why", async () => {
      let waiters: (() => void)[] = [];
      let locked = false;
      const lock: Act = async (_, step) => {
        try {
          await step("lock", async () => { while (locked) await new Promise<void>(resolve => { waiters.push(resolve); }); locked = true; });
          await step("write", () => {});
        } finally { locked = false; waiters.forEach(wake => wake()); waiters = []; }
      };
      const closes = (running: Promise<unknown>[]) => ({ close: async () => { await Promise.all(running); } });
      await expect(checkConcurrency(small(undefined, closes), { operations: { lock }, stepTimeout: 50 })).rejects.toThrow("waiting has to say so");
    });

    it("tells why a run failed rather than that its world could not be closed", async () => {
      const broken = () => ({ close: () => { throw new Error("still in use"); } });
      await expect(checkConcurrency(small(undefined, broken), { operations: { idle: async () => 1 } })).rejects.toThrow("idle ended without calling step");
      const add: Act = (all, step) => step("write", () => { all.n++; });
      await expect(checkConcurrency(small(undefined, broken), { operations: { add } })).rejects.toThrow("still in use");
    });

    it("tells two rows alike but for their id by the answer that names them", async () => {
      let made = 0;
      const insert: Act = async (all, step) => {
        await step("insert", () => { all.rows.push({ id: `id-${++made}`, name: "row" }); });
        return step("last", () => all.rows.at(-1)!.id);
      };
      expect(await checkConcurrency(small(), { operations: { insert }, generated: /id-\d+/ })).toMatchObject({ status: "failed", failure: { kind: "answer" } });
    });

    it("keeps which operation gave which answer under generated", async () => {
      const ticket = (name: string): Act => async (all, step) => {
        const own = await step("take", () => ++all.n);
        await step("write", () => { all.last = name; });
        return own;
      };
      const operations = { a: ticket("a"), b: ticket("b") };
      const report = await checkConcurrency(small(), { operations, pairs: [["a", "b"]] });
      expect(report.status).toBe("failed");
      expect(await checkConcurrency(small(), { operations, pairs: [["a", "b"]], generated: /id-\d+/ })).toStrictEqual(report);
    });

    // Rows alike but for what refers to what: one ring, or as many rings as the sizes say.
    const rings = (made: () => number, sizes: readonly number[]) => sizes.flatMap(size => {
      const ids = Array.from({ length: size }, () => `id-${made()}`);
      return ids.map((id, index) => ({ id, name: ids[(index + 1) % size]! }));
    });

    it("tells one ring of references from two, and one from itself", async () => {
      let count = 0;
      const made = () => ++count;
      const links = (sizes: (before: number, after: number) => readonly number[]): Act => async (all, step) => {
        const before = await step("read", () => all.n);
        await step("write", () => { all.rows = rings(made, sizes(before, all.n)).reverse(); all.n++; });
      };
      const generated = /id-\d+/;
      expect(await checkConcurrency(small(), { operations: { links: links(() => [4, 4]) }, generated })).toMatchObject({ status: "passed", orders: 2 });
      const report = await checkConcurrency(small(), { operations: { links: links((before, after) => before === after ? [4] : [2, 2]) }, generated });
      expect(report).toMatchObject({ status: "failed", failure: { kind: "state" } });
      expect(report.failure?.reason).toMatch(/it differs at \$, in which of the texts made anew refers to which$/);
    });

    it("takes a text made anew as a key as it takes one elsewhere", async () => {
      let count = 0;
      const subject = {
        open: () => {
          const groups: Record<string, { id: string; parent: string }[]> = {};
          return {
            read: () => structuredClone(groups),
            run: async (_: string, step: ConcurrencyStep) => {
              const own = `id-${++count}`;
              await step("group", () => { groups[own] = []; });
              await step("child", () => { groups[own]!.push({ id: `id-${++count}`, parent: own }); });
            },
          };
        },
      };
      expect(await checkConcurrency(subject, { operations: { add: "add" }, generated: /id-\d+/ })).toMatchObject({ status: "passed", orders: 2 });
    });

    it("reports what was answered, whatever closing the world does to it", async () => {
      const answers: { n: number }[] = [];
      const add: Act = async (all, step) => {
        const before = await step("read", () => all.n);
        await step("write", () => { all.n = before + 1; });
        const answer = { n: before };
        answers.push(answer);
        return answer;
      };
      const report = await checkConcurrency(small(undefined, () => ({ close: () => { for (const answer of answers) answer.n = 99; } })), { operations: { add } });
      expect(report.failure?.answers).toStrictEqual([{ value: { n: 0 } }, { value: { n: 0 } }]);
    });

    it("says that one tries for ever for what the other kept", async () => {
      const held = new WeakSet<Small>();
      const keeps: Act = async (all, step) => {
        const before = await step("read", () => all.n);
        await step("lock", () => { held.add(all); });
        if (await step("read again", () => all.n) !== before) throw new Error("conflict");
        await step("unlock", () => { held.delete(all); });
      };
      const late: Act = async (all, step) => {
        await step("write", () => { all.n++; });
        while (await step("try lock", () => held.has(all))) { /* again */ }
      };
      const report = await checkConcurrency(small(), { operations: { keeps, late }, pairs: [["keeps", "late"]] });
      expect(report.failures?.find(({ kind }) => kind === "stuck")?.reason).toMatch(/late never ends, though keeps has$/);
    });

    it("knows the texts of the start under an anchored pattern too", async () => {
      const start = (): Small => ({ n: 0, rows: [{ id: "id-1", name: "open" }, { id: "id-2", name: "open" }] });
      // Takes the first open row, and where it was taken meanwhile writes the next one without looking.
      const take = (name: string): Act => async (all, step) => {
        const at = await step("read", () => all.n);
        await step("write", () => { all.rows[all.n === at ? at : 1 - at]!.name = name; all.n = at + 1; });
      };
      const operations = { a: take("a"), b: take("b") };
      const broken = await checkConcurrency(small(start), { operations, pairs: [["a", "b"]], generated: /id-\d+/ });
      expect(broken.status).toBe("failed");
      expect(await checkConcurrency(small(start), { operations, pairs: [["a", "b"]], generated: /^id-\d+$/ })).toStrictEqual(broken);
    });

    it("says which order the state is of and which the answers are of", async () => {
      const ticket = (name: string): Act => async (all, step) => {
        const own = await step("take", () => ++all.n);
        await step("write", () => { all.last = name; });
        return own;
      };
      const report = await checkConcurrency(small(), { operations: { a: ticket("a"), b: ticket("b") }, pairs: [["a", "b"]] });
      expect(report.failure?.reason).toBe("With b run while a was held before its step 2 (write), the state is that of b and then a, but the answers are those of a and then b");
    });

    it("names the answer that differs, and not a throw every order has", async () => {
      const refuses: Act = async (_, step) => { await step("check", () => {}); await step("refuse", () => { throw new Error("always"); }); };
      const looks: Act = async (all, step) => { await step("begin", () => {}); return step("read", () => all.n); };
      const stirs: Act = async (all, step) => { await step("stir", () => { all.n += 5; }); await step("refuse", () => { all.n -= 5; throw new Error("always"); }); };
      expect(await checkConcurrency(small(), { operations: { refuses, looks }, pairs: [["refuses", "looks"]] })).toMatchObject({ status: "passed", pairs: [{ refused: ["refuses"] }] });
      const report = await checkConcurrency(small(), { operations: { stirs, looks }, pairs: [["stirs", "looks"]] });
      expect(report.failures?.find(({ kind }) => kind === "answer")?.reason).toMatch(/they differ at answers\[1\]\.value$/);
    });

    it("does not take the writes of an operation that threw for an answer", async () => {
      const sell: Act = async (all, step) => {
        const before = await step("read", () => all.n);
        await step("write", () => { all.n--; });
        await step("check", () => { if (all.n !== before - 1) throw new Error("conflict"); });
      };
      const asked: string[] = [];
      const report = await checkConcurrency(small(() => ({ n: 5, rows: [] })), { operations: { sell }, accepts: ({ kind, state }) => { asked.push(kind); state.n = 99; return kind === "answer"; } });
      expect(new Set(asked)).toStrictEqual(new Set(["state"]));
      expect(report).toMatchObject({ status: "failed", failure: { kind: "state", state: { n: 3 } } });
      expect(report.failure?.reason).toMatch(/the state is not what is left without the \w+ sell.*, which threw$/);
    });

    it("does not call a check that held nothing passed", async () => {
      const add: Act = (all, step) => step("write", () => { all.n++; });
      expect(await checkConcurrency(small(), { operations: { add } })).toStrictEqual({
        status: "undetermined", orders: 0, reason: "No operation has two steps, so none was held while another ran",
        pairs: [{ operations: ["add", "add"], orders: 0, failed: 0, accepted: 0 }],
      });
      await expect(checkConcurrency(small(), { operations: { add }, pairs: [] })).rejects.toThrow("pairs names no pair");
    });

    it("holds an operation where it says, though a step before it waited for a moment", async () => {
      let waits = false;
      const add = (slow: boolean): Act => async (all, step) => {
        const before = await step("read", async () => { if (slow) { waits = true; await new Promise(resolve => setTimeout(resolve, 10)); waits = false; } return all.n; });
        await step("write", () => { all.n = before + 1; });
      };
      const report = await checkConcurrency(small(undefined, () => ({ waiting: () => waits })), { operations: { slow: add(true), add: add(false) }, pairs: [["slow", "add"]] });
      expect(report).toMatchObject({ status: "failed", failure: { stopped: { side: "first", after: 1 }, state: { n: 1 } } });
    });

    it("says that one never ends where the other has ended and kept its lock", async () => {
      // Where the other came between, it throws and leaves the lock.
      const held = new WeakSet<Small>();
      const keeps: Act = async (all, step) => {
        const before = await step("read", () => all.n);
        await step("lock", () => { held.add(all); });
        if (await step("read again", () => all.n) !== before) throw new Error("conflict");
        await step("unlock", () => { held.delete(all); });
      };
      let waits = false;
      const late: Act = async (all, step) => {
        await step("write", () => { all.n++; });
        await step("lock", async () => { while (held.has(all)) { waits = true; await new Promise(resolve => setTimeout(resolve, 1)); } waits = false; });
      };
      const report = await checkConcurrency(small(undefined, () => ({ waiting: () => waits })), { operations: { keeps, late }, pairs: [["keeps", "late"]], stepTimeout: 50 });
      expect(report.failures?.find(({ kind }) => kind === "stuck")?.reason).toMatch(/late never ends, though keeps has$/);
    });

    it("refuses a step left running when its operation ended, and an answer that is no plain data", async () => {
      const hasty: Act = (_, step) => new Promise<void>(end => { void step("write", async () => { end(); await new Promise(resolve => setTimeout(resolve, 5)); }); });
      await expect(checkConcurrency(small(), { operations: { hasty } })).rejects.toThrow("write was left when hasty ended: run must wait for its steps");
      const map: Act = async (_, step) => { await step("read", () => {}); return new Map(); };
      await expect(checkConcurrency(small(), { operations: { map } })).rejects.toThrow("$ of the answer is a Map, which is not copied: run answers plain data");
    });
  });
});
