// Measures how fast `checkMachine` steps a deploy-style machine (two tables of boolean flags and two counters, about 1e5 states) and prints states per second.
// Run: npm run bench:machine   (node --cpu-prof --import tsx bench/model-check.ts for a profile)
// Not run by CI: wall-clock numbers belong to the machine they were taken on; compare two runs on one machine.
import { performance } from "node:perf_hooks";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const count = (name: string, fallback: number, least: number): number => {
  const value = Number(process.env[name] ?? fallback);
  if (!Number.isSafeInteger(value) || value < least) throw new Error(`${name} must be a whole number of at least ${least}`);
  return value;
};
const LIMIT = count("BENCH_COUNTER", 79, 1);
const table = c.object({ created: c.boolean(), migrated: c.boolean(), seeded: c.boolean() });
const State = c.object({ users: table, orders: table, jobs: c.int().min(0).max(LIMIT), retries: c.int().min(0).max(LIMIT) });
type State = c.Infer<typeof State>;
const Command = c.variants("type", Object.fromEntries(["createUsers", "migrateUsers", "seedUsers", "dropUsers", "createOrders", "migrateOrders", "seedOrders", "dropOrders", "enqueue", "finish", "retry", "giveUp"].map(tag => [tag, c.object({})])) as Record<"createUsers" | "migrateUsers" | "seedUsers" | "dropUsers" | "createOrders" | "migrateOrders" | "seedOrders" | "dropOrders" | "enqueue" | "finish" | "retry" | "giveUp", ReturnType<typeof c.object<{}>>>);

const flag = (state: any, name: "users" | "orders", command: any, make: string, migrate: string, seed: string, drop: string) => ({
  created: c.choose<boolean>(command.type.$eq(make), true, c.choose<boolean>(command.type.$eq(drop), false, state[name].created)),
  migrated: c.choose<boolean>(command.type.$eq(migrate).$and(state[name].created.$eq(true)), true, c.choose<boolean>(command.type.$eq(drop), false, state[name].migrated)),
  seeded: c.choose<boolean>(command.type.$eq(seed).$and(state[name].migrated.$eq(true)), true, c.choose<boolean>(command.type.$eq(drop), false, state[name].seeded)),
});

export const deploy = v.specifyMachine(c.machine("deploy", {
  state: State, command: Command,
  initial: [{ users: { created: false, migrated: false, seeded: false }, orders: { created: false, migrated: false, seeded: false }, jobs: 0, retries: 0 }],
  update: (state, command) => ({ state: {
    users: flag(state, "users", command, "createUsers", "migrateUsers", "seedUsers", "dropUsers"),
    orders: flag(state, "orders", command, "createOrders", "migrateOrders", "seedOrders", "dropOrders"),
    jobs: c.choose<number>(command.type.$eq("enqueue").$and(state.jobs.$lt(LIMIT)), state.jobs.$plus(1), c.choose<number>(command.type.$eq("finish").$and(state.jobs.$gt(0)), state.jobs.$minus(1), state.jobs)),
    retries: c.choose<number>(command.type.$eq("retry").$and(state.retries.$lt(LIMIT)), state.retries.$plus(1), c.choose<number>(command.type.$eq("giveUp").$and(state.retries.$gt(0)), state.retries.$minus(1), state.retries)),
  } as never }),
}), {
  invariants: [
    v.invariant("users order", (state: c.TermOf<State>) => state.users.seeded.$eq(false).$or(state.users.migrated.$eq(true))),
    v.invariant("orders order", (state: c.TermOf<State>) => state.orders.seeded.$eq(false).$or(state.orders.migrated.$eq(true))),
    v.invariant("counters in range", (state: c.TermOf<State>) => state.jobs.$lte(LIMIT).$and(state.retries.$lte(LIMIT))),
  ],
  requires: { enqueue: (state: any) => state.jobs.$lt(LIMIT), retry: (state: any) => state.retries.$lt(LIMIT) } as never,
});

if (process.argv[1]?.endsWith("model-check.ts")) {
  const repeats = count("BENCH_REPEATS", 3, 1);
  const rates: number[] = [];
  let last: unknown;
  for (let index = 0; index < repeats; index++) {
    const start = performance.now();
    const report = v.checkMachine(deploy, { maxStates: 10_000_000 });
    const seconds = (performance.now() - start) / 1000;
    last = { status: report.status, states: report.states, transitions: report.transitions };
    rates.push(report.states / seconds);
  }
  rates.sort((a, b) => a - b);
  // The best run, not the median: other work on the machine only ever slows a run down.
  console.log(JSON.stringify({ ...last as object, statesPerSecond: Math.round(rates[rates.length - 1]!) }));
}
