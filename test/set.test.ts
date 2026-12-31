import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { checkMachine, specifyMachine, invariant } from "../src/verification.js";
import { holds, rootTerm } from "../src/rule.js";

const Roles = c.set(["read", "write", "admin"]);
type Roles = c.Infer<typeof Roles>;
const NAMES = ["read", "write", "admin"] as const;
const every = [0, 1, 2, 3, 4, 5, 6, 7].map(bits => NAMES.filter((_, i) => bits & 1 << i));
const place = (name: string) => rootTerm(name) as unknown as c.TermOf<Roles>;
const [a, b] = [place("a"), place("b")];
const truthIn = (value: boolean | c.Rule, scope: unknown) => typeof value === "boolean" ? value : holds(value, scope);
const membersIn = (set: { readonly [Key in keyof Roles]: boolean | c.Rule }, scope: unknown) => NAMES.filter(name => truthIn(set[name], scope));

describe("c.set", () => {
  it("answers what a JS set of the names answers, on every pair of sets, read from places or written", () => {
    for (const left of every) for (const right of every) {
      const scope = { a: Roles.of(...left), b: Roles.of(...right) };
      const [x, y] = [new Set<string>(left), new Set<string>(right)];
      for (const [l, r] of [[a, b], [scope.a, b], [a, scope.b], [scope.a, scope.b]] as const) {
        expect(membersIn(Roles.union(l, r), scope)).toStrictEqual(NAMES.filter(name => x.has(name) || y.has(name)));
        expect(membersIn(Roles.intersection(l, r), scope)).toStrictEqual(NAMES.filter(name => x.has(name) && y.has(name)));
        expect(membersIn(Roles.difference(l, r), scope)).toStrictEqual(NAMES.filter(name => x.has(name) && !y.has(name)));
        expect(holds(Roles.isSubset(l, r), scope)).toBe(left.every(name => y.has(name)));
        expect(holds(Roles.isSame(l, r), scope)).toBe(left.join() === right.join());
        expect(holds(Roles.every(l, name => name === "read"), scope)).toBe(left.every(name => name === "read"));
        expect(holds(Roles.some(l, name => Roles.has(r, name)), scope)).toBe(left.some(name => y.has(name)));
        expect(holds(Roles.isEmpty(l), scope)).toBe(left.length === 0);
        expect(holds(Roles.has(l, "write"), scope)).toBe(x.has("write"));
      }
    }
  });

  it("is an object of booleans to what reads a schema", () => {
    expect(Roles.parse({ read: true, write: false, admin: false }).success).toBe(true);
    expect(Roles.parse({ read: true }).success).toBe(false);
    expect(c.valuesOf(Roles)).toHaveLength(8);
    expect(c.decode(Roles, c.encode(Roles, Roles.of("read")).success ? { read: true, write: false, admin: false } : {}).success).toBe(true);
  });

  it("keeps its operations through refine and describe", () => {
    const Some = Roles.refine(set => c.not(Roles.isEmpty(set))).describe("at least one role");
    expect(c.valuesOf(Some)).toHaveLength(7);
    expect(Some.of("admin")).toStrictEqual({ read: false, write: false, admin: true });
    expect(Some.description).toBe("at least one role");
  });

  it("stands in a machine's update and in its invariants", () => {
    const Command = c.variants("type", { ask: c.object({ role: c.enum(NAMES) }), grant: c.object({}), revoke: c.object({}) });
    const State = c.object({ held: Roles, asked: Roles });
    const report = checkMachine(specifyMachine(c.machine("grant", {
      state: State,
      command: Command,
      initial: [{ held: Roles.of(), asked: Roles.of() }],
      update: (state, command) => c.matchValue(Command, command, {
        ask: ({ role }) => ({ state: { ...state, asked: Roles.union(state.asked, Roles.where(name => role.$eq(name))) } }),
        grant: () => ({ state: { held: Roles.union(state.held, Roles.difference(state.asked, Roles.of("admin"))), asked: Roles.of() } }),
        revoke: () => ({ state: { ...state, held: Roles.of() } }),
      }),
    }), { invariants: [
      invariant<c.Infer<typeof State>>("admin is never granted", state => c.not(Roles.has(state.held, "admin"))),
      invariant<c.Infer<typeof State>>("only the known roles are held", state => Roles.isSubset(state.held, Roles.of("read", "write"))),
    ] }));
    expect(report.status).toBe("held");
    expect(report.states).toBe(32);
  });

  it("refuses a name it does not have, a value that is no set of it, and names that make none", () => {
    // @ts-expect-error a name the set does not have
    expect(() => Roles.of("owner")).toThrow("of: owner is no name of the set, which holds read, write, admin");
    // @ts-expect-error a name the set does not have
    expect(() => Roles.has(a, "owner")).toThrow("has: owner is no name of the set");
    // @ts-expect-error a list is no set
    expect(() => Roles.isEmpty(["read"])).toThrow("isEmpty takes a set of read, write, admin");
    // @ts-expect-error a set of other names
    expect(() => Roles.isSubset(a, c.set(["read", "write"]).of("read"))).toThrow("isSubset takes a set of");
    expect(() => Roles.union(a, c.choose(a.read, a, b) as never)).toThrow("bind it with c.bind");
    expect(() => c.set(["a", "a"])).toThrow("set: a is named twice");
    // @ts-expect-error no name
    expect(() => c.set([])).toThrow("set takes the names");
  });
});
