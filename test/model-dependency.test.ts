import { expect, it } from "vitest";
import * as c from "../src/index.js";

it("rejects inherited value dependencies in conditions", () => {
  const declarations = { enabled: c.dependency(c.boolean()) };
  const dependencies: typeof declarations = Object.create(declarations);
  const definition = c.behavior("inherited value", {
    input: c.variants("kind", { request: c.object({}) }),
    result: c.int().min(1).max(1), effects: c.variants("kind", {}), dependencies,
  });
  expect(() => c.implement(definition, { cases: { request: c.model("choose", (_, deps) => ({
    result: c.choose(deps.enabled.$eq(true), 1, 0), effects: [],
  })) } })).toThrow("Model requires a declared value dependency enabled");
});

it.each(["direct", "linear", "quantified"] as const)("rejects inherited value dependencies in %s expressions", mode => {
  const declarations = { minimum: c.dependency(c.int()) };
  const dependencies: typeof declarations = Object.create(declarations);
  const definition = c.behavior("inherited expression value", {
    input: c.variants("kind", { request: c.object({ values: c.array(c.int()) }) }),
    result: c.int(), effects: c.variants("kind", {}), dependencies,
  });
  expect(() => c.implement(definition, { cases: { request: c.model("read", (input, deps) => ({
    result: mode === "direct" ? deps.minimum : mode === "linear" ? deps.minimum.$plus(1) : c.choose(input.values.$all(value => value.$gte(deps.minimum)), 1, 0),
    effects: [],
  })) } })).toThrow("Model requires a declared value dependency minimum");
});

it("does not prove or execute conditions whose value declaration became inherited", async () => {
  const dependencies = { enabled: c.dependency(c.boolean()) };
  const definition = c.behavior("changed value declaration", {
    input: c.variants("kind", { request: c.object({}) }),
    result: c.int().min(0).max(1), effects: c.variants("kind", {}), dependencies,
  });
  const impl = c.implement(definition, { cases: { request: c.model("choose", (_, deps) => ({
    result: c.choose(deps.enabled.$eq(true), 1, 0), effects: [],
  })) } });
  Object.setPrototypeOf(dependencies, { enabled: dependencies.enabled });
  Reflect.deleteProperty(dependencies, "enabled");
  expect(c.verify(impl).status).toBe("undetermined");
  await expect(c.perform(impl, { kind: "request" }, { enabled: false })).rejects.toThrow("Model requires a declared value dependency enabled");
});

it("rejects function dependencies inherited from the declaration map prototype", () => {
  const declarations = { lookup: c.dependency(c.boolean(), c.boolean()) };
  const dependencies: typeof declarations = Object.create(declarations);
  const definition = c.behavior("inherited declaration", {
    input: c.variants("kind", { request: c.object({}) }),
    result: c.boolean(), effects: c.variants("kind", {}), dependencies,
  });
  expect(() => c.implement(definition, { cases: { request: c.model("lookup", (_, deps) => ({
    result: c.call(deps.lookup, true), effects: [],
  })) } })).toThrow("call requires a declared function dependency");
});

it("does not prove or execute calls whose declaration was moved to a prototype", async () => {
  const dependencies = { lookup: c.dependency(c.boolean(), c.boolean()) };
  const definition = c.behavior("changed declaration", {
    input: c.variants("kind", { request: c.object({}) }),
    result: c.boolean(), effects: c.variants("kind", {}), dependencies,
  });
  const impl = c.implement(definition, { cases: { request: c.model("lookup", (_, deps) => ({
    result: c.call(deps.lookup, true), effects: [],
  })) } });
  Object.setPrototypeOf(dependencies, { lookup: dependencies.lookup });
  Reflect.deleteProperty(dependencies, "lookup");
  expect(c.verify(impl).status).toBe("undetermined");
  await expect(c.perform(impl, { kind: "request" }, { lookup: value => value })).rejects.toThrow("call requires a declared function dependency");
});

it("proves a function dependency call from its declared contract", async () => {
  const definition = c.behavior("pricing", {
    input: c.variants("kind", { request: c.object({ quantity: c.int().min(1).max(100) }) }),
    result: c.int().min(1).max(101), effects: c.variants("kind", {}),
    dependencies: { price: c.dependency(c.int().min(1).max(100), c.int().min(0).max(100)) },
  });
  const impl = c.implement(definition, { cases: { request: c.model("pricing", (input, deps) => ({
    result: c.arithmetic("add", c.call(deps.price, input.quantity), 1), effects: [],
  })) } });
  expect(c.verify(impl).status).toBe("verified");
  await expect(c.perform(impl, { kind: "request", quantity: 2 }, { price: n => n * 2 })).resolves.toStrictEqual({ result: 5, effects: [] });
  await expect(c.perform(impl, { kind: "request", quantity: 2 }, { price: () => -1 })).rejects.toThrow("Invalid dependency price result");
});

it("does not certify a dependency argument outside its input contract", async () => {
  const definition = c.behavior("invalid call", {
    input: c.variants("kind", { request: c.object({ quantity: c.int() }) }),
    result: c.int(), effects: c.variants("kind", {}),
    dependencies: { price: c.dependency(c.int().min(1), c.int()) },
  });
  const impl = c.implement(definition, { cases: { request: c.model("invalid call", (input, deps) => ({ result: c.call(deps.price, input.quantity), effects: [] })) } });
  expect(c.verify(impl).status).toBe("undetermined");
  let calls = 0;
  await expect(c.perform(impl, { kind: "request", quantity: 0 }, { price: () => { calls++; return 1; } })).rejects.toThrow("Invalid dependency price input");
  expect(calls).toBe(0);
});

it("checks and uses a dependency's postcondition", async () => {
  const bounded = c.behavior("bounded", {
    input: c.variants("kind", { request: c.object({ minimum: c.int().min(1) }) }),
    result: c.int(), effects: c.variants("kind", {}),
    ensures: ensure => [ensure.always("positive", (input, value) => value.$gte(input.minimum))],
  });
  const definition = c.behavior("uses bounded", {
    input: c.variants("kind", { request: c.object({}) }),
    result: c.int().min(1), effects: c.variants("kind", {}),
    dependencies: { bounded: c.dependency(bounded) },
  });
  const impl = c.implement(definition, { cases: { request: c.model("call", (input, deps) => ({ result: c.call(deps.bounded, { kind: "request", minimum: 1 }), effects: [] })) } });
  expect(c.verify(impl).status).toBe("verified");
  await expect(c.perform(impl, { kind: "request" }, { bounded: () => 0 })).rejects.toThrow("breaks ensures positive");
});

it("does not require an unused function dependency to be invoked for a proof", () => {
  const definition = c.behavior("unused", {
    input: c.variants("kind", { request: c.object({}) }),
    result: c.int(), effects: c.variants("kind", {}),
    dependencies: { lookup: c.dependency(c.string(), c.int()) },
  });
  const impl = c.implement(definition, { cases: { request: c.model("constant", () => ({ result: 1, effects: [] })) } });
  expect(c.verify(impl).status).toBe("verified");
});
it("isolates values returned by a dependency from later calls", async () => {
  const { Decimal } = await import("decimal.js");
  const definition = c.behavior("stable dependency values", {
    input: c.variants("kind", { request: c.object({}) }),
    result: c.decimal(0).min(new Decimal(2)).max(new Decimal(2)), effects: c.variants("kind", {}),
    dependencies: { amount: c.dependency(c.boolean(), c.decimal(0).min(new Decimal(1)).max(new Decimal(1))) },
  });
  const impl = c.implement(definition, { cases: { request: c.model("sum", (_, deps) => ({
    result: c.arithmetic("add", c.call(deps.amount, false), c.call(deps.amount, true)), effects: [],
  })) } });
  expect(c.verify(impl).status).toBe("verified");
  const shared = new Decimal(1);
  const actual = await c.perform(impl, { kind: "request" }, { amount: second => {
    if (!second) return shared;
    shared.d[0] = 9;
    return new Decimal(1);
  } });
  expect(String(actual.result)).toBe("2");
});
it("does not assume two dependency calls return the same value", () => {
  const definition = c.behavior("independent calls", {
    input: c.variants("kind", { request: c.object({}) }),
    result: c.object({ first: c.boolean(), second: c.boolean() }).refine(value => value.first.$eq(value.second)),
    effects: c.variants("kind", {}), dependencies: { flag: c.dependency(c.boolean(), c.boolean()) },
  });
  const impl = c.implement(definition, { cases: { request: c.model("twice", (_, deps) => ({
    result: { first: c.call(deps.flag, true), second: c.call(deps.flag, true) }, effects: [],
  })) } });
  expect(c.verify(impl).status).toBe("undetermined");
});

it("uses a path condition to establish a dependency's input contract", () => {
  const definition = c.behavior("guarded dependency", {
    input: c.variants("kind", { request: c.object({ n: c.int() }) }),
    result: c.int().min(0), effects: c.variants("kind", {}),
    dependencies: { price: c.dependency(c.int().min(1), c.int().min(0)) },
  });
  const impl = c.implement(definition, { cases: { request: c.model("guarded call", (input, deps) => ({
    result: c.choose(input.n.$gte(1), c.call(deps.price, input.n), 0), effects: [],
  })) } });
  expect(c.verify(impl).status).toBe("verified");
});

it("strictly checks a function dependency model using its fake table", async () => {
  const definition = c.behavior("toggle", {
    input: c.variants("kind", { request: c.object({ enabled: c.boolean() }) }),
    result: c.boolean(), effects: c.variants("kind", {}),
    dependencies: { toggle: c.dependency(c.boolean(), c.boolean()) },
  });
  const impl = c.implement(definition, { cases: { request: c.model("toggle", (input, deps) => ({ result: c.call(deps.toggle, input.enabled), effects: [] })) } });
  const specification = c.spec("toggle", {
    implementation: impl,
    examples: c.examples(definition, {
      on: { given: { kind: "request", enabled: false }, expect: { result: true, effects: [] } },
      off: { given: { kind: "request", enabled: true }, expect: { result: false, effects: [] } },
    }),
    fakes: [c.fake(definition, "toggle", [[true, false], [false, true]])],
  });
  expect((await c.check(specification)).verdict).toBe("satisfied");
});
it("passes the input value without internal dependency bindings", async () => {
  const shape = c.variants("kind", { request: c.object({ n: c.int().min(1) }) });
  const definition = c.behavior("whole input", {
    input: shape, result: c.int().min(1), effects: c.variants("kind", {}),
    dependencies: { lookup: c.dependency(shape, c.int().min(1)) },
  });
  const impl = c.implement(definition, { cases: { request: c.model("whole", (input, deps) => ({ result: c.call(deps.lookup, input), effects: [] })) } });
  await expect(c.perform(impl, { kind: "request", n: 1 }, { lookup: input => input.n })).resolves.toStrictEqual({ result: 1, effects: [] });
  expect(c.verify(impl).status).toBe("verified");
});

it("rejects a dependency namespace that collides with an input field", () => {
  expect(() => c.behavior("collision", {
    input: c.variants("kind", { request: c.object({ "#deps": c.boolean() }) }),
    result: c.boolean(), effects: c.variants("kind", {}),
    dependencies: { flag: c.dependency(c.boolean()) },
  })).toThrow("#deps is reserved");
});

it("keeps input and value dependencies stable when a callback mutates retained values", async () => {
  const { Decimal } = await import("decimal.js");
  const one = c.decimal(0).min(new Decimal(1)).max(new Decimal(1));
  const definition = c.behavior("stable model scope", {
    input: c.variants("kind", { request: c.object({ amount: one }) }),
    result: c.decimal(0).min(new Decimal(3)).max(new Decimal(3)), effects: c.variants("kind", {}),
    dependencies: { amount: c.dependency(one), mutate: c.dependency(c.boolean(), one) },
  });
  const impl = c.implement(definition, { cases: { request: c.model("sum", (input, deps) => ({
    result: c.arithmetic("add", c.call(deps.mutate, true), c.arithmetic("add", input.amount, deps.amount)), effects: [],
  })) } });
  expect(c.verify(impl).status).toBe("verified");
  const inputAmount = new Decimal(1);
  const dependencyAmount = new Decimal(1);
  const actual = await c.perform(impl, { kind: "request", amount: inputAmount }, {
    amount: dependencyAmount,
    mutate: () => {
      inputAmount.d[0] = 9;
      dependencyAmount.d[0] = 9;
      return new Decimal(1);
    },
  });
  expect(String(actual.result)).toBe("3");
});

it("rejects mutable host objects instead of sharing them across dependency boundaries", async () => {
  const hostMap = {
    ...c.object({}), kind: "host-map",
    parse(value: unknown): c.ValidationResult<Map<string, string>> {
      return value instanceof Map ? { success: true, value } : { success: false, issues: [{ path: "$", message: "Expected Map" }] };
    },
    placeholder: () => new Map(),
  } as unknown as c.Schema<unknown>;
  const definition = c.behavior("host object", {
    input: c.variants("kind", { request: c.object({}) }),
    result: hostMap, effects: c.variants("kind", {}),
    dependencies: { lookup: c.dependency(c.boolean(), hostMap) },
  });
  const impl = c.implement(definition, { cases: { request: c.model("lookup", (_, deps) => ({ result: c.call(deps.lookup, true), effects: [] })) } });
  await expect(c.perform(impl, { kind: "request" }, { lookup: () => new Map() })).rejects.toThrow("Cannot snapshot an unsupported host object");
});

it("rejects a dependency namespace collision with the input discriminant", () => {
  expect(() => c.behavior("reserved discriminant", {
    input: c.variants("#deps", { request: c.object({}) }),
    result: c.boolean(), effects: c.variants("kind", {}),
    dependencies: { enabled: c.dependency(c.boolean()) },
  })).toThrow("#deps is reserved");
});

it("does not resolve a missing function dependency from Object.prototype", async () => {
  const definition = c.behavior("own dependency", {
    input: c.variants("kind", { request: c.object({}) }),
    result: c.string(), effects: c.variants("kind", {}),
    dependencies: { toString: c.dependency(c.boolean(), c.string()) },
  });
  const implementation = c.implement(definition, { cases: { request: c.model("lookup", (_, deps) => ({ result: c.call(deps.toString, true), effects: [] })) } });
  await expect(c.perform(implementation, { kind: "request" }, {})).rejects.toThrow("Missing function dependency toString");
  await expect(c.perform(implementation, { kind: "request" }, { toString: () => "declared" })).resolves.toStrictEqual({ result: "declared", effects: [] });
});

it("distinguishes dependency contract failures from callback exceptions", async () => {
  const definition = c.behavior("dependency errors", {
    input: c.variants("kind", { request: c.object({}) }), result: c.int(), effects: c.variants("kind", {}),
    dependencies: { lookup: c.dependency(c.boolean(), c.int().min(1)) },
  });
  const impl = c.implement(definition, { cases: { request: c.model("lookup", (_, deps) => ({ result: c.call(deps.lookup, true), effects: [] })) } });
  await expect(c.perform(impl, { kind: "request" }, { lookup: () => 0 })).rejects.toBeInstanceOf(c.SpecificationError);
  const failure = new Error("callback failed");
  await expect(c.perform(impl, { kind: "request" }, { lookup: () => { throw failure; } })).rejects.toBe(failure);
});

it("uses specification errors for missing functions, arguments, and postconditions", async () => {
  const lookup = c.behavior("checked lookup", {
    input: c.variants("kind", { request: c.object({ minimum: c.int().min(1) }) }), result: c.int(), effects: c.variants("kind", {}),
    ensures: ensure => [ensure.always("minimum", (input, value) => value.$gte(input.minimum))],
  });
  const definition = c.behavior("checked boundary", {
    input: c.variants("kind", { request: c.object({ minimum: c.int() }) }), result: c.int(), effects: c.variants("kind", {}),
    dependencies: { lookup: c.dependency(lookup) },
  });
  const impl = c.implement(definition, { cases: { request: c.model("call", (input, deps) => ({ result: c.call(deps.lookup, input), effects: [] })) } });
  await expect(c.perform(impl, { kind: "request", minimum: 1 })).rejects.toBeInstanceOf(c.SpecificationError);
  await expect(c.perform(impl, { kind: "request", minimum: 0 }, { lookup: () => 1 })).rejects.toBeInstanceOf(c.SpecificationError);
  await expect(c.perform(impl, { kind: "request", minimum: 1 }, { lookup: () => 0 })).rejects.toBeInstanceOf(c.SpecificationError);
});

it("does not verify an answer returned under a case whose own invariant the dependency does not promise", () => {
  const answered = c.variants("kind", { ok: c.object({ n: c.int() }) });
  const required = c.variants("kind", { ok: c.object({ n: c.int() }).refine(v => v.n.$gte(1)) });
  const definition = c.behavior("case invariant", {
    input: c.variants("kind", { go: c.object({ key: c.string() }) }), result: required, effects: c.variants("kind", {}),
    dependencies: { lookup: c.dependency(c.string(), answered) },
  });
  const impl = c.implement(definition, { cases: { go: c.model("go", (input, deps) => ({
    result: c.bind(answered, c.call(deps.lookup, input.key), answer => answer), effects: [],
  })) } });
  expect(c.verify(impl).status).toBe("undetermined");
});

it("tells a key holding a dot from the nested path it renders like when reusing an invariant of the dependency's answer", () => {
  const shape = { "a.b": c.int(), a: c.object({ b: c.int() }) };
  const promised = c.object(shape).refine(v => v["a.b"].$gte(0));
  const required = c.object(shape).refine(v => v.a.b.$gte(0));
  const definition = c.behavior("dotted key", {
    input: c.variants("kind", { go: c.object({ key: c.string() }) }), result: required, effects: c.variants("kind", {}),
    dependencies: { lookup: c.dependency(c.string(), promised) },
  });
  const impl = c.implement(definition, { cases: { go: c.model("go", (input, deps) => ({
    result: c.bind(promised, c.call(deps.lookup, input.key), answer => answer), effects: [],
  })) } });
  expect(c.verify(impl).status).toBe("undetermined");
});

it("refuses a binding of a dependency's answer under a sum that takes none of the cases the dependency declares", () => {
  const declared = c.variants("kind", { a: c.object({}) });
  const bound = c.variants("kind", { b: c.object({}) });
  const definition = c.behavior("no shared case", {
    input: c.variants("kind", { go: c.object({ key: c.string() }) }), result: c.int(), effects: c.variants("kind", {}),
    dependencies: { lookup: c.dependency(c.string(), declared) },
  });
  expect(() => c.implement(definition, { cases: { go: c.model("go", (input, deps) => ({
    result: c.bind(bound, c.call(deps.lookup, input.key) as never, () => 1), effects: [],
  })) } })).toThrow("Model binds the answer of lookup under a schema taking none of the cases it declares (a), so every run fails");
});

it("rechecks a bound sum when its variant tags are changed after a valid run", async () => {
  const declared = c.variants("kind", { a: c.object({}) });
  const bound = c.variants("kind", { a: c.object({}) });
  const definition = c.behavior("changed binding", {
    input: c.variants("kind", { go: c.object({ key: c.string() }) }), result: c.int(), effects: c.variants("kind", {}),
    dependencies: { lookup: c.dependency(c.string(), declared) },
  });
  const impl = c.implement(definition, { cases: { go: c.model("go", (input, deps) => ({
    result: c.bind(bound, c.call(deps.lookup, input.key), () => 1), effects: [],
  })) } });
  const deps = { lookup: () => ({ kind: "a" as const }) };
  expect((await c.perform(impl, { kind: "go", key: "a" }, deps)).result).toBe(1);
  Reflect.set(bound, "variantTags", ["b"]);
  await expect(c.perform(impl, { kind: "go", key: "a" }, deps)).rejects.toThrow("Model binds the answer of lookup under a schema taking none of the cases it declares");
});

it("still refuses a model whose declaration was moved after a run that passed", async () => {
  const dependencies = { enabled: c.dependency(c.boolean()) };
  const definition = c.behavior("declaration moved between runs", {
    input: c.variants("kind", { request: c.object({}) }),
    result: c.int().min(0).max(1), effects: c.variants("kind", {}), dependencies,
  });
  const impl = c.implement(definition, { cases: { request: c.model("choose", (_, deps) => ({
    result: c.choose(deps.enabled.$eq(true), 1, 0), effects: [],
  })) } });
  expect((await c.perform(impl, { kind: "request" }, { enabled: true })).result).toBe(1);
  expect((await c.perform(impl, { kind: "request" }, { enabled: false })).result).toBe(0);
  Object.setPrototypeOf(dependencies, { enabled: dependencies.enabled });
  Reflect.deleteProperty(dependencies, "enabled");
  await expect(c.perform(impl, { kind: "request" }, { enabled: false })).rejects.toThrow("Model requires a declared value dependency enabled");
});

it("refuses a decision run under a behavior that does not declare what it reads, after it ran under one that does", () => {
  const shape = { input: c.variants("kind", { request: c.object({}) }), result: c.int().min(0).max(1), effects: c.variants("kind", {}) };
  const declaring = c.behavior("declares enabled", { ...shape, dependencies: { enabled: c.dependency(c.boolean()) } });
  const impl = c.implement(declaring, { cases: { request: c.model("choose", (_, deps) => ({
    result: c.choose(deps.enabled.$eq(true), 1, 0), effects: [],
  })) } });
  expect(c.performSync(impl, { kind: "request" }, { enabled: true }).result).toBe(1);
  const other = c.behavior("declares another", { ...shape, dependencies: { disabled: c.dependency(c.boolean()) } });
  const moved = { ...impl, behavior: other } as unknown as typeof impl;
  expect(() => c.performSync(moved, { kind: "request" }, { enabled: true })).toThrow("Model requires a declared value dependency enabled");
});
