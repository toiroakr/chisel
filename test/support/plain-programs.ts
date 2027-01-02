// Updates and laws drawn at random as source text, over a state with every kind of field `terms` reads: what the text answers is what it must be read as.
export const PRELUDE = `
const LIMIT = 2, KEYS = ["x", "y"], TABLE = { x: { rank: 1, next: "y" }, y: { rank: 2, next: "x" } };
const clamp = (value, top = LIMIT) => value > top ? top : value < 0 ? 0 : value;
const ranked = key => TABLE[key].rank;
function held(state) { if (!state.t) return 0; const { m = 1 } = state.t; return m + ranked(state.t.k); }
const count = (state, wanted) => KEYS.filter(key => key !== "z").reduce((sum, key) => sum + (state.tags[key] === wanted ? 1 : 0), 0);
function first(state) { for (const key of KEYS) { if (state.tags[key]) return key; } return undefined; }
const busy = step => step.at === "busy" ? step : undefined;
const demand = value => { if (value === undefined) throw new Error("absent"); return value; };
`;
export interface Drawing { readonly pick: <T>(values: readonly T[]) => T; readonly chance: (p: number) => boolean }
export function program({ pick, chance }: Drawing): { readonly update: string; readonly law: string } {
  let locals = 0, inUpdate = true;
  type Kind = "num" | "bool" | "key" | "maybeKey" | "maybeNum" | "t" | "step" | "tags" | "log";
  const leaf: Record<Kind, readonly string[]> = {
    num: ["0", "1", "2", "3", "state.n", "state.n", "LIMIT", "held(state)", "count(state, true)", "state.log.length"],
    bool: ["true", "false", "state.on", "!!state.t", "Tags.isEmpty(state.tags)", "state.s === \"a\"", "!!busy(state.step)?.who", "(\"m\" in (state.t ?? {}))", "state.tags.x", "Object.hasOwn(state, \"t\")"],
    key: ["\"x\"", "\"y\"", "(state.t?.k ?? \"x\")", "(first(state) ?? \"y\")", "(command.type === \"put\" ? command.v : \"x\")", "demand(state.t?.k)"],
    maybeKey: ["undefined", "state.t?.k", "first(state)", "state.log[0]", "state.log[state.n]", "state.log.at(1)", "busy(state.step)?.who", "state.t.k", "KEYS[state.n]"],
    maybeNum: ["undefined", "state.t?.m", "(command.type === \"put\" ? command.q : undefined)", "busy(state.step)?.i", "state.t.m", "(({ m }) => m)(state.t)"],
    t: ["undefined", "state.t", "({ k: \"x\" })", "({ k: \"y\", m: 2 })"],
    step: ["state.step", "({ at: \"idle\" })", "({ at: \"busy\", i: 0 })"],
    tags: ["state.tags", "Tags.of()", "Tags.of(\"x\")", "Tags.of(\"x\", \"y\")"],
    log: ["state.log", "[]", "[\"y\"]", "(state.more?.l ?? [])", "(state.st?.at === \"busy\" ? state.st.q : [])", "(state.more ? state.more.l.filter(item => item === \"x\") : [])"],
  };
  // eslint-disable-next-line @typescript-eslint/no-use-before-define
  const both = (kind: Kind, depth: number): string => pick([
    () => `(${of("bool", depth)} ? ${of(kind, depth)} : ${of(kind, depth)})`,
    () => { const name = `it${++locals}`; return `(() => { if (${of("bool", depth)}) return ${of(kind, depth)}; const ${name} = ${of(kind, depth)}; return ${name}; })()`; },
    () => { const name = `go${++locals}`; return `(() => { if (${of("bool", depth)}) {} const kept${locals} = ${of(kind, depth)}; return ${name}(); function ${name}() { return ${of(kind, depth)}; } })()`; },
    () => { const name = `late${++locals}`; return `(() => { const make = () => { if (${of("bool", depth)}) {} const ${name} = ${of(kind, depth)}; return () => ${name}; }; return make()(); })()`; },
    () => `((v) => { switch (v) { case "x": return ${of(kind, depth)}; case "y": ${chance(0.5) ? `return ${of(kind, depth)};` : ""} default: return ${of(kind, depth)}; } })(${of("maybeKey", depth)})`,
  ])();
  // Statements that give a variable another value, or change in place a list or an object made there.
  const changing = (kind: Kind, depth: number): string | undefined => {
    const id = ++locals, n = (one: Kind) => of(one, depth), b = () => of("bool", depth), item = `e${id}`, at = `p${id}`;
    const about = () => pick([() => `${item} === ${n("maybeKey")}`, () => `${item} !== ${n("key")}`, () => b(), () => `${item} === "x" && ${b()}`])();
    const leave = (result: string) => pick([() => "", () => "", () => `if (${about()}) continue;`, () => `if (${about()}) break;`, () => `if (${about()}) return ${result};`])();
    const over = (body: string) => pick([() => `for (const ${item} of ${n("log")}) { ${body} }`, () => `for (const ${item} of KEYS) { ${body} }`, () => `for (const [${at}, ${item}] of ${n("log")}.entries()) { if (${at} > ${n("num")}) continue; ${body} }`,
      () => `const list${id} = ${n("log")}; for (let ${at} = 0; ${at} < list${id}.length; ${at}++) { const ${item} = list${id}[${at}]; ${body} }`])();
    const v = `v${id}`;
    switch (kind) {
      case "num": return pick([
        () => `(() => { let ${v} = ${n("num")}; ${over(`${leave(v)} ${pick([`${v} += ${n("num")};`, `${v}++;`, `${v} = clamp(${v} + 1, ${n("num")});`, `if (${about()}) ${v} -= 1; else ${v} = ${n("num")};`])} ${leave(v)}`)} return ${v}; })()`,
        () => `(() => { let ${v} = ${n("num")}, w${id} = 0; ${n("log")}.forEach((${item}, ${at}) => { if (${about()}) { w${id} = ${v}; ${v} = ${at}; } else ${v} += w${id}; }); return ${v} + w${id}; })()`,
        () => `(() => { let ${v}; if (${b()}) ${v} = ${n("num")}; else { ${v} = ${n("num")}; if (${b()}) ${v} *= 2; } return ${v}; })()`,
        () => `(() => { let ${v} = 0; for (let i${id} = 0; i${id} < 3; i${id}++) { if (i${id} === ${n("num")}) break; ${v} += i${id} + ${n("num")}; } return ${v}; })()`])();
      case "bool": return pick([() => `(() => { let ${v} = ${b()}; ${over(`if (${about()}) ${v} = !${v}; ${leave(v)}`)} return ${v}; })()`, () => `(() => { ${over(`if (${about()}) return ${b()};`)} return ${b()}; })()`, () => `(() => { let ${v} = false; ${v} ||= ${b()}; ${v} &&= ${b()}; return ${v}; })()`])();
      case "key": return `(() => { let ${v} = ${n("key")}; ${over(`${leave(v)} if (${about()}) ${v} = ${pick([item, `TABLE[${v}].next`, n("key")])};`)} return ${v}; })()`;
      case "maybeKey": return pick([() => `(() => { let ${v}; ${over(`if (${about()}) ${v} = ${item}; ${leave(v)}`)} return ${v}; })()`, () => `(() => { let ${v} = ${n("maybeKey")}; ${v} ??= ${n("maybeKey")}; return ${v}; })()`])();
      case "maybeNum": return `(() => { let ${v}; ${over(`if (${about()}) ${v} = (${v} ?? 0) + 1;`)} return ${v}; })()`;
      case "t": return pick([() => `(() => { const ${v} = { k: ${n("key")} }; if (${b()}) ${v}.m = ${n("num")}; if (${b()}) ${v}.k = ${n("key")}; return ${v}; })()`, () => `(() => { const ${v} = { k: ${n("key")}, m: 1 }; if (${b()}) delete ${v}.m; else ${v}.m += ${n("num")}; return ${v}; })()`,
        () => `(() => { const ${v} = { k: "x", m: 0 }; ${over(`${leave(v)} ${v}.m += 1; ${v}.k = ${item};`)} return ${v}; })()`])();
      case "tags": return pick([() => `(() => { const ${v} = { ...${n("tags")} }; for (const ${item} of KEYS) ${v}[${item}] = ${b()}; return ${v}; })()`, () => `(() => { const ${v} = { x: false, y: false }; ${over(`${leave(v)} ${v}[${item}] = !${v}[${item}] || ${b()};`)} return ${v}; })()`, () => `(() => { const ${v} = { ...${n("tags")} }; if (${b()}) ${v}[${n("key")}] = ${b()}; return ${v}; })()`])();
      case "log": return pick([
        () => `(() => { const ${v} = []; ${over(`${leave(v)} ${v}.${pick(["push", "push", "unshift"])}(${pick([item, n("key")])}); ${leave(v)}`)} return ${v}; })()`,
        () => `(() => { let ${v} = ${n("log")}; ${over(`if (${about()}) ${v} = [...${v}, ${item}]; else ${v} = ${v}.slice(${pick(["0, 1", "1", "-1"])});`)} return ${v}; })()`,
        () => `(() => { const ${v} = [...${n("log")}]; if (${b()}) ${v}.${pick(["sort()", "reverse()", "pop()", "shift()", `splice(${n("num")}, 1, ${n("key")})`])}; return ${v}; })()`,
        () => `(() => { const ${v} = new Set(); ${over(`${leave(`[...${v}]`)} if (${about()}) ${v}.add(${item}); else ${v}.delete(${n("key")});`)} return [...${v}]; })()`,
        () => `(() => { const ${v} = new Map(); ${over(`${v}.set(${pick([item, n("key")])}, (${v}.get(${item}) ?? 0) + 1);`)} return [...${v}].filter(([, times]) => times > ${n("num")}).map(([key]) => key); })()`,
        () => `(() => { const ${v} = [${n("key")}]; if (${b()}) ${v}.push(${n("key")}, ${n("key")}); return ${v}; })()`])();
      default: return undefined;
    }
  };
  const of = (kind: Kind, depth: number): string => {
    if (depth <= 0 || chance(0.15)) return pick(leaf[kind].filter(text => inUpdate || !text.includes("command")));
    const next = depth - 1, n = (one: Kind) => of(one, next);
    if (chance(0.25)) return both(kind, next);
    if (chance(0.2)) { const text = changing(kind, next); if (text !== undefined) return text; }
    switch (kind) {
      case "num": return pick([() => `(${n("num")} + ${n("num")})`, () => `(${n("num")} - ${n("num")})`, () => `(${n("maybeNum")} ?? ${n("num")})`, () => `ranked(${n("key")})`, () => `clamp(${n("num")})`, () => `Math.max(${n("num")}, ${n("num")})`, () => `(${n("maybeNum")} || ${n("num")})`, () => `(state.n * ${n("num")})`,
        () => `Math.abs(${n("num")})`, () => `Math.min(...${n("log")}.map((item, at) => at + ${n("num")}), ${n("num")})`, () => `(state.n % ${pick(["2", "3"])})`, () => `Math.floor(state.n / 2)`, () => `${n("log")}.lastIndexOf(${n("key")})`, () => `KEYS.indexOf(${n("maybeKey")})`, () => `new Set(${n("log")}).size`,
        () => `(${n("log")}.map((item, at) => [item, at + ${n("num")}]).find(([item]) => item === ${n("key")})?.[1] ?? 0)`, () => `(new Map(${n("log")}.map((item, at) => [item, at])).get(${n("key")}) ?? ${n("num")})`,
        () => `${n("log")}.length`, () => `${n("log")}.findIndex(item => item === ${n("maybeKey")})`, () => `${n("log")}.reduce((sum, item, at) => item === ${n("maybeKey")} ? sum + at : sum + 1, ${n("num")})`])();
      case "bool": return pick([
        () => `(${n("num")} ${pick(["<", "<=", ">", ">=", "===", "!=="])} ${n("num")})`, () => `(${n("bool")} && ${n("bool")})`, () => `(${n("bool")} || ${n("bool")})`, () => `!${n("bool")}`, () => `(${n("bool")} === ${n("bool")})`,
        () => `(${n("maybeKey")} ${pick(["===", "!=="])} ${n("maybeKey")})`, () => `(${n("maybeNum")} === ${n("maybeNum")})`, () => `(${n("maybeKey")} == null)`, () => `!!${n("maybeNum")}`, () => `!!${n("t")}`, () => `same(${n("t")}, ${n("t")})`, () => `same(${n("tags")}, ${n("tags")})`,
        () => `same(${n("step")}, state.step)`, () => `Tags.isSubset(${n("tags")}, ${n("tags")})`, () => `state.log.includes(${n("maybeKey")})`, () => `state.log.some(item => demand(${n("maybeKey")}) === item)`, () => `(state.log.at(${n("num")}) === ${n("maybeKey")})`, () => `(KEYS.map(key => ${n("bool")})[1])`, () => `state.log.every(item => item === ${n("key")})`, () => `state.log.some(item => ${n("bool")} && item !== ${n("maybeKey")})`,
        () => `KEYS.some(key => state.tags[key] && key === ${n("maybeKey")})`, () => `KEYS.every(key => ${n("tags")}[key] || ${n("bool")})`, () => `KEYS.includes(${n("maybeKey")})`,
        () => `/^x|^${pick(["y", "z"])}$/.test(${n("key")})`, () => `(${n("key")} < ${n("key")})`, () => `new Set(${n("log")}).has(${n("key")})`, () => `(${n("log")}.join("") === ${pick(["\"xy\"", "\"\"", "\"yx\""])})`, () => `(${n("key")} in ${n("tags")})`, () => `${n("tags")}[${n("key")}]`, () => "(`${state.n}` === \"1\")",
        () => `same(${n("log")}, ${n("log")})`, () => `${n("log")}.${pick(["some", "every"])}((item, at) => at === ${n("num")} || item === ${n("maybeKey")})`, () => `${n("log")}.includes(${n("maybeKey")})`,
        () => `${n("log")}.some(item => ${n("log")}.filter(one => one === item).length > 1)`, () => `same(${n("log")}.map(k => ({ k, on: ${n("bool")} })).find(one => one.on), { k: ${n("key")}, on: true })`,
      ])();
      case "key": return pick([() => `TABLE[${n("key")}].next`, () => `(${n("maybeKey")} ?? ${n("key")})`, () => `demand(${n("maybeKey")})`])();
      case "maybeKey": return pick([() => `${n("log")}.findLast((item, at) => item === ${n("maybeKey")} || at < ${n("num")})`, () => `${n("log")}.toSorted()[0]`, () => `${n("log")}.at(state.n - ${n("num")})`, () => `${n("t")}?.k`, () => n("key"), () => `KEYS.find(key => ${n("tags")}[key])`, () => `busy(${n("step")})?.who`, () => `${n("log")}.find(item => item !== ${n("maybeKey")})`, () => `${n("log")}[${n("num")}]`])();
      case "maybeNum": return pick([() => `${n("t")}?.m`, () => n("num"), () => `busy(${n("step")})?.i`])();
      case "t": return pick([() => `({ k: ${n("key")}, m: ${n("maybeNum")} })`, () => `({ ...${n("t")}, k: ${n("key")} })`, () => `({ k: ${n("key")}, ...state.t })`, () => `(state.t && { ...state.t, m: ${n("num")} })`, () => `((({ m, ...rest }) => ({ ...rest, k: ${n("key")} }))(state.t ?? { k: "y", m: 1 }))`, () => `keep(state, ["t"]).t`])();
      case "step": return pick([() => `({ at: "busy", i: ${n("num")}, who: ${n("maybeKey")} })`, () => `(state.step.at === "busy" ? { ...state.step, i: ${n("num")} } : state.step)`])();
      case "tags": return pick([() => `Tags.union(${n("tags")}, ${n("tags")})`, () => `Tags.difference(${n("tags")}, ${n("tags")})`, () => `Tags.intersection(${n("tags")}, ${n("tags")})`, () => `Tags.of(${n("key")})`, () => `Tags.where(key => ${n("bool")} || key === ${n("key")})`, () => `({ ...${n("tags")}, x: ${n("bool")} })`, () => `each(KEYS, key => ${n("tags")}[key] !== ${n("bool")})`])();
      case "log": return pick([() => `[${n("key")}]`, () => `[...state.log, ${n("key")}]`, () => `[${n("key")}, ${n("key")}]`,
        () => { const item = `item${++locals}`; return `${n("log")}.filter((${item}, at) => ${item} !== ${n("maybeKey")} ${pick(["", "|| at > 0", "&& at < state.n", `&& ${item} !== "y"`])})`; },
        () => `${n("log")}.map(${pick(["item => item === \"x\" ? \"y\" : \"x\"", "item => TABLE[item].next", "(item, at) => at === 1 ? \"x\" : item"])})`,
        () => `[...${n("log")}, ...${n("log")}${chance(0.5) ? `, ${n("key")}` : ""}]`, () => `${n("log")}.concat(${n("log")})`,
        () => `${n("log")}.flatMap(item => ${pick(["[item, item]", "item === \"x\" ? [] : [item]", "state.log"])})`,
        () => `((list) => { const at = list.findIndex(item => item === ${n("maybeKey")}); return list.filter((_, i) => i !== at); })(${n("log")})`,
        () => `${n("log")}.reduce((open, item) => open.some(one => one === item) ? open.filter(one => one !== item) : [...open, item], [])`])();
    }
  };
  const written = (depth: number): string => {
    const some = (["n:num", "s", "t:t", "step:step", "on:bool", "log:log", "tags:tags"] as const).filter(() => chance(0.4))
      .map(item => item === "s" ? `s: ${of("bool", 1)} ? "a" : "b"` : (([name, kind]) => `${name}: ${of(kind as Kind, depth)}`)(item.split(":") as [string, string]));
    const from = pick(["...state", "...state", "...keep(state, [\"n\", \"t\", \"step\", \"s\"]), on: true, log: [], tags: Tags.of()", "...(({ t, ...free }) => free)(state)"]);
    return `{ ${[from, ...some].join(", ")} }`;
  };
  const answer = (depth: number): string => pick([() => `{ state: ${written(depth)} }`, () => `{ state: ${written(depth)} }`, () => `{ state }`, () => `{ refused: "no " + ${of("key", 1)} }`, () => `{ state, commands: ${of("bool", 1)} ? [{ type: "go" }] : [] }`, () => `{ effects: [effect("send", ${written(1)}, ${pick([() => "{}", () => `${of("bool", 1)} ? { failure: ${written(1)} } : {}`, () => `{ failure: ${of("bool", 1)} ? ${written(1)} : undefined }`])()})] }`])();
  const body = `(state, command) => {
    if (command.type === "go") { if (${of("bool", 2)}) return ${answer(2)}; }
    else if (${of("bool", 2)}) { const { v, q = 1 } = command; if (q > ${of("num", 1)}) return ${answer(1)}; return { state: { ...state, t: { k: v, m: q } } }; }
    switch (state.step.at) { case "idle": return ${answer(2)}; case "busy": { const { i, who } = state.step; if (who && i > 0) return { state: { ...state, n: i, log: [who] } }; break; } }
    return ${answer(2)};
  }`;
  inUpdate = false;
  return { update: body, law: `state => ${of("bool", 3)}` };
}
