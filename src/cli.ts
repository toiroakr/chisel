#!/usr/bin/env node
import "./decimal-js.js";
import "./checks.js";
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
import { runIsolated } from "./isolated.js";

import { readFileSync, realpathSync } from "node:fs";
import { copyFile, link, mkdir, mkdtemp, rename, rm, stat, writeFile } from "node:fs/promises";
import { extname, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { arg, defineCommand, runCommand as executeCommand } from "@politty/zod";
import { tsImport } from "tsx/esm/api";
import { z } from "zod";
import { analyzeContract, checkContract, diffContracts, mutateContract } from "./contracts.js";
import { isBehavior, performExecution, refuseOlderKinds } from "./behavior.js";
import type { AnyBehavior, AnyImplementation } from "./behavior.js";
import { decode, encode } from "./codec.js";
import { array, enumOf, int, object, string } from "./schema.js";
import type { Beside } from "./beside.js";
import { formatKey, formatTypeScriptValue } from "./codegen.js";
import {
  spec,
  check,
  examples,
  generate,
  isSpecification,
  modelChanges,
} from "./specification.js";
import type { ModelChange } from "./changes.js";
import { describeWalk } from "./rewrites.js";
import type { EnsuresClassification, EnsuresReport } from "./ensures.js";
import { verify } from "./proof.js";
import { proveEquivalent } from "./lean-prove.js";
import type { LeanProofResult } from "./lean-prove.js";
import { isMachine, runMachine } from "./machine.js";
import { encodeExecution, runRepl } from "./repl.js";
import { createInterface } from "node:readline";
import type { Machine } from "./machine.js";
import { checkInterleavings } from "./interleave.js";
import { checkMachine, checkMachineGroup, checkMachineParallel, isMachineSpecification, isPlain } from "./machine-check.js";
import type { GroupSummary } from "./machine-check.js";
import { SINGLE_INPUT } from "./single-input.js";
import { explainMachine, renderExplanation } from "./explain.js";
import { diagramData, diagramFlow, diagramMachine, diagramTrace, legendWords } from "./diagram.js";
import { wayTable } from "./way-table.js";
import { exampleTable } from "./example-table.js";
import { compareTrust } from "./evidence.js";
import type { EvidenceReport } from "./evidence.js";
import { lintOverclaims } from "./explain-lint.js";
import { simulateMachine } from "./simulate.js";
import { machineDocs } from "./machine-docs.js";
import type { MachineMatrix, MachineReport, MutantReport } from "./machine-check.js";
import type { StateSpaceReport } from "./machine-space.js";
import type { SliceReport } from "./machine-slice.js";
import type { AssumptionReport } from "./machine-refine.js";
import type { MachineSpecification } from "./machine-check.js";
import type { LawNotes } from "./world.js";
import { toItf, type ItfTraceLike } from "./itf.js";
import type { AnySchema } from "./schema.js";
import { itfTraceOfTla, type TlaTraceStep } from "./tla-itf.js";
import { checkInterleavingsTla, checkMachineTla, proveMachine, toTla } from "./tla.js";
import { reportDocument } from "./report-json.js";
import { diagnosticLine, diagnostics, findDiagnostic, formatDiagnostic, searchDiagnostics } from "./diagnostics.js";
import type {
  AdequacyReport,
  ExampleSet,
  BorderCoverage,
  CoverageStatus,
  GeneratedExample,
  Measure,
  PartitionCoverage,
  RulesMeasure,
  Specification,
  Verdict,
} from "./specification.js";

interface LoadedTarget {
  readonly behaviorBinding: string;
  readonly specification: Specification;
  readonly synthesized: boolean;
  readonly implementations?: readonly AnyImplementation[];
}

const fileArg = arg(z.string({ error: "Missing required argument <file>" }), {
  positional: true,
  description: "The spec file exporting a behavior or specification",
});

const pairArgs = {
  pairObligations: arg(z.coerce.number().int().positive().optional(), { description: "Limit on the pair obligations checked (default 20000)" }),
  pairCandidates: arg(z.coerce.number().int().positive().optional(), { description: "Limit on the candidates tried to build a combination (default 4096)" }),
};
function pairOptions(args: { pairObligations?: number | undefined; pairCandidates?: number | undefined }) {
  return { ...(args.pairObligations === undefined ? {} : { obligations: args.pairObligations }), ...(args.pairCandidates === undefined ? {} : { candidates: args.pairCandidates }) };
}

const behaviorArg = arg(z.string().optional(), {
  description: "Only target the specification whose declared behavior name matches",
});

const contractArgs = {
  file: fileArg,
  behavior: behaviorArg,
  candidates: arg(z.coerce.number().int().positive().default(4096), { description: "Maximum input and result pairs per search" }),
};

const contractCommand = defineCommand({
  name: "contract",
  description: "Check the results allowed by a pure behavior, independently of its implementation (JSON)",
  args: z.object({
    ...contractArgs,
    deterministic: arg(z.boolean().default(false), { description: "Require a unique result for each valid input" }),
    mutate: arg(z.boolean().default(false), { description: "Require the examples to detect changes to the contract" }),
  }),
  run: async args => {
    const targets = await loadTargets(args.file, args.behavior, true);
    const reports = targets.map(({ specification }) => {
      const examples = specification.examples;
      const analysis = analyzeContract(examples.behavior, args);
      const checked = checkContract(examples, args);
      const mutation = args.mutate && checked.entailed ? mutateContract(examples, args) : undefined;
      return { ...analysis, examples: checked, mutation };
    });
    console.log(JSON.stringify(reports, jsonReplacer, 2));
    if (reports.some(r => r.status !== "held" || (r.examples.rows.length && !r.examples.entailed) ||
       (args.mutate && !r.mutation?.complete))) throw new Error("A contract check failed or was incomplete");
  },
});

const diffCommand = defineCommand({
  name: "diff",
  description: "Compare two finite pure contracts (JSON). Fail on newly allowed answers or an incomplete comparison",
  args: z.object({
    ...contractArgs,
    after: arg(z.string(), { positional: true, description: "File exporting the proposed behavior" }),
  }),
  run: async args => {
    const pick = async (file: string) => {
      const targets = await loadTargets(file, args.behavior, true);
      if (targets.length !== 1) throw new Error("Select one contract with --behavior");
      return targets[0]!.specification.examples.behavior;
    };
    const diff = diffContracts(await pick(args.file), await pick(args.after), args);
    console.log(JSON.stringify(diff, jsonReplacer, 2));
    if (diff.status !== "equivalent" && diff.status !== "strengthened") throw new Error("Contract comparison: " + diff.status);
  },
});

const checkCommand = defineCommand({
  name: "check",
  description: "Report how adequate a specification is",
  args: z.object({
    file: fileArg,
    behavior: behaviorArg,
    timeout: arg(z.coerce.number().int().positive().default(30000), { description: "Time limit in milliseconds, including loading the module" }),
    strict: arg(z.boolean().default(false), {
      description: "Fail with exit code 1 when the specification is not adequate",
    }),
    json: arg(z.boolean().default(false), {
      description: "Print the report as JSON",
    }),
    level: arg(z.enum(["light", "full"]).default("full"), {
      description: "light skips the searching and proving stages and never answers satisfied; full (default) runs everything",
    }),
    disregardCombinations: arg(z.coerce.number().int().positive().optional(), {
      description: "Limit on the combinations tried when checking disregards (default 255)",
    }),
    disregardCandidates: arg(z.coerce.number().int().positive().optional(), {
      description: "Limit on the candidates counted when checking disregards (default 4096)",
    }),
    ...pairArgs,
    feasibilityCombinations: arg(z.coerce.number().int().positive().optional(), {
      description: "Limit on the value combinations tried when checking ways and border points together with invariants (default 4096)",
    }),
    feasibilityWays: arg(z.coerce.number().int().positive().optional(), {
      description: "Limit on the ways followed per decision; a decision with more is not measured (default 10000)",
    }),
    toTheEnd: arg(z.boolean().default(false), {
      description: "Lift the limit on the ways: measure a decision with more ways than --feasibility-ways as written, --feasibility-combinations and the worker heap still apply (a run cut by --timeout is undetermined, never satisfied)",
    }),
  }),
  run: async args => {
    const targets = await loadTargets(args.file, args.behavior);
    const disregards = {
      ...(args.disregardCombinations === undefined ? {} : { combinations: args.disregardCombinations }),
      ...(args.disregardCandidates === undefined ? {} : { candidates: args.disregardCandidates }),
    };
    if (!args.json && args.level === "full") {
      // Said before the measurement, which may take long and does not change it.
      const changes = targets.flatMap(target => modelChanges(target.specification, { feasibility: feasibilityOptions(args), toTheEnd: args.toTheEnd }));
      if (changes.length > 0) {
        const text = formatChanges(changes);
        if (!isMainThread && workerData?.chisel === true) parentPort!.postMessage({ kind: "early", message: text });
        else console.log(text);
      }
    }
    const reports = await Promise.all(
      targets.map(target =>
        check(target.specification, {
          level: args.level,
          disregards,
          feasibility: feasibilityOptions(args),
          toTheEnd: args.toTheEnd,
          pairs: pairOptions(args),
          progress: postProgress,
        }),
      ),
    );
    if (args.json) {
      const document = reportDocument(reports, { id: resolve(args.file), name: args.file });
      console.log(JSON.stringify(document, undefined, 2));
    } else {
      for (const report of reports) {
        console.log(formatReport(report));
      }
    }
    if (args.strict && reports.some(report => report.verdict !== "satisfied")) {
      throw new Error("Some specification is not adequate");
    }
  },
});

const generateCommand = defineCommand({
  name: "generate",
  description: "Print example templates for the input variants not yet covered",
  args: z.object({
    file: fileArg,
    behavior: behaviorArg,
    timeout: arg(z.coerce.number().int().positive().default(30000), { description: "Time limit in milliseconds, including loading the module" }),
    ways: arg(z.boolean().default(false), {
      description: "Also print rows for ways that moving one position cannot take, by writing finite values together",
    }),
    ...pairArgs,
    feasibilityCombinations: arg(z.coerce.number().int().positive().optional(), {
      description: "Limit on the value combinations tried when composing rows together with invariants (default 4096)",
    }),
    feasibilityWays: arg(z.coerce.number().int().positive().optional(), {
      description: "Limit on the ways followed per decision; the ways of a decision with more are not composed (default 10000)",
    }),
  }),
  run: async args => {
    const targets = await loadTargets(args.file, args.behavior);
    const printed = targets.map(target => {
      const { rows: generated, notComposed } = generate(
        target.specification.examples,
        target.specification.implementation,
        {
          ways: args.ways,
          feasibility: feasibilityOptions(args),
          pairs: pairOptions(args),
          fakes: target.specification.fakes,
          progress: postProgress,
        },
      );
      return [
        formatGeneratedExamples(target, generated),
        ...notComposed.map(way => `// Way not composed: ${way}`),
      ];
    });
    if (targets.some(target => target.synthesized)) {
      // A decimal's rows are written with decimal.js, which the file then imports.
      const decimal = printed.flat().some(line => line.includes("new Decimal("));
      console.log(`import * as c from "@toiroakr/chisel/full";\n${decimal ? 'import { Decimal } from "decimal.js";\n' : ""}`);
    }
    for (const line of printed.flat()) {
      console.log(line);
    }
  },
});

const runCommand = defineCommand({
  name: "run",
  description: "Run the implementation once on JSON input and print the result and effects as JSON",
  args: z.object({
    file: fileArg,
    behavior: behaviorArg,
    timeout: arg(z.coerce.number().int().positive().default(30000), { description: "Time limit in milliseconds, including loading the module" }),
    input: arg(z.string({ error: "Missing required option --input" }), {
      description: "The input as JSON; write Decimal and Temporal values as strings",
    }),
  }),
  run: async args => {
    const targets = await loadTargets(args.file, args.behavior, true);
    const implementations = [...new Set(targets.flatMap(target => target.implementations ?? []))];
    if (implementations.length !== 1) {
      throw new Error(implementations.length === 0
        ? "No implementation can run. Give the spec an implementation or export one"
        : "Cannot choose a single implementation. Name a behavior with exactly one implementation using --behavior");
    }
    const implementation = implementations[0]!;
    const definition = implementation.behavior;
    if (Object.keys(definition.dependencies).length > 0) {
      throw new Error(`${definition.name} has dependencies. Run it with perform and pass the dependencies`);
    }
    let json: unknown;
    try {
      json = JSON.parse(args.input);
    } catch {
      throw new Error("--input must be valid JSON");
    }
    const input = decode(definition.input, json);
    if (!input.success) {
      throw new Error(input.issues.map(issue => `${issue.path}: ${issue.message}`).join("\n"));
    }
    const execution = await performExecution(implementation, input.value);
    const output = encode(object({ result: definition.result, effects: array(definition.effects) }), execution);
    if (!output.success) {
      throw new Error(output.issues.map(issue => `${issue.path}: ${issue.message}`).join("\n"));
    }
    console.log(JSON.stringify(output.value, undefined, 2));
  },
});

const verifyCommand = defineCommand({
  name: "verify",
  description: "Check that construction and postconditions are proved for every input (undetermined also fails)",
  args: z.object({
    file: fileArg, behavior: behaviorArg,
    json: arg(z.boolean().default(false), { description: "Print the proof result as JSON" }),
    timeout: arg(z.coerce.number().int().positive().default(30000), { description: "Time limit in milliseconds, including loading the module" }),
    candidates: arg(z.coerce.number().int().positive().default(4096), { description: "Limit on the inputs enumerated" }),
    ways: arg(z.coerce.number().int().positive().default(10000), { description: "Limit on the construction paths enumerated" }),
  }),
  run: async args => {
    const targets = await loadTargets(args.file, args.behavior, true);
    const implementations = [...new Set(targets.flatMap(target => target.implementations ?? []))];
    if (!implementations.length) throw new Error("No implementation to verify");
    const proofs = implementations.map(implementation => ({ behavior: implementation.behavior.name, ...verify(implementation, { candidates: args.candidates, ways: args.ways }) }));
    if (args.json) console.log(JSON.stringify(proofs, jsonReplacer, 2));
    else for (const proof of proofs) for (const decision of proof.decisions) {
      console.log(decision.status === "verified" ? `${proof.behavior}/${decision.decision}: verified` : diagnosticLine("CHISEL001", resolve(args.file), `${proof.behavior}/${decision.decision}: ${decision.status}: ${decision.reason}`));
    }
    if (proofs.some(proof => proof.status !== "verified")) throw new Error("Some implementation has a construction guarantee that could not be proved");
  },
});

const equivalentCommand = defineCommand({
  name: "equivalent",
  description: "Prove with the optional external tool Lean 4 that two implementations answer alike for every input of each case they share (a case not proved fails)",
  args: z.object({
    file: fileArg,
    left: arg(z.string({ error: "Missing required option --left" }), { description: "Export name of one implementation to compare" }),
    right: arg(z.string({ error: "Missing required option --right" }), { description: "Export name of the other implementation to compare" }),
    json: arg(z.boolean().default(false), { description: "Print the results as JSON" }),
    timeout: arg(z.coerce.number().int().positive().default(120000), { description: "Time limit in milliseconds for the whole run, loading the module and Lean included" }),
    lean: arg(z.string().optional(), { description: "The lean executable (default: $CHISEL_LEAN, else lean on the path)" }),
    leanTimeout: arg(z.coerce.number().int().positive().optional(), { description: "The most milliseconds to wait for Lean on one case (default 60000)" }),
    candidates: arg(z.coerce.number().int().positive().optional(), { description: "How many inputs chisel itself tries for a counterexample before asking Lean (default 256)" }),
  }),
  run: async args => {
    const module = (await tsImport(pathToFileURL(resolve(args.file)).href, import.meta.url)) as Readonly<Record<string, unknown>>;
    const pick = (name: string): AnyImplementation => {
      const value = module[name] as { readonly kind?: unknown; readonly behavior?: unknown } | undefined;
      if (typeof value !== "object" || value === null || value.kind !== "implementation" || !isBehavior(value.behavior)) {
        throw new Error(`${args.file} exports no implementation named ${name}`);
      }
      refuseOlderKinds(value as AnyImplementation);
      return value as AnyImplementation;
    };
    const left = pick(args.left);
    const right = pick(args.right);
    if (left.behavior !== right.behavior) {
      throw new Error(`${args.left} implements ${left.behavior.name} and ${args.right} implements ${right.behavior.name}; both must implement the same behavior, since the proof quantifies over one input schema`);
    }
    const options = {
      ...(args.lean === undefined ? {} : { lean: args.lean }),
      ...(args.leanTimeout === undefined ? {} : { timeoutMs: args.leanTimeout }),
      ...(args.candidates === undefined ? {} : { candidates: args.candidates }),
    };
    const undetermined = (reason: string): LeanProofResult => ({ status: "undetermined", reason });
    const results: { readonly case: string; readonly result: LeanProofResult }[] = [];
    for (const tag of [...new Set([...Object.keys(left.cases), ...Object.keys(right.cases)])]) {
      const a = left.cases[tag], b = right.cases[tag];
      const inspected = (decision: typeof a) => decision?.kind === "model" ? (decision.runs ?? decision.expression) : undefined;
      const sides = [left, right];
      if (a === undefined || b === undefined) { results.push({ case: tag, result: undetermined(`${a === undefined ? args.left : args.right} has no such case`) }); continue; }
      if (inspected(a) === undefined || inspected(b) === undefined) { results.push({ case: tag, result: undetermined("A case not written with model() cannot be compared") }); continue; }
      if (sides.some(side => Object.keys(side.behavior.dependencies).length > 0)) { results.push({ case: tag, result: undetermined("A behavior with dependencies cannot be compared") }); continue; }
      const variants = (left.behavior.input as { variants?: Record<string, never> }).variants;
      const schema = variants?.[tag];
      if (schema === undefined) { results.push({ case: tag, result: undetermined("The schema of the input case cannot be read") }); continue; }
      results.push({ case: tag, result: await proveEquivalent(inspected(a), inspected(b), schema, options) });
    }
    if (results.length === 0) throw new Error("There is no case to compare");
    if (args.json) console.log(JSON.stringify(results, jsonReplacer, 2));
    else for (const { case: tag, result } of results) {
      const detail = result.status === "proved" ? `proved by Lean (axioms: ${result.axioms.join(", ") || "none"}; signed zero ${result.signedZero}; ${result.scope})`
        : result.status === "refuted" ? `refuted: input ${JSON.stringify(result.input, jsonReplacer)} answers ${JSON.stringify(result.left, jsonReplacer)} and ${JSON.stringify(result.right, jsonReplacer)}`
        : `undetermined: ${result.reason}`;
      const where = `${args.left}/${args.right}/${tag}: ${detail}`;
      console.log(result.status === "proved" ? `${resolve(args.file)}: equivalent: ${where}` : diagnosticLine("CHISEL002", resolve(args.file), where));
    }
    if (results.some(item => item.result.status !== "proved")) throw new Error("Some case was not proved equivalent");
  },
});

const docCommand = defineCommand({
  name: "doc",
  description: "Explain a diagnostic code: its meaning, an example that triggers it and the usual fix (`--search <term>` lists the codes that match)",
  args: z.object({
    code: arg(z.string().optional(), { positional: true, description: "The diagnostic code, such as CHISEL001" }),
    search: arg(z.string().optional(), { description: "List the codes whose title, meaning or fix contains this text" }),
  }),
  run: args => {
    const known = diagnostics.map(entry => entry.code).join(", ");
    if (args.search !== undefined) {
      if (args.code !== undefined) throw new UsageError("<code> cannot be used with --search");
      const found = searchDiagnostics(args.search);
      if (found.length === 0) throw new Error(`No diagnostic code matches "${args.search}". Known codes: ${known}`);
      for (const entry of found) console.log(`${entry.code}  ${entry.title}`);
      return;
    }
    if (args.code === undefined) throw new UsageError(`Missing required argument <code>. Known codes: ${known}`);
    const entry = findDiagnostic(args.code);
    if (entry === undefined) throw new UsageError(`Unknown diagnostic code ${args.code}. Known codes: ${known}`);
    console.log(formatDiagnostic(entry));
  },
});

const docsCommand = defineCommand({
  name: "docs",
  description: "Write Markdown for each machine in a file: its state, commands, invariants, transitions, goals and liveness, from what the declarations already hold",
  args: z.object({
    file: fileArg,
    name: arg(z.string().optional(), { description: "Only the machine specification with this name" }),
    timeout: arg(z.coerce.number().int().positive().default(30000), { description: "Time limit for loading the module (milliseconds)" }),
  }),
  run: async args => {
    console.log((await loadSpecifications(args.file, args.name)).map(machineDocs).join("\n").trimEnd());
  },
});

const explainCommand = defineCommand({
  name: "explain",
  description: "Check each machine and state what the result guarantees: each law in words with its evidence, goals never reached, and what was not checked",
  args: z.object({
    file: fileArg,
    timeout: arg(z.coerce.number().int().positive().default(30000), { description: "Time limit in milliseconds for loading the module and checking it" }),
    name: arg(z.string().optional(), { description: "The machine to check" }),
    json: arg(z.boolean().default(false), { description: "Print the explanations as JSON" }),
    mutate: arg(z.boolean().default(false), { description: "Also change each guard of the machine one at a time, so the explanation says which changes no law noticed" }),
    examples: arg(z.boolean().default(false), { description: "Show a concrete case of each invariant and precondition: an allowed state, a command it accepts and one it refuses" }),
    lint: arg(z.string().optional(), { description: "Check a written report against the explanation instead of printing it: exit 1 and list each sentence that claims more than the evidence shows" }),
    maxStates: arg(z.coerce.number().int().positive().optional(), { description: "The most states to reach (default 10000)" }),
    maxCommands: arg(z.coerce.number().int().positive().optional(), { description: "The most follow-up commands to run (default 1000)" }),
    domainLimit: arg(z.coerce.number().int().positive().optional(), { description: "The most commands to list (default 10000)" }),
  }),
  run: async args => {
    const loaded = await loadSpecifications(args.file, args.name), read = args.mutate ? await asTerms(args.file, loaded) : loaded.map((declaration): Read => ({ declaration }));
    for (const { readAssumes } of read) for (const line of assumptionLines(readAssumes, "")) console.error(line.slice(2));
    const machines = read.map(({ declaration }) => declaration);
    const options = {
      ...(args.mutate ? { mutate: true } : {}),
      ...(args.maxStates === undefined ? {} : { maxStates: args.maxStates }),
      ...(args.maxCommands === undefined ? {} : { maxCommands: args.maxCommands }),
      ...(args.domainLimit === undefined ? {} : { domainLimit: args.domainLimit }),
    };
    const explanations = machines.map(declaration => explainMachine(declaration, checkMachine(declaration, options), args.examples ? { examples: true } : {}));
    if (args.lint !== undefined) {
      if (explanations.length > 1) throw new UsageError("--lint checks a report against one machine's explanation: pass --name");
      const text = readFileSync(resolve(args.lint), "utf8");
      const findings = explanations.flatMap(explanation => lintOverclaims(text, explanation).map(finding => ({ machine: explanation.machine, ...finding })));
      const unique = [...new Map(findings.map(finding => [`${finding.sentence}|${finding.reason}`, finding])).values()];
      for (const finding of unique) console.log(`${args.lint}: overclaim "${finding.phrase}" in "${finding.sentence}": ${finding.reason}`);
      if (unique.length > 0) throw new Error(`${unique.length} sentence${unique.length === 1 ? " claims" : "s claim"} more than the evidence shows`);
      return;
    }
    if (args.json) console.log(JSON.stringify(explanations.map((explanation, index) => read[index]!.readAssumes === undefined ? explanation : { ...explanation, readAssumes: read[index]!.readAssumes }), jsonReplacer, 2));
    else console.log(explanations.map(renderExplanation).join("\n").trimEnd());
  },
});

const LEGEND_KEYS = Object.keys(legendWords);

// The wording a JSON file gives the legend: an object of strings under the keys `legendText` takes, and no other key, so a misspelt one is not silently ignored.
function legendWordsOf(file: string): Record<string, string> {
  let words: unknown;
  try { words = JSON.parse(readFileSync(resolve(file), "utf8")); } catch (error) { throw new UsageError(`--legend-text ${file}: ${(error as Error).message}`); }
  if (words === null || typeof words !== "object" || Array.isArray(words)) throw new UsageError(`--legend-text ${file} must hold a JSON object of strings`);
  for (const [key, value] of Object.entries(words)) {
    if (!LEGEND_KEYS.includes(key)) throw new UsageError(`--legend-text ${file}: unknown key "${key}"; the keys are ${LEGEND_KEYS.join(", ")}`);
    if (typeof value !== "string") throw new UsageError(`--legend-text ${file}: "${key}" must be a string`);
  }
  return words as Record<string, string>;
}

const diagramCommand = defineCommand({
  name: "diagram",
  description: "Draw a diagram, or write a table: the reachable states of each machine as a Graphviz DOT graph (--kind state, drawn with `dot -Tsvg`, commands are the arrows, a state that breaks an invariant is marked with the shortest way to it) the choices of each model() as a flowchart (--kind flow) or the data the behaviors work on as an entity-relationship diagram (--kind data)",
  args: z.object({
    file: arg(z.string().optional(), { positional: true, description: "The spec file exporting a behavior or specification (not needed with --legend-words)" }),
    legendWords: arg(z.boolean().default(false), { description: "Print the English wording of the legend as a JSON object, keyed as --legend-text takes it, and stop: translate the values and pass the file back with --legend-text. {fields} in \"fields\" stands for the list of the box's fields" }),
    timeout: arg(z.coerce.number().int().positive().default(30000), { description: "Time limit in milliseconds for loading the module and exploring" }),
    kind: arg(z.enum(["state", "flow", "table", "examples", "data"]).default("state"), { description: "What to draw: the states of a machine (state), the choices of a model (flow), a table of the ways of each implementation with the condition, result and whether an example row takes it (table), a table of the example rows with only the fields that change as columns (examples), or the data of the behaviors (data)" }),
    name: arg(z.string().optional(), { description: "The machine to draw" }),
    behavior: arg(z.string().optional(), { description: "The behavior whose model or data to draw (--kind flow, --kind data)" }),
    view: arg(z.string().optional(), { description: "Fold the states by these state fields (comma separated, for example phase): states with the same values are one node" }),
    out: arg(z.string().optional(), { description: "Write the diagram to this file instead of printing it" }),
    showRefusals: arg(z.boolean().default(false), { description: "Also draw a command that leaves the state as it was" }),
    legend: arg(z.enum(["inline", "none", "only"]).default("inline"), { description: "Where the legend of a state diagram goes: inside the figure (inline), left out (none), or alone as a diagram of its own (only), to be drawn as a separate image" }),
    legendOut: arg(z.string().optional(), { description: "Also write the legend of a state diagram, as a diagram of its own, to this file (with --legend none the figure then has none)" }),
    legendText: arg(z.string().optional(), { description: "A JSON file with the wording of the legend, to replace the English one (keys: plain, initial, terminal, fields, arrow, guards, groups, definitions, cut, counterexample, loop, loopsFailed, loopsDied, loopsUnchanged, stopped, violated)" }),
    guardLimit: arg(z.coerce.number().int().positive().optional(), { description: "The most characters of a condition on an arrow of a state diagram (default: no limit, the whole condition). A longer one is cut at a group boundary (whole 'all of' / 'any of' members are kept while they fit) and each group that lost members ends in a '…' line; the // guard line of the arrow keeps the whole condition" }),
    maxNodes: arg(z.coerce.number().int().positive().optional(), { description: "The most nodes to draw (default 60 for states, 40 for flowcharts and data), or the most rows of a table (default 200)" }),
    maxStates: arg(z.coerce.number().int().positive().optional(), { description: "The most states to explore (default 10000)" }),
    maxCommands: arg(z.coerce.number().int().positive().optional(), { description: "The most follow-up commands to run in one step (default 1000)" }),
    maxOutcomes: arg(z.coerce.number().int().positive().optional(), { description: "The most outcomes of one command to try (default 1000)" }),
  }),
  run: async args => {
    if (args.legendWords) { console.log(JSON.stringify(legendWords, null, 2)); return; }
    if (args.file === undefined) throw new UsageError("Missing required argument <file>");
    if (args.kind === "data") {
      const behaviors = [...new Set((await loadTargets(args.file, args.behavior, true)).map(target => target.specification.examples.behavior))];
      if (behaviors.length === 0) throw new Error(`${args.file} exports no behavior to draw`);
      const schemas: Record<string, AnySchema> = {};
      for (const behavior of behaviors) {
        // Two behaviors may share a name, and the later must not overwrite the earlier.
        let base = behavior.name;
        for (let copy = 2; Object.hasOwn(schemas, `${base}.input`); copy += 1) base = `${behavior.name} (${copy})`;
        schemas[`${base}.input`] = behavior.input as AnySchema;
        schemas[`${base}.result`] = behavior.result as AnySchema;
        schemas[`${base}.effects`] = behavior.effects as AnySchema;
      }
      const diagram = diagramData(schemas, args.maxNodes === undefined ? {} : { maxNodes: args.maxNodes });
      if (diagram.status === "refused") throw new Error(diagram.reason);
      const text = `${diagram.text}${diagram.notes.map(note => `%% note: ${note}\n`).join("")}`;
      if (args.out === undefined) console.log(text.trimEnd());
      else await writeFile(resolve(args.out), text);
      return;
    }
    if (args.kind === "examples") {
      const targets = await loadTargets(args.file, args.behavior, true);
      const written = targets.map(target => `## ${target.specification.examples.behavior.name}\n\n${exampleTable(target.specification.examples, args.maxNodes === undefined ? {} : { maxRows: args.maxNodes }).text}`);
      if (written.length === 0) throw new Error(`${args.file} exports no examples to tabulate`);
      const text = written.join("\n");
      if (args.out === undefined) console.log(text.trimEnd());
      else await writeFile(resolve(args.out), text);
      return;
    }
    if (args.kind === "table") {
      const targets = await loadTargets(args.file, args.behavior, true);
      const written: string[] = [];
      for (const target of targets) {
        const implementations = [...new Set([...target.specification.implementation === undefined ? [] : [target.specification.implementation], ...target.implementations ?? []])];
        for (const implementation of implementations) {
          const specification = { ...target.specification, implementation };
          const report = await check(specification);
          const table = wayTable(specification, {
            ...report.measures.rules.status === "complete" || report.measures.rules.status === "partial" ? { coverage: report.measures.rules.rules } : {},
            ...args.maxNodes === undefined ? {} : { maxRows: args.maxNodes },
          });
          const name = implementations.length > 1 ? `${implementation.behavior.name} (implementation ${implementations.indexOf(implementation) + 1})` : implementation.behavior.name;
          written.push(`### ${name}\n\n${table.text}`);
        }
      }
      if (written.length === 0) throw new Error(`${args.file} exports no implementation to tabulate`);
      const text = written.join("\n");
      if (args.out === undefined) console.log(text.trimEnd());
      else await writeFile(resolve(args.out), text);
      return;
    }
    if (args.kind === "flow") {
      const targets = await loadTargets(args.file, args.behavior, true);
      const drawn: string[] = [];
      const names: string[] = [];
      for (const target of targets) {
        // Every implementation of the behavior is drawn, so none is silently left out.
        const implementations = [...new Set([...target.specification.implementation === undefined ? [] : [target.specification.implementation], ...target.implementations ?? []])];
        for (const implementation of implementations) {
          const report = await check({ ...target.specification, implementation });
          const diagram = diagramFlow(implementation, {
            ...report.measures.rules.status === "complete" || report.measures.rules.status === "partial" ? { coverage: report.measures.rules.rules } : {},
            ...args.maxNodes === undefined ? {} : { maxNodes: args.maxNodes },
          });
          if (diagram.status === "refused") throw new Error(`${implementation.behavior.name}: ${diagram.reason}`);
          const notes = [...diagram.notes.map(note => `%% note: ${note}`), ...diagram.open === 0 ? [] : [`%% ${diagram.open} way${diagram.open === 1 ? "" : "s"} no row takes, drawn dashed`]];
          drawn.push(`${diagram.text}${notes.length === 0 ? "" : `${notes.join("\n")}\n`}`);
          names.push(implementations.length > 1 ? `${implementation.behavior.name} (implementation ${implementations.indexOf(implementation) + 1})` : implementation.behavior.name);
        }
      }
      if (drawn.length === 0) throw new Error(`${args.file} exports no implementation to draw`);
      // One Mermaid diagram per block: several flowcharts in one block do not parse.
      const blocks = drawn.length === 1 ? drawn : drawn.map((text, index) => `### ${names[index]}\n\n\`\`\`mermaid\n${text}\`\`\`\n`);
      const text = blocks.join("\n");
      if (args.out === undefined) console.log(text.trimEnd());
      else await writeFile(resolve(args.out), text);
      return;
    }
    const machines = await loadSpecifications(args.file, args.name);
    const fields = args.view === undefined ? undefined : args.view.split(",").map(field => field.trim()).filter(field => field !== "");
    if (fields !== undefined && fields.length === 0) throw new UsageError("--view needs at least one state field");
    const view = fields === undefined ? undefined : (state: unknown) => {
      const record = state as Record<string, unknown>;
      const unknown = fields.find(field => record === null || typeof record !== "object" || !Object.hasOwn(record, field));
      if (unknown !== undefined) throw new UsageError(`--view ${unknown} is not a field of the state`);
      return fields.length === 1 ? record[fields[0]!] : Object.fromEntries(fields.map(field => [field, record[field]]));
    };
    if (args.legend === "only" && machines.length > 1) throw new UsageError("--legend only draws the legend of one machine: pass --name");
    if (args.legendOut !== undefined && machines.length > 1) throw new UsageError("--legend-out writes the legend of one machine: pass --name");
    const legendText = args.legendText === undefined ? undefined : legendWordsOf(args.legendText);
    const legends: string[] = [];
    const drawn = machines.map(declaration => {
      const diagram = diagramMachine(declaration, {
        ...view === undefined ? {} : { view }, showRefusals: args.showRefusals, legend: args.legend,
        ...legendText === undefined ? {} : { legendText },
        ...args.guardLimit === undefined ? {} : { guardLimit: args.guardLimit },
        ...args.maxNodes === undefined ? {} : { maxNodes: args.maxNodes },
        ...args.maxStates === undefined ? {} : { maxStates: args.maxStates },
        ...args.maxCommands === undefined ? {} : { maxCommands: args.maxCommands },
        ...args.maxOutcomes === undefined ? {} : { maxOutcomes: args.maxOutcomes },
      });
      if (diagram.status === "refused") throw new Error(`${declaration.name}: ${diagram.reason}`);
      legends.push(diagram.legend);
      const notes = [...diagram.violations.map(reason => `// violated: ${reason}`), ...diagram.notes.flatMap(note => note.split(/\r\n|[\r\n\u2028\u2029]/).map(line => `// note: ${line}`))];
      return `${machines.length > 1 ? `// ${declaration.name}\n` : ""}${diagram.text}${notes.length === 0 ? "" : `${notes.join("\n")}\n`}`;
    });
    const text = drawn.join("\n");
    if (args.legendOut !== undefined) await writeFile(resolve(args.legendOut), legends[0]!);
    if (args.out === undefined) console.log(text.trimEnd());
    else await writeFile(resolve(args.out), text);
  },
});

type WrittenTrace = { name: string; trace: ItfTraceLike; schema?: AnySchema | undefined; held?: boolean };
const modelCheckCommand = defineCommand({
  name: "model-check",
  description: "Check every reachable state over a finite command domain",
  args: z.object({
    file: fileArg,
    name: arg(z.string().optional(), { description: "The machine to check" }),
    json: arg(z.boolean().default(false), { description: "Print the check result as JSON" }),
    engine: arg(z.enum(["chisel", "tla"]).default("chisel"), { description: "State exploration engine (chisel / tla)" }),
    timeout: arg(z.coerce.number().int().positive().default(30000), { description: "Time limit in milliseconds, including loading the module and checking" }),
    maxStates: arg(z.coerce.number().int().positive().optional(), { description: "Limit on the reachable states (default 10000)" }),
    maxDepth: arg(z.coerce.number().int().positive().optional(), { description: "The longest command sequence to explore, one more command is still checked from the states at that depth (default unbounded; not applied to interleavings)" }),
    maxCommands: arg(z.coerce.number().int().positive().optional(), { description: "Limit on the follow-up commands run (default 1000)" }),
    domainLimit: arg(z.coerce.number().int().positive().optional(), { description: "Limit on the commands enumerated (default 10000)" }),
    maxMemory: arg(z.coerce.number().positive().optional(), { description: "With --engine chisel, stop when the heap in use passes this many megabytes and answer undetermined with the states reached, instead of running out of memory" }),
    fingerprint: arg(z.boolean().default(false), { description: "With --engine chisel, keep a 128-bit hash of each state instead of the state (as TLC does): less memory, and a held answer is then probabilistic (not with liveness)" }),
    jobs: arg(z.coerce.number().int().positive().default(1), { description: "With --engine chisel, search the groups of starts that differ in a field no command changes in this many worker threads (default 1); the report is the same whatever the number" }),
    simulate: arg(z.boolean().default(false), { description: "Sample random command sequences instead of enumerating every reachable state (--seed also turns it on); answers broken or undetermined, never held" }),
    seed: arg(z.coerce.number().int().min(0).max(4294967295).optional(), { description: "With --simulate, the seed of the random source (default 1); the same seed draws the same runs. With --sample-starts, the seed of the draw of starts" }),
    sampleStarts: arg(z.coerce.number().int().positive().optional(), { description: "With --engine chisel, where the starts of initialFrom are too many to list (past --domain-limit), draw this many and search each exhaustively; a violation is broken, otherwise the answer is undetermined, never held, and names the sample and --seed" }),
    runs: arg(z.coerce.number().int().positive().optional(), { description: "With --simulate, the number of runs (default 100)" }),
    steps: arg(z.coerce.number().int().positive().optional(), { description: "With --simulate, the commands in one run (default 20)" }),
    validationLimit: arg(z.coerce.number().int().positive().optional(), { description: "With --engine tla, the most (state, command) pairs the translation is compared with TypeScript on (default 20000; a spread over more is sampled)" }),
    mbt: arg(z.boolean().default(false), { description: "With --out-itf on the chisel engine, write mbt::actionTaken and mbt::nondetPicks into each state, as quint run --mbt does" }),
    outItf: arg(z.string().optional(), { description: "Write each counterexample, and with --traces each run kept, as an ITF trace to this file (several: a counter and the machine name go before the extension)" }),
    traces: arg(z.coerce.number().int().positive().optional(), { description: "With --simulate, keep this many runs that broke nothing, for a test to replay: in the --json report, and as files with --out-itf" }),
    draw: arg(z.enum(["any", "accepted"]).optional(), { description: "With --simulate, accepted draws another command where the machine refuses one, so a run holds only commands it takes (default any)" }),
    outSequence: arg(z.string().optional(), { description: "Write each counterexample as a Mermaid sequence diagram to this file (several: the machine name goes before the extension)" }),
    maxSteps: arg(z.coerce.number().int().positive().optional(), { description: "With --out-sequence, the most steps of a counterexample to draw (default 60)" }),
    mutate: arg(z.boolean().default(false), { description: "With --engine chisel, also change each guard of the machine one at a time and report the changes no invariant, transition or contract rejects (gap), apart from those that change nothing reachable (equivalent) and those a limit left undecided; a gap fails the run" }),
    strict: arg(z.boolean().default(false), { description: "With --mutate, fail if no changes were tried or any were omitted or undetermined" }),
    accepted: arg(z.string().optional(), { description: "With --mutate, a JSON file of the gaps that are fine as they are: an object from a change's description (as printed after `mutant gap:`) to the reason it is fine, which must not be empty. An accepted gap is still printed, marked accepted, and no longer fails the run; an entry that is no gap now is printed too" }),
    stateSpace: arg(z.boolean().default(false), { description: "With --engine chisel, also break the states reached down by field: the values each took, how many times it multiplies the states, and the fields no rule reads, with a line of advice for each field that can be left out" }),
    slice: arg(z.boolean().default(false), { description: "With --engine chisel, know a state by the fields the checked laws can come to depend on only and leave the rest out of the search; where the code cannot be read to prove a field irrelevant (or the machine has requires, terminal, liveness, columns, symmetry or interleavings) every field is kept and the reason is printed" }),
    counterexamples: arg(z.enum(["first", "each-law", "each-state"]).optional(), { description: "With --engine chisel, go on after a violation and print the shortest run that breaks each law (each-law) or that reaches each state breaking one (each-state); --out-itf and --out-sequence still write the first (default first)" }),
    maxCounterexamples: arg(z.coerce.number().int().positive().optional(), { description: "With --counterexamples each-law or each-state, how many to list before the search stops (default 100)" }),
    noFaults: arg(z.boolean().default(false), { description: "With --engine chisel, run each command only with every effect succeeding and the process alive; held then says nothing of a run where an effect fails" }),
    only: arg(z.array(z.string()).default([]), { description: "Check only the invariant, transition, reach goal or liveness property with this name (repeatable; not with --except)" }),
    except: arg(z.array(z.string()).default([]), { description: "Check every invariant, transition, reach goal and liveness property but the one with this name (repeatable; not with --only)" }),
  }),
  run: async args => {
    if (args.only.length > 0 && args.except.length > 0) throw new UsageError("--only and --except cannot be used together");
    if (args.engine === "tla" && args.maxStates !== undefined) {
      throw new Error("--max-states cannot be used with --engine tla");
    }
    if (args.engine === "tla" && args.maxDepth !== undefined) {
      throw new Error("--max-depth is not used with --engine tla");
    }
    if (args.mbt && (args.outItf === undefined || args.engine === "tla")) {
      throw new Error("--mbt is only used with --out-itf on the chisel engine (a TLC trace is written with the mbt variables already)");
    }
    if (args.engine !== "tla" && args.validationLimit !== undefined) {
      throw new Error("--validation-limit is only used with --engine tla");
    }
    const simulating = args.simulate || (args.seed !== undefined && args.sampleStarts === undefined);
    if (args.sampleStarts !== undefined && (args.simulate || args.engine !== "chisel" || args.mutate)) throw new Error(`--sample-starts is only used with --engine chisel, without ${args.simulate ? "--simulate" : args.mutate ? "--mutate" : "--engine tla"}`);
    if ((args.maxMemory !== undefined || args.fingerprint) && (simulating || args.engine !== "chisel")) throw new Error(`--max-memory and --fingerprint are only used with --engine chisel, without ${simulating ? "--simulate" : "--engine tla"}`);
    if (args.jobs > 1 && (simulating || args.engine !== "chisel" || args.mutate)) throw new Error(`--jobs is only used with --engine chisel, without ${simulating ? "--simulate" : args.mutate ? "--mutate" : "--engine tla"}`);
    if (args.stateSpace && (simulating || args.engine !== "chisel" || args.sampleStarts !== undefined || args.jobs > 1)) throw new Error(`--state-space is only used with --engine chisel, without ${simulating ? "--simulate" : args.sampleStarts !== undefined ? "--sample-starts" : args.jobs > 1 ? "--jobs" : "--engine tla"}`);
    if (args.slice && (simulating || args.engine !== "chisel" || args.jobs > 1 || args.stateSpace)) throw new Error(`--slice is only used with --engine chisel, without ${simulating ? "--simulate" : args.jobs > 1 ? "--jobs" : args.stateSpace ? "--state-space" : "--engine tla"}`);
    if (args.strict && !args.mutate) throw new Error("--strict is only used with --mutate");
    const collecting = args.counterexamples !== undefined && args.counterexamples !== "first";
    if ((args.counterexamples !== undefined || args.noFaults) && (simulating || args.engine !== "chisel")) throw new Error(`--counterexamples and --no-faults are only used with --engine chisel, without ${simulating ? "--simulate" : "--engine tla"}`);
    if (args.maxCounterexamples !== undefined && !collecting) throw new Error("--max-counterexamples is only used with --counterexamples each-law or each-state");
    if (args.accepted !== undefined && !args.mutate) throw new Error("--accepted is only used with --mutate");
    if (args.mutate && (simulating || args.engine !== "chisel")) throw new Error(`--mutate is only used with --engine chisel, without ${simulating ? "--simulate" : "--engine tla"}`);
    if (!simulating && (args.runs !== undefined || args.steps !== undefined)) throw new Error(args.sampleStarts !== undefined ? "--runs and --steps are not used with --sample-starts" : "--runs and --steps are only used with --simulate or --seed");
    if (!simulating && (args.traces !== undefined || args.draw !== undefined)) throw new Error("--traces and --draw are only used with --simulate or --seed");
    if (simulating && args.maxStates !== undefined) throw new Error("--max-states is not used with --simulate");
    if (simulating && args.engine !== "chisel") throw new Error("--simulate and --seed are only used with --engine chisel");
    const loaded = selectedProperties(await loadSpecifications(args.file, args.name), args.only, args.except), read = args.engine === "tla" || args.mutate ? await asTerms(args.file, loaded) : loaded.map((declaration): Read => ({ declaration }));
    const machines = read.map(item => item.declaration);
    const assumedOf = (name: string) => { const assumed = read.find(item => item.declaration.name === name)?.readAssumes; return assumed === undefined ? {} : { readAssumes: assumed }; };
    if (collecting && machines.some(declaration => declaration.interleavings !== undefined)) throw new Error("--counterexamples each-law and each-state are not supported for specifications declaring interleavings");
    if (args.accepted !== undefined && machines.length > 1) throw new Error("--accepted applies to one machine; select it with --name");
    const live = machines.find(declaration => declaration.liveness.length > 0);
    if (live && (simulating || args.engine === "tla")) throw new Error(`${simulating ? "--simulate" : "--engine tla"} does not check the liveness of ${live.name}; use model-check with --engine chisel`);
    // A counterexample is drawn from `steps`, so one whose steps are the reads and writes of an interleaving is refused rather than drawn as commands it is not.
    const writeSequences = async (reports: readonly { readonly name: string; readonly counterexample?: unknown }[]) => {
      if (args.outSequence === undefined) return;
      const drawn: { name: string; text: string }[] = [];
      for (const report of reports) {
        if (!report.counterexample) continue;
        // The report of an interleaving is named after its machine, and a machine may itself be named so, so the declarations decide.
        if (!machines.some(item => item.name === report.name) && machines.some(item => item.interleavings !== undefined && `${item.name} (interleavings)` === report.name)) throw new Error(`--out-sequence: ${report.name} has steps that are a read or a write of one command, not whole commands, so they are not drawn and nothing was written`);
        const diagram = diagramTrace(report.counterexample as never, { name: report.name, ...args.maxSteps === undefined ? {} : { maxSteps: args.maxSteps } });
        if (diagram.status === "refused") throw new Error(`--out-sequence: ${report.name}: ${diagram.reason}; nothing was written`);
        drawn.push({ name: report.name, text: diagram.text });
      }
      if (drawn.length === 0) throw new Error(`--out-sequence: no machine has a counterexample to draw (--engine tla keeps its trace as TLC wrote it), so nothing was written`);
      const extension = extname(args.outSequence);
      for (const [index, { name, text }] of drawn.entries()) {
        await writeFile(drawn.length === 1 ? args.outSequence : `${args.outSequence.slice(0, args.outSequence.length - extension.length)}.${index}.${name.replace(/[^\w.-]+/g, "_")}${extension}`, text);
      }
    };
    const writeItf = async (traces: readonly WrittenTrace[]) => {
      if (args.outItf === undefined) return;
      const interleaved = args.mbt ? traces.find(item => item.name.endsWith(" (interleavings)")) : undefined;
      if (interleaved !== undefined) throw new Error(`--mbt: ${interleaved.name} has steps that are a read or a write of one command, not whole commands, so mbt::actionTaken cannot name them and nothing was written`);
      const extension = extname(args.outItf);
      const documents = traces.map(({ name, trace, schema, held }, index) => ({
        file: traces.length === 1 ? args.outItf! : `${args.outItf!.slice(0, args.outItf!.length - extension.length)}.${index}.${name.replace(/[^\w.-]+/g, "_")}${extension}`,
        text: `${JSON.stringify(toItf(trace, { source: name, status: held ? "ok" : "violation", ...(schema === undefined ? {} : { schema }), ...(args.mbt ? { mbt: { command: machines.find(item => item.name === name || `${item.name} (interleavings)` === name)!.machine.command as AnySchema } } : {}) }), null, 2)}\n`,
      }));
      for (const { file, text } of documents) await writeFile(file, text);
    };
    if (simulating) {
      const interleaved = machines.find(declaration => declaration.interleavings !== undefined);
      if (interleaved) throw new Error(`--simulate does not check the interleavings of ${interleaved.name}; use model-check without it`);
      const reports = machines.map(declaration => ({ name: declaration.name, ...simulateMachine(declaration, {
        ...(args.seed === undefined ? {} : { seed: args.seed }), ...(args.runs === undefined ? {} : { runs: args.runs }),
        ...(args.steps === undefined ? {} : { steps: args.steps }), ...(args.maxCommands === undefined ? {} : { maxCommands: args.maxCommands }),
        ...(args.domainLimit === undefined ? {} : { domainLimit: args.domainLimit }),
        ...(args.traces === undefined ? {} : { traces: args.traces }), ...(args.draw === undefined ? {} : { draw: args.draw }) }) }));
      await writeItf(reports.flatMap((report, index): WrittenTrace[] => {
        const written = { name: report.name, schema: machines[index]!.machine.state as AnySchema };
        return [...report.counterexample === undefined ? [] : [{ ...written, trace: report.counterexample as ItfTraceLike }],
          ...(report.traces ?? []).map(trace => ({ ...written, trace: trace as ItfTraceLike, held: true }))];
      }));
      await writeSequences(reports);
      if (args.json) console.log(JSON.stringify(reports, jsonReplacer, 2));
      else for (const report of reports) {
        console.log(`${report.name}: ${report.status} (${report.runs} runs, ${report.steps} steps)`);
        console.log(`  ${report.reason}`);
        if (report.tried) {
          console.log("  the commands are more than can be listed, so these were tried:");
          for (const [command, { accepted, refused }] of Object.entries(report.tried.commands)) console.log(`    ${command}: taken ${accepted} times, changed nothing ${refused} times`);
          for (const [path, { distinct, least, greatest }] of Object.entries(report.tried.values)) console.log(`    ${path}: ${distinct} different values${least === undefined ? "" : `, ${least} to ${greatest}`}`);
          for (const [path, length] of Object.entries(report.tried.longest)) console.log(`    ${path}: at most ${length} held`);
        }
        if (report.shrunk) console.log(`  shrunk from ${report.shrunk.from} to ${report.shrunk.to} commands${report.shrunk.exhausted ? " (stopped at the replay limit, so a shorter trace may exist)" : ""}`);
        if (report.counterexample) {
          console.log(`  ${JSON.stringify(report.counterexample, jsonReplacer)}`);
          printNotes(report.counterexample);
        }
        for (const reached of report.reached ?? []) {
          console.log(`  reach ${reached.name}: ${reached.status}${reached.trace ? ` ${JSON.stringify(reached.trace.commands, jsonReplacer)}` : ""} (entered in ${reached.observedIn} of ${report.runs} runs)`);
          printNotes(reached, "    ");
        }
        console.log(`  ${report.reproduce}`);
      }
      throw new Error("A machine has a counterexample or an undetermined result");
    }
    const options = {
      ...(args.maxStates === undefined ? {} : { maxStates: args.maxStates }),
      ...(args.maxDepth === undefined ? {} : { maxDepth: args.maxDepth }),
      ...(args.maxCommands === undefined ? {} : { maxCommands: args.maxCommands }),
      ...(args.domainLimit === undefined ? {} : { domainLimit: args.domainLimit }),
      ...(args.mutate ? { mutate: true } : {}),
      ...(args.accepted === undefined ? {} : { accepted: acceptedFrom(args.accepted) }),
      ...(args.maxMemory === undefined ? {} : { maxMemory: Math.ceil(args.maxMemory * 1024 * 1024) }),
      ...(args.fingerprint ? { fingerprint: true } : {}),
      ...(args.stateSpace ? { stateSpace: true } : {}),
      ...(args.slice ? { slice: true } : {}),
      ...(args.sampleStarts === undefined ? {} : { sampleStarts: args.sampleStarts, ...args.seed === undefined ? {} : { seed: args.seed } }),
      ...(collecting ? { counterexamples: args.counterexamples === "each-law" ? "each law" as const : "each state" as const } : {}),
      ...(args.maxCounterexamples === undefined ? {} : { maxCounterexamples: args.maxCounterexamples }),
      ...(args.noFaults ? { faults: false } : {}),
    };
    const incomplete: string[] = [];
    const checkOne = async (declaration: MachineSpecification<unknown, unknown>) => {
      if (args.engine === "chisel") {
        const lanes = args.jobs > 1 ? groupLanes({ file: args.file, name: declaration.name, only: args.only, except: args.except, options }) : undefined;
        const checked = lanes === undefined ? checkMachine(declaration, options)
          : await checkMachineParallel(declaration, { ...options, jobs: args.jobs }, lanes.run).finally(() => lanes.close());
        if (args.strict && checked.status === "held") {
          const unknown = checked.mutants?.filter(item => item.status === "undetermined").length ?? 0;
          const omitted = checked.mutantsOmitted ?? 0;
          if (!checked.mutants?.length || unknown || omitted) {
            incomplete.push(`${declaration.name} (${checked.mutants?.length ?? 0} tried, ${unknown} undetermined, ${omitted} omitted)`);
          }
        }
        const interleavingOptions = declaration.interleavings === undefined ? undefined : {
          ...declaration.interleavings, ...(args.noFaults ? { faults: false as const } : {}),
          ...(args.maxStates === undefined ? {} : { maxStates: args.maxStates }),
          ...(args.maxCommands === undefined ? {} : { maxCommands: args.maxCommands }),
        };
        return [{ name: declaration.name, ...assumedOf(declaration.name), ...checked },
          ...(interleavingOptions === undefined ? [] : [{ name: `${declaration.name} (interleavings)`,
            ...checkInterleavings({ ...declaration, events: [] }, interleavingOptions), ...(interleavingOptions.faults === false ? { faults: false as const } : {}),
            ...(declaration.events === undefined ? {} : { eventLawsNotRead: declaration.events.map(law => law.name) }) }])];
      }
      const { module: _module, ...report } = await checkMachineTla(declaration,
        { ...(args.domainLimit === undefined ? {} : { domainLimit: args.domainLimit }),
          ...(args.maxCommands === undefined ? {} : { maxCommands: args.maxCommands }),
          ...(args.validationLimit === undefined ? {} : { validationLimit: args.validationLimit }) });
      return [{ name: declaration.name, ...assumedOf(declaration.name), ...report },
        ...(declaration.interleavings === undefined ? [] : [await (async () => {
          const { module: _interleaved, ...interleaved } = await checkInterleavingsTla(declaration, { ...declaration.interleavings!, ...(args.domainLimit === undefined ? {} : { domainLimit: args.domainLimit }), ...(args.maxCommands === undefined ? {} : { maxCommands: args.maxCommands }), ...(args.validationLimit === undefined ? {} : { validationLimit: args.validationLimit }) });
          return { name: `${declaration.name} (interleavings)`, ...interleaved };
        })()])];
    };
    // One machine at a time with --jobs, so that the threads at work are the number the flag names.
    const reports = args.jobs > 1 ? await machines.reduce<Promise<Awaited<ReturnType<typeof checkOne>>[]>>(async (done, declaration) => [...await done, await checkOne(declaration)], Promise.resolve([])).then(list => list.flat())
      : (await Promise.all(machines.map(checkOne))).flat();
    if (args.outItf !== undefined) {
      const broken: WrittenTrace[] = [];
      for (const report of reports) {
        if ("counterexample" in report && report.counterexample) broken.push({ name: report.name, trace: report.counterexample as ItfTraceLike, schema: machines.find(item => item.name === report.name || `${item.name} (interleavings)` === report.name)?.machine.state as AnySchema | undefined });
        else if (args.engine === "tla" && report.status === "broken") {
          const declaration = machines.find(item => item.name === report.name);
          if (!("trace" in report) || report.trace === undefined || declaration === undefined) throw new Error(`--out-itf: ${report.name} has no TLC trace to write, so nothing was written`);
          const replayed = await itfTraceOfTla(declaration, report.trace as readonly TlaTraceStep[], { ...(args.domainLimit === undefined ? {} : { domainLimit: args.domainLimit }), ...("reason" in report && report.reason ? { reason: report.reason } : {}) });
          if (replayed.status === "refused") throw new Error(`--out-itf: ${report.name}: ${replayed.reason}; nothing was written. The check found: ${("reason" in report && report.reason) || report.status}`);
          broken.push({ name: report.name, trace: replayed.trace, schema: declaration.machine.state as AnySchema });
        }
      }
      await writeItf(broken);
    }
    await writeSequences(reports);
    if (args.json) console.log(JSON.stringify(reports, jsonReplacer, 2));
    else for (const report of reports) {
      console.log(`${report.name}: ${report.status} (${report.states} states, ${"generatedStates" in report ? `${report.generatedStates} generated states` : "transitions" in report ? `${report.transitions} transitions` : "interleaved"})`);
      if ("reason" in report && report.reason) console.log(`  ${report.reason}`);
      if ("readAssumes" in report) for (const line of assumptionLines(report.readAssumes as Read["readAssumes"], " (--json lists them all)")) console.log(line);
      if ("groups" in report && report.groups) console.log(`  searched in ${(report.groups as { count: number }).count} groups of starts, the largest of ${(report.groups as { largest: number }).largest} states`);
      if ("symmetry" in report && report.symmetry) console.log(`  one state of each orbit of the ${(report.symmetry as { permutations: number }).permutations} permutations of the declared names (the declaration was checked on a sample, so held is not a proof)`);
      const slice = "slice" in report ? report.slice as SliceReport | undefined : undefined;
      if (slice) console.log(slice.reason !== undefined ? `  slice: off, every field kept (${slice.reason})` : `  slice: states told apart by ${slice.kept.join(", ")}; left out of the search: ${slice.dropped.join(", ")}`);
      for (const item of "assumes" in report ? report.assumes as readonly AssumptionReport[] ?? [] : []) {
        console.log(`  assumes ${item.field}: ${item.detailed} refines ${item.coarse}: ${item.status}${item.states === undefined ? "" : ` (${item.states} detailed states)`}${item.reason !== undefined && item.status !== "held" ? ` (${item.reason})` : ""}`);
      }
      const space = "stateSpace" in report ? report.stateSpace as StateSpaceReport | undefined : undefined;
      if (space) {
        console.log(`  state space of the ${space.states} states ${space.exhaustive ? "reached" : "reached so far (the search did not finish)"}:`);
        for (const field of space.fields) console.log(`    ${field.name}: ${field.values} value${field.values === 1 ? "" : "s"}, multiplies the states by ${Number.isInteger(field.growth) ? field.growth : field.growth.toFixed(2)}${field.constant ? ", no command writes it" : ""}, ${field.read === "read" ? `read by ${field.readBy!.join(", ")}` : field.read === "unread" ? "no rule reads it" : "whether a rule reads it cannot be told"}`);
        for (const line of space.advice) console.log(`  advice: ${line}`);
      }
      if ("fingerprint" in report && report.fingerprint) {
        const { bits, collisionBound } = report.fingerprint as { bits: number; collisionBound: number };
        console.log(`  probabilistic: states are kept as ${bits}-bit hashes, and the chance that two distinct states shared one is at most ${collisionBound.toExponential(2)}${report.status === "held" ? ", so held is not a proof" : ""}`);
      }
      if ("faults" in report && report.faults === false) console.log(`  no effect was failed and no process died (--no-faults)${report.status === "held" ? ", so held says nothing of a run where one does" : ""}`);
      if ("eventLawsNotRead" in report) console.log(`  laws of events are not read over interleavings, so this says nothing of ${(report.eventLawsNotRead as readonly string[]).join(", ")}`);
      const listed = "counterexamples" in report ? report.counterexamples as readonly LawNotes[] | undefined : undefined;
      if (listed) console.log(`  ${listed.length} counterexample${listed.length === 1 ? "" : "s"}, the shortest for ${args.counterexamples === "each-law" ? "each law broken" : "each state that breaks a law"}:`);
      for (const found of listed ?? ("counterexample" in report && report.counterexample ? [report.counterexample as LawNotes] : [])) {
        console.log(`  ${JSON.stringify(found, jsonReplacer)}`);
        printNotes(found);
      }
      for (const item of "mutants" in report ? report.mutants as readonly MutantReport<unknown, unknown>[] ?? [] : []) {
        console.log(`  mutant ${item.status}${item.accepted === undefined ? "" : " (accepted)"}: ${item.description}${item.accepted !== undefined ? ` (accepted: ${item.accepted})` : item.reason !== undefined && item.status !== "killed" ? ` (${item.reason})` : ""}`);
        if (item.status === "gap" && item.counterexample) console.log(`    ${JSON.stringify(item.counterexample.commands, jsonReplacer)}`);
      }
      if ("mutantsOmitted" in report) console.log(`  ${report.mutantsOmitted} more changes were not tried`);
      for (const change of "acceptedNotUsed" in report ? report.acceptedNotUsed as readonly string[] : []) console.log(`  accepted change is no gap now: ${change}`);
      for (const goal of goalsOf(report)) {
        console.log(`  reach ${goal.name}: ${goal.status}${goal.trace ? ` ${JSON.stringify("commands" in goal.trace ? goal.trace.commands : goal.trace, jsonReplacer)}` : ""}${"reason" in goal && typeof goal.reason === "string" ? ` (${goal.reason})` : ""}`);
        printNotes(goal, "    ");
      }
      if ("trace" in report && report.trace) console.log(`  ${JSON.stringify(report.trace)}`);
      const matrix = "matrix" in report ? report.matrix as MachineMatrix<unknown> | undefined : undefined;
      if (matrix) for (const row of matrix.rows) {
        const show = (value: unknown) => typeof value === "string" || typeof value === "bigint" ? String(value) : JSON.stringify(value, jsonReplacer);
        console.log(`  ${matrix.columns.map(column => `${column}=${show(row.state[column])}`).join(", ")}`);
        for (const cell of row.cells) console.log(`    ${JSON.stringify(cell.command, jsonReplacer)}: changes ${cell.changes}${cell.precondition === undefined ? "" : `, precondition ${cell.precondition}`}`);
      }
    }
    if (incomplete.length) throw new Error(`Incomplete mutation check for ${incomplete.join(", ")}`);
    if (reports.some(report => report.status !== "held" || ("mutants" in report && (report.mutants as readonly MutantReport<unknown, unknown>[]).some(item => item.status === "gap" && item.accepted === undefined)) || goalsOf(report).some(goal => goal.status !== "reached"))) throw new Error("A machine has a counterexample, an undetermined result or an unreached goal");
  },
});

// The accepted gaps of a JSON file: an object of reasons by the change's description.
function acceptedFrom(path: string): Record<string, string> {
  const text = readFileSync(resolve(path), "utf8");
  let parsed: unknown;
  try { parsed = JSON.parse(text); } catch (error) { throw new Error(`${path} is not valid JSON: ${error instanceof Error ? error.message : String(error)}`); }
  if (typeof parsed !== "object" || parsed === null || Array.isArray(parsed) || Object.values(parsed).some(reason => typeof reason !== "string")) {
    throw new Error(`${path} must be a JSON object from a change's description to the reason it is accepted`);
  }
  return parsed as Record<string, string>;
}

const tlaCommand = defineCommand({
  name: "tla",
  description: "Generate a TLA+ module and its configuration from an executable machine definition",
  args: z.object({
    file: fileArg,
    name: arg(z.string().optional(), { description: "The machine to translate" }),
    outputDir: arg(z.string().optional(), { description: "Directory to save the generated .tla and .cfg" }),
    force: arg(z.boolean().default(false), { description: "Replace existing .tla and .cfg files" }),
    domainLimit: arg(z.coerce.number().int().positive().optional(), { description: "Limit on the states and commands enumerated" }),
    maxCommands: arg(z.coerce.number().int().positive().optional(), { description: "Limit on the follow-up commands run (default 1000)" }),
    timeout: arg(z.coerce.number().int().positive().default(30000), { description: "Time limit in milliseconds" }),
  }),
  run: async args => {
    const declarations = await loadSpecifications(args.file, args.name);
    if (declarations.length !== 1) throw new Error("Cannot choose a single machine. Name one with --name");
    const [{ declaration, readAssumes }] = await asTerms(args.file, declarations) as readonly [Read];
    for (const line of assumptionLines(readAssumes, "")) console.error(line.slice(2));
    const module = toTla(declaration, {
      ...(args.domainLimit === undefined ? {} : { domainLimit: args.domainLimit }),
      ...(args.maxCommands === undefined ? {} : { maxCommands: args.maxCommands }),
    });
    if (args.outputDir === undefined) console.log(JSON.stringify(module, undefined, 2));
    else {
      await writeTlaPair(args.outputDir, module.name, module.source, module.config, args.force);
      console.log(`Generated ${module.name}.tla and ${module.name}.cfg`);
    }
  },
});

async function writeTlaPair(directory: string, name: string, source: string, config: string, force: boolean): Promise<void> {
  await mkdir(directory, { recursive: true });
  const staging = await mkdtemp(resolve(directory, ".chisel-tla-"));
  const files = [
    { filename: `${name}.tla`, contents: `${source}\n` },
    { filename: `${name}.cfg`, contents: `${config}\n` },
  ];
  const published: { destination: string; backup: string; existed: boolean }[] = [];
  try {
    await Promise.all(files.map(file => writeFile(resolve(staging, file.filename), file.contents, { flag: "wx" })));
    if (force) {
      for (const file of files) {
        const destination = resolve(directory, file.filename);
        try { await stat(destination); await copyFile(destination, resolve(staging, `${file.filename}.backup`)); }
        catch (error) { if ((error as NodeJS.ErrnoException).code !== "ENOENT") throw error; }
      }
    }
    for (const file of files) {
      const destination = resolve(directory, file.filename);
      const staged = resolve(staging, file.filename);
      const backup = resolve(staging, `${file.filename}.backup`);
      if (force) await rename(staged, destination);
      else await link(staged, destination); // EEXIST keeps both previous files intact.
      let existed = false;
      try { await stat(backup); existed = true; }
      catch (error) { if ((error as NodeJS.ErrnoException).code !== "ENOENT") throw error; }
      published.push({ destination, backup, existed });
    }
  } catch (error) {
    for (const file of published.reverse()) {
      if (file.existed) await copyFile(file.backup, file.destination);
      else await rm(file.destination, { force: true });
    }
    throw error;
  } finally {
    await rm(staging, { recursive: true, force: true });
  }
}

const proveMachineCommand = defineCommand({
  name: "prove-machine",
  description: "Statically prove that the initial condition and the transitions inductively preserve the invariants",
  args: z.object({
    file: fileArg,
    name: arg(z.string().optional(), { description: "The machine to prove" }),
    json: arg(z.boolean().default(false), { description: "Print the proof obligations as JSON" }),
    timeout: arg(z.coerce.number().int().positive().default(30000), { description: "Time limit in milliseconds for the proof" }),
    backend: arg(z.enum(["auto", "tla", "lean", "smt"]).default("auto"), { description: "Proof backend (auto: finite Manyan, configured Z3, then Lean; smt: native Z3; tla is an alias for auto)" }),
    lean: arg(z.string().optional(), { description: "The lean executable for universal proofs (default: $CHISEL_LEAN, else lean on the path)" }),
    z3: arg(z.string().optional(), { description: "The Z3 executable for SMT proofs (default: $CHISEL_Z3, PATH, or managed download on Linux/macOS)" }),
  }),
  run: async args => {
    const declarations = await asTerms(args.file, await loadSpecifications(args.file, args.name));
    // Lean runs one declaration at a time, so the backend's own limit on parallel `lean` processes holds for the whole file.
    const prove = async ({ declaration, readAssumes }: Read) => ({
      name: declaration.name, ...readAssumes === undefined ? {} : { readAssumes }, ...(args.backend === "lean" ? await proveMachine(declaration, { backend: "lean", timeoutMs: args.timeout, ...(args.lean === undefined ? {} : { lean: args.lean }) }) : await proveMachine(declaration, { backend: args.backend, timeoutMs: args.timeout, ...(args.lean === undefined ? {} : { lean: args.lean }), ...(args.z3 === undefined ? {} : { z3: args.z3 }) })),
    });
    const reports = await declarations.reduce<Promise<Awaited<ReturnType<typeof prove>>[]>>(async (done, declaration) => [...await done, await prove(declaration)], Promise.resolve([]));
    if (args.json) console.log(JSON.stringify(reports, jsonReplacer, 2));
    else for (const report of reports) {
      console.log(`${report.name}: ${report.status}`);
      if ("reason" in report && report.reason) console.log(`  ${report.reason}`);
      if ("counterexample" in report) console.log(`  counterexample: ${JSON.stringify({ start: report.counterexample.start, commands: report.counterexample.commands }, jsonReplacer)}`);
      if ("induction" in report && report.induction) console.log(`  counterexample to induction: state ${JSON.stringify(report.induction.state, jsonReplacer)}, command ${JSON.stringify(report.induction.command, jsonReplacer)} → ${JSON.stringify(report.induction.next, jsonReplacer)} breaks ${report.induction.invariant} (${report.induction.reached === false ? "state not reached" : "state not known to be reached"}); ${report.induction.reason}`);
      for (const line of assumptionLines(report.readAssumes, " (--json lists them all)")) console.log(line);
      for (const obligation of report.obligations) console.log(`  ${obligation.name}: ${obligation.status}${obligation.reason ? ` — ${obligation.reason}` : ""}`);
    }
    if (reports.some(report => report.status !== "proved")) throw new Error("Some machine could not be proved");
  },
});

const runMachineCommand = defineCommand({
  name: "run-machine",
  description: "Apply a command to a machine and print the next state and every transition as JSON",
  args: z.object({
    file: fileArg,
    name: arg(z.string().optional(), { description: "The machine to run" }),
    state: arg(z.string({ error: "Missing required option --state" }), { description: "The current state (JSON)" }),
    command: arg(z.string({ error: "Missing required option --command" }), { description: "The command (JSON)" }),
    maxCommands: arg(z.coerce.number().int().positive().optional(), { description: "Limit on the follow-up commands run (default 1000)" }),
    fail: arg(z.string().optional(), { description: "Effects to fail, comma-separated" }),
    dieAfter: arg(z.coerce.number().int().min(0).optional(), { description: "Kill the process of a command with effects after this many effects (0 kills it before the first effect)" }),
    timeout: arg(z.coerce.number().int().positive().default(30000), { description: "Time limit in milliseconds, including loading the module and running" }),
  }),
  run: async args => {
    const machines = await loadMachines(args.file, args.name);
    if (machines.length !== 1) throw new Error("Cannot choose a single machine. Name one with --name");
    const declaration = machines[0]!;
    let state: unknown, command: unknown;
    try { state = JSON.parse(args.state); command = JSON.parse(args.command); }
    catch { throw new Error("--state and --command must be valid JSON"); }
    const decodedState = decode(declaration.state, state);
    const decodedCommand = decode(declaration.command, command);
    if (!decodedState.success || !decodedCommand.success) {
      throw new Error([...(!decodedState.success ? decodedState.issues : []), ...(!decodedCommand.success ? decodedCommand.issues : [])]
        .map(issue => `${issue.path}: ${issue.message}`).join("\n"));
    }
    const failing = new Set((args.fail ?? "").split(",").map(name => name.trim()).filter(Boolean));
    const result = runMachine(declaration, decodedState.value, decodedCommand.value,
      { ...(args.maxCommands === undefined ? {} : { maxCommands: args.maxCommands }), fails: effect => failing.has(effect.name),
        ...(args.dieAfter === undefined ? {} : { dies: point => point.completed === args.dieAfter }) });
    console.log(JSON.stringify(encodeExecution(declaration, result), undefined, 2));
  },
});

// A file that exports no machine of a kind is no failure for repl, which takes either; any other error (a syntax error, a failing import) is the user's to see.
function missingExport(error: unknown): never[] {
  if (error instanceof Error && / exports no machine(?: specification)?$/.test(error.message)) return [];
  throw error;
}

const trustCommand = defineCommand({
  name: "trust",
  description: "Print exported verification evidence and fail on new assumptions relative to a baseline",
  args: z.object({
    file: fileArg,
    baseline: arg(z.string().optional(), { description: "JSON from a reviewed trust run" }),
  }),
  run: async args => {
    const module = await tsImport(pathToFileURL(resolve(args.file)).href, import.meta.url);
    const evidence = module.evidence as EvidenceReport | undefined;
    if (evidence?.kind !== "verification-evidence" || !Array.isArray(evidence.checks) || !evidence.checks.length) {
      throw new Error("Export evidence from verificationEvidence(...)");
    }
    const diff = compareTrust(evidence, args.baseline === undefined ? evidence : JSON.parse(readFileSync(args.baseline, "utf8")));
    console.log(JSON.stringify(args.baseline === undefined ? evidence : { ...evidence, ...diff }, null, 2));
    if (diff.added.length) throw new Error("New or changed assumptions need review");
  },
});

const replCommand = defineCommand({
  name: "repl",
  description: "Keep a machine's state in a session and step it with the commands read from stdin",
  args: z.object({
    file: fileArg,
    name: arg(z.string().optional(), { description: "The machine to run" }),
    maxCommands: arg(z.coerce.number().int().positive().optional(), { description: "The limit on emitted commands run after one step (default 1000)" }),
  }),
  run: async args => {
    // A specification gives the repl its preconditions, invariants and reach goals; a machine exported without one still runs.
    const specifications = (await loadSpecifications(args.file).catch(missingExport)).filter(item => args.name === undefined || item.name === args.name || item.machine.name === args.name);
    const bare = (await loadMachines(args.file).catch(missingExport)).filter(item => (args.name === undefined || item.name === args.name) && !specifications.some(declared => declared.machine === item));
    const targets = [...specifications.map(item => ({ machine: item.machine, specification: item })), ...bare.map(item => ({ machine: item }))];
    if (targets.length === 0) throw new Error(`${args.file} exports no machine${args.name === undefined ? "" : ` named ${args.name}`}`);
    if (targets.length !== 1) throw new Error("More than one machine matches. Select one with --name");
    const { machine, specification } = targets[0] as { machine: Machine<unknown, unknown>; specification?: MachineSpecification<unknown, unknown> };
    const failures = await runRepl({ machine, ...(specification === undefined ? {} : { specification }), ...(args.maxCommands === undefined ? {} : { maxCommands: args.maxCommands }) },
      createInterface({ input: process.stdin }), text => console.log(text), text => console.error(text));
    if (failures > 0) throw new Error(`${failures} command(s) of the session failed`);
  },
});

function jsonReplacer(_key: string, value: unknown): unknown {
  // JSON.stringify would turn a counterexample with a different write set into +0.
  // All supported Node versions have rawJSON, ahead of the ES2024 typings.
  if (Object.is(value, -0)) return (JSON as JSON & { rawJSON(text: string): unknown }).rawJSON("-0");
  return typeof value === "bigint" ? String(value) : value;
}

export const cli = defineCommand({
  name: "chisel",
  description: "A toolkit for growing an executable business specification step by step",
  subCommands: {
    check: checkCommand,
    contract: contractCommand,
    diff: diffCommand,
    generate: generateCommand,
    run: runCommand,
    verify: verifyCommand,
    equivalent: equivalentCommand,
    doc: docCommand,
    docs: docsCommand,
    "model-check": modelCheckCommand,
    explain: explainCommand,
    diagram: diagramCommand,
    tla: tlaCommand,
    "prove-machine": proveMachineCommand,
    "run-machine": runMachineCommand,
    trust: trustCommand,
    repl: replCommand,
  },
});

async function loadMachines(file: string, name?: string): Promise<readonly Machine<unknown, unknown>[]> {
  const module = (await tsImport(pathToFileURL(resolve(file)).href, import.meta.url)) as Readonly<Record<string, unknown>>;
  const declarations = [...new Set(Object.values(module).filter(isMachine))];
  if (declarations.length === 0) throw new Error(`${file} exports no machine`);
  if (name === undefined) return declarations;
  const selected = declarations.filter(declaration => declaration.name === name);
  if (selected.length === 0) throw new Error(`No machine ${name}. Available machines: ${declarations.map(item => item.name).join(", ")}`);
  return selected;
}

const printNotes = (notes: LawNotes, indent = "  ") => {
  if (notes.description !== undefined) console.log(`${indent}description: ${notes.description}`);
  if (notes.authority !== undefined) console.log(`${indent}authority: ${notes.authority}`);
  if (notes.limits !== undefined) console.log(`${indent}limits: ${notes.limits}`);
};
const goalsOf = (report: object): readonly (LawNotes & { readonly name: string; readonly status: string; readonly trace?: { readonly commands: readonly unknown[] } | readonly unknown[] })[] => "reached" in report ? report.reached as NonNullable<MachineReport<unknown, unknown>["reached"]> : [];

// Thrown for a command line that is wrong only once the file is read; the entry points answer it with exit code 2, as politty does for a flag it refuses.
class UsageError extends Error {
  override name = "UsageError";
}

// Invariant and transition names are unique within a machine, so one name picks one property. A machine that holds none of the
// --only names is left out, since it would otherwise be reported held having checked nothing.
function selectedProperties(machines: readonly MachineSpecification<unknown, unknown>[], only: readonly string[], except: readonly string[]): readonly MachineSpecification<unknown, unknown>[] {
  const requested = [...only, ...except];
  if (requested.length === 0) return machines;
  const namesOf = (machine: MachineSpecification<unknown, unknown>) => [...machine.invariants, ...machine.transitions, ...machine.events ?? [], ...machine.reaches, ...machine.liveness].map(item => item.name);
  const known = [...new Set(machines.flatMap(namesOf))];
  const unknown = requested.filter(name => !known.includes(name));
  if (unknown.length > 0) throw new UsageError(`Unknown property ${unknown.join(", ")}. Known invariants, transitions, event laws, reach goals and liveness properties: ${known.join(", ")}`);
  const kept = (item: { readonly name: string }) => only.length > 0 ? only.includes(item.name) : !except.includes(item.name);
  return machines.filter(machine => only.length === 0 || namesOf(machine).some(name => only.includes(name)))
    .map(machine => ({ ...machine, invariants: machine.invariants.filter(kept), transitions: machine.transitions.filter(kept), events: (machine.events ?? []).filter(kept), reaches: machine.reaches.filter(kept), liveness: machine.liveness.filter(kept) }));
}

async function loadSpecifications(file: string, name?: string): Promise<readonly MachineSpecification<unknown, unknown>[]> {
  const module = (await tsImport(pathToFileURL(resolve(file)).href, import.meta.url)) as Readonly<Record<string, unknown>>;
  const declarations = [...new Set(Object.values(module).filter(isMachineSpecification))];
  if (declarations.length === 0) throw new Error(`${file} exports no machine specification`);
  const duplicate = declarations.find((declaration, index) => declarations.findIndex(other => other.name === declaration.name) !== index);
  if (duplicate) throw new Error(`machine specification ${duplicate.name} is declared more than once. Tell them apart with the name of specifyMachine`);
  if (name === undefined) return declarations;
  const selected = declarations.filter(declaration => declaration.name === name);
  if (selected.length === 0) throw new Error(`No machine ${name}. Available machines: ${declarations.map(item => item.name).join(", ")}`);
  return selected;
}

// For a command that reads the machine rather than runs it: one written with functions of values is read as terms first (`terms` in `lift.ts`), with what the reading assumes.
type Read = { readonly declaration: MachineSpecification<unknown, unknown>; readonly readAssumes?: readonly { readonly in: string; readonly condition: string }[] };
async function asTerms(file: string, declarations: readonly MachineSpecification<unknown, unknown>[]): Promise<readonly Read[]> {
  if (!declarations.some(isPlain)) return declarations.map(declaration => ({ declaration }));
  const read = await (await import("./plain-file.js")).readFile(file);
  return declarations.map(declaration => {
    if (!isPlain(declaration)) return { declaration };
    const { specification, assumes } = read(declaration);
    return { declaration: specification, readAssumes: assumes.map(item => ({ in: item.in, condition: item.condition })) };
  });
}
const SHOWN_ASSUMPTIONS = 10, SHOWN_CONDITION = 300;
function assumptionLines(assumes: Read["readAssumes"], rest: string): readonly string[] {
  if (assumes === undefined || assumes.length === 0) return [];
  return ["  read from its functions, which throw an error where one of these fails:",
    ...assumes.slice(0, SHOWN_ASSUMPTIONS).map(item => `    ${item.in}: ${item.condition.length > SHOWN_CONDITION ? `${item.condition.slice(0, SHOWN_CONDITION)}…` : item.condition}`),
    ...assumes.length > SHOWN_ASSUMPTIONS ? [`    and ${assumes.length - SHOWN_ASSUMPTIONS} more${rest}`] : []];
}

async function loadTargets(file: string, behavior?: string, includeImplementations = false): Promise<readonly LoadedTarget[]> {
  const url = pathToFileURL(resolve(file)).href;
  const module = (await tsImport(url, import.meta.url)) as Readonly<
    Record<string, unknown>
  >;
  const exportedImplementations = Object.values(module).filter((value): value is AnyImplementation =>
    typeof value === "object" && value !== null && "kind" in value && value.kind === "implementation" &&
    "behavior" in value && isBehavior(value.behavior),
  );
  const exportedBehaviors = new Map<AnyBehavior, string>();
  for (const [name, value] of Object.entries(module)) {
    if (isBehavior(value)) {
      exportedBehaviors.set(value, name);
    }
  }

  if (includeImplementations) {
    for (const implementation of exportedImplementations) {
      if (!exportedBehaviors.has(implementation.behavior)) {
        exportedBehaviors.set(implementation.behavior, toIdentifier(implementation.behavior.name));
      }
    }
  }

  const targets: LoadedTarget[] = [];
  const referenced = new Set<AnyBehavior>();
  for (const value of Object.values(module)) {
    if (!isSpecification(value)) {
      continue;
    }
    const definition = value.examples.behavior;
    referenced.add(definition);
    targets.push({
      behaviorBinding:
        exportedBehaviors.get(definition) ?? toIdentifier(definition.name),
      specification: value,
      synthesized: false,
    });
  }

  const bareRows = new Map<AnyBehavior, ExampleSet<AnyBehavior>[]>();
  for (const value of Object.values(module)) {
    if (!isExampleSet(value)) continue;
    bareRows.set(value.behavior, [...(bareRows.get(value.behavior) ?? []), value]);
    if (!exportedBehaviors.has(value.behavior)) exportedBehaviors.set(value.behavior, toIdentifier(value.behavior.name));
  }

  for (const [definition, binding] of exportedBehaviors) {
    if (referenced.has(definition)) {
      continue;
    }
    const exportedSets = [...new Set(bareRows.get(definition) ?? [])];
    targets.push({
      behaviorBinding: binding,
      specification: spec(definition.name, {
        examples: exportedSets.length === 0 ? examples(definition, {}) : { ...exportedSets[0]!, rows: exportedSets.flatMap(set => set.rows) },
      }),
      synthesized: true,
    });
  }

  if (targets.length === 0) {
    throw new Error(`${file} exports no behavior or specification`);
  }
  const loaded = targets.map(target => ({
    ...target,
    implementations: [...new Set([
      ...(target.specification.implementation === undefined ? [] : [target.specification.implementation]),
      ...exportedImplementations.filter(implementation => implementation.behavior === target.specification.examples.behavior),
    ])],
  }));
  if (behavior !== undefined) {
    const selected = loaded.filter(target => target.specification.examples.behavior.name === behavior);
    if (selected.length === 0) {
      const names = [...new Set(targets.map(target => target.specification.examples.behavior.name))];
      throw new Error(`No behavior ${behavior}. Available behaviors: ${names.join(", ")}`);
    }
    return selected;
  }
  return loaded;
}

function isExampleSet(value: unknown): value is ExampleSet<AnyBehavior> {
  return typeof value === "object" && value !== null && (value as Readonly<Record<string, unknown>>).kind === "example-set" && isBehavior((value as Readonly<Record<string, unknown>>).behavior);
}

function formatReport(report: AdequacyReport): string {
  const implementation = report.implementation === "present" ? "present" : "absent";
  const lines = [
    `${report.specification} (${report.behavior})`,
    formatCoverage("input variants", report.input),
    formatCoverage("result variants", report.result),
    formatCoverage("effect variants", report.effects),
    ...formatPartitions(report.partitions),
    ...formatBorders(report.borders),
    ...formatPairs(report.pairs),
    ...report.measures.pairs.obligations.filter(pair => pair.status !== "met" && pair.status !== "no row owed").map(pair => `    ${pair.status === "gap" || pair.status === "answer owed" ? "!" : "?"} ${pair.positions.join(" × ")}: ${pair.classes.join(" × ")} (${pair.status})${pair.reason === undefined ? "" : ` — ${pair.reason}`}`),
    ...countedPairs(report.measures.pairs.obligations),
    ...report.measures.pairs.notRead.map(reason => `    ? pairs not measured: ${reason}`),
    ...(report.measures.pairs.groups ?? []).map(item => item.status === "read" ? `    pair groups ${item.case}: ${item.fields.map(group => group.join(" × ")).join(" | ")} (fields of different groups are not combined)` : `    ? pair groups ${item.case}: body not read, every position is combined`),
    ...formatEvidence("evidence (input)", report.evidence.input, ["specified", "executed", "verified"]),
    ...formatEvidence("evidence (result)", report.evidence.result, ["specified", "observed", "verified"]),
    ...formatEvidence("evidence (effects)", report.evidence.effects, ["specified", "observed", "verified"]),
    `  implementation       ${implementation}`,
    `  arms                 ${formatMeasure(report.measures.arms, report.toBeChangedFirst)}`,
    ...formatArms(report.measures.arms),
    `  ways                 ${formatMeasure(report.measures.rules, report.toBeChangedFirst)}`,
    ...formatRules(report.measures.rules),
    `  comparisons          ${
      report.measures.comparisons.status === "complete"
        ? "all read (complete)"
        : `partial; comparisons not read: ${report.measures.comparisons.notRead.join(", ")}`
    }`,
    ...formatEnsures(report.ensures),
    `  constructions        ${report.measures.constructions.status}`,
    ...report.measures.constructions.decisions.map(proof => `    ${proof.decision}: ${proof.status} — ${proof.reason}`),
    ...report.measuredPastLimit.map(past => `  ↻ measured to the end with --to-the-end: ${past.decision} has ${past.ways} ways, past the limit of ${past.limit}`),
    ...formatWalks(report.walks),
    ...formatStops(report.stops),
  ];

  for (const row of report.unanswered) {
    lines.push(`  ! unanswered example: ${row.name} — ${row.reason}`);
  }
  for (const pending of report.pendingDecisions) {
    lines.push(`  ! implementation pending: ${pending.variant} — ${pending.reason}`);
  }
  for (const gap of report.controlGaps) {
    lines.push(`  ! control undecided: ${gap.effect} — ${gap.reason}`);
  }
  for (const item of report.incompleteness) {
    if (item.kind === "disregards not checked") {
      lines.push(`  ! row whose disregards were not checked: ${item.subject} — ${item.reason}`);
    } else if (item.kind === "out of room") {
      lines.push(`  ? row whose answer had no room to be written (OutOfRoom): ${item.subject} — ${item.reason}`);
    } else if (!report.failures.some(failure => failure.name === item.subject)) {
      lines.push(`  ! row that could not run: ${item.subject} — ${item.reason}`);
    }
  }
  for (const issue of report.modelIssues) {
    lines.push(`  ! model error: ${issue}`);
  }
  for (const issue of report.fakeIssues) {
    lines.push(`  ! fake error: ${issue}`);
  }
  for (const warning of report.fakeWarnings) {
    lines.push(`  ! fake disagrees with a recorded example (warning): ${warning}`);
  }
  for (const failure of report.failures) {
    lines.push(`  ✗ ${failure.name}: ${failure.message}`);
  }

  if (report.skipped !== undefined) {
    lines.push(`  skipped stages (--level light): ${report.skipped.join(", ")}`);
  }
  lines.push(`adequacy: ${verdictLabels[report.verdict]}`);
  return lines.join("\n");
}

const verdictLabels: Readonly<Record<Verdict, string>> = {
  satisfied: "satisfied",
  not_satisfied: "not satisfied",
  undetermined: "undetermined",
};

function formatPartitions(partitions: readonly PartitionCoverage[]): string[] {
  const lines: string[] = [];
  const divided = partitions.flatMap(partition =>
    partition.kind === "divided" ? [partition] : [],
  );
  if (divided.length > 0) {
    lines.push("  classes");
    for (const partition of divided) {
      const total = partition.covered.length + partition.missing.length;
      const missing =
        partition.missing.length === 0 ? "" : `; missing ${partition.missing.join(", ")}`;
      const excluded =
        partition.excluded.length === 0
          ? ""
          : `; excluded ${partition.excluded.join(", ")}`;
      lines.push(
        `    ${padDisplay(partition.path, 19)} ${partition.covered.length}/${total}${missing}${excluded}`,
      );
    }
  }
  const undivided = partitions.filter(partition => partition.kind === "not-derivable");
  if (undivided.length > 0) {
    lines.push(
      `  ${padDisplay("not derivable", 21)} ${undivided.map(partition => partition.path).join(", ")}`,
    );
  }
  return lines;
}

const pointStatusLabels: Readonly<Record<BorderCoverage["points"][number]["status"], string>> = {
  met: "met",
  gap: "! gap",
  excluded: "excluded",
  "not named": "not named",
  "no point": "no point",
  "no row owed": "no row owed",
  undecided: "undecided",
};

function besideLabel(beside: Beside): string {
  switch (beside.status) {
    case "told":
      return "told";
    case "not told":
      return `! no row tells it from ${beside.another}${beside.input === undefined ? "" : `: write a row at ${beside.input}`}`;
    case "undecided":
      return `undecided: ${beside.reason}`;
  }
}

function formatBorders(borders: readonly BorderCoverage[]): string[] {
  if (borders.length === 0) {
    return [];
  }
  return [
    "  borders",
    ...borders.flatMap(border => [
      `    ${padDisplay(border.path, 19)} ${border.rule}`,
      ...border.points.map(
        point =>
          `      ${point.role.padEnd(3)} ${padDisplay(point.relation, 20)} ${pointStatusLabels[point.status]}`,
      ),
      ...(border.beside === undefined ? [] : [`      ${padDisplay("line beside", 24)} ${besideLabel(border.beside)}`]),
    ]),
  ];
}

function formatPairs(pairs: AdequacyReport["pairs"]): string[] {
  if (pairs.length === 0) {
    return [];
  }
  const counts = pairs.map(
    pair => `${pair.positions[0]} × ${pair.positions[1]} ${pair.reached}/${pair.total}`,
  );
  return [`  ${padDisplay("pairs", 21)} ${counts.join(", ")}`];
}

function formatEvidence<Grade extends string>(
  label: string,
  evidence: readonly ({ readonly case: string } & Readonly<Record<Grade, boolean>>)[],
  grades: readonly Grade[],
): string[] {
  if (evidence.length === 0) {
    return [];
  }
  const cases = evidence.map(item => {
    const reached = grades.filter(grade => item[grade]);
    return `${item.case}: ${reached.length === 0 ? "none" : reached.join(", ")}`;
  });
  return [`  ${padDisplay(label, 21)} ${cases.join(", ")}`];
}

function padDisplay(value: string, width: number): string {
  const displayWidth = [...value].reduce(
    (sum, char) => sum + (/[\u3000-\u30ff\u4e00-\u9fff\uff00-\uffef]/u.test(char) ? 2 : 1),
    0,
  );
  return value + " ".repeat(Math.max(width - displayWidth, 0));
}

const armStatusLabels: Readonly<Record<"met" | "gap" | "answer owed", string>> = {
  met: "met",
  gap: "! gap",
  "answer owed": "! answer owed",
};

const countedLabels: Readonly<Record<"no row owed" | "undecided", string>> = {
  "no row owed": "no row owed",
  undecided: "undecided",
};

// A pair no row is owed is counted under its reason, as an arm or a way is.
function countedPairs(obligations: AdequacyReport["measures"]["pairs"]["obligations"]): string[] {
  const counted = new Map<string, number>();
  for (const pair of obligations) {
    if (pair.status !== "no row owed") continue;
    const key = `${countedLabels["no row owed"]}: ${pair.reason ?? ""}`;
    counted.set(key, (counted.get(key) ?? 0) + 1);
  }
  return [...counted].map(([key, count]) => `    ${key} — ${count}`);
}

function formatLines<T extends { readonly status: CoverageStatus; readonly reason?: string }>(
  items: readonly T[],
  describe: (item: T) => string,
): string[] {
  const lines: string[] = [];
  const counted = new Map<string, number>();
  for (const item of items) {
    if (item.status === "no row owed" || item.status === "undecided") {
      const key = `${countedLabels[item.status]}: ${item.reason ?? ""}`;
      counted.set(key, (counted.get(key) ?? 0) + 1);
    } else {
      lines.push(`    ${describe(item)} ${armStatusLabels[item.status]}`);
    }
  }
  for (const [key, count] of counted) {
    lines.push(`    ${key} — ${count}`);
  }
  return lines;
}

function formatArms(measure: Measure): string[] {
  if (measure.status === "unavailable") {
    return [];
  }
  return formatLines(measure.arms, arm => `${arm.decision}: guard ${arm.guard} ${arm.arm.padEnd(5)}`);
}

function formatRules(measure: RulesMeasure): string[] {
  if (measure.status === "unavailable") {
    return [];
  }
  return formatLines(measure.rules, rule => `${rule.decision}: ${rule.way}`);
}

const classificationLabels: Readonly<Record<EnsuresClassification, string>> = {
  derivable: "derivable",
  "exact match": "exact match",
  "always holds": "always holds",
  "never holds": "never holds",
  "runtime only": "runtime only",
};

function formatEnsures(ensures: EnsuresReport): string[] {
  if (ensures.rules.length === 0) {
    return [];
  }
  return [
    "  ensures",
    ...ensures.rules.map(
      rule =>
        `    ${rule.clause}: ${rule.conjunct} — ${classificationLabels[rule.classification]}`,
    ),
    ...(ensures.unstated.length === 0
      ? []
      : [`    results not stated: ${ensures.unstated.join(", ")}`]),
  ];
}

function formatMeasure(measure: Measure | RulesMeasure, changes: readonly ModelChange[] = []): string {
  const toChange = new Set(changes.map(change => change.decision));
  const named = (ids: readonly string[]) => ids.map(id => (toChange.has(id) ? `${id} (to be changed first)` : id)).join(", ");
  switch (measure.status) {
    case "complete":
      return "measured (complete)";
    case "partial":
      return `partial; decisions not read: ${named(measure.notRead)}`;
    case "unavailable":
      if (measure.reason === "not applicable") return "not applicable";
      return measure.notRead.every(id => toChange.has(id))
        ? `not measured, to be changed first: ${named(measure.notRead)}`
        : `not measured; decisions not read: ${named(measure.notRead)}`;
  }
}

function formatStops(stops: AdequacyReport["stops"]): string[] {
  const shown = stops.filter(stop => stop.status !== "never stops");
  if (shown.length === 0) return [];
  const count = (status: string) => stops.filter(stop => stop.status === status).length;
  return [
    `  stops                may stop ${count("may stop")}   not resolved ${count("not resolved")}`,
    ...shown.map(stop => stop.status === "may stop"
      ? `    ! the run may stop: ${stop.decision}: ${stop.at} — input ${formatTypeScriptValue(stop.input)}${stop.with === undefined ? "" : `, with ${formatTypeScriptValue(stop.with)}`}${stop.keeping === undefined ? "" : `. ${stop.keeping}`}`
      : `    ? stop unresolved: ${stop.decision}: ${stop.at} — ${stop.reason}`),
  ];
}

function formatWalks(walks: AdequacyReport["walks"]): string[] {
  if (walks.length === 0) return [];
  const told = walks.filter(walk => walk.status === "told" || walk.status === "no row owed").length;
  return [
    `  fold rewrites        ${told}/${walks.length}`,
    ...walks.filter(walk => walk.status === "not told" || walk.status === "undecided").map(walk =>
      walk.status === "not told"
        ? `    ! ${describeWalk(walk)}${walk.reason === undefined ? "" : ` — ${walk.reason}`}`
        : `    ? ${walk.decision}: cannot decide whether the rewrite of ${walk.walk} (${walk.rewrite}) was told apart${walk.reason === undefined ? "" : ` — ${walk.reason}`}`),
  ];
}

// What to change in the model, printed before the measurement starts.
function formatChanges(changes: readonly ModelChange[]): string {
  return [
    "Before measuring:",
    ...changes.map(change => `  ↻ ${change.message}`),
    "  What is said here does not change with the measurement. Change the model without waiting for it, then measure.",
  ].join("\n");
}

function formatCoverage(
  label: string,
  coverage: AdequacyReport["input"],
): string {
  const missing =
    coverage.missing.length === 0 ? "" : `; missing ${coverage.missing.join(", ")}`;
  const excluded =
    coverage.excluded.length === 0 ? "" : `; excluded ${coverage.excluded.join(", ")}`;
  return `  ${label.padEnd(19)} ${coverage.covered.length}/${coverage.total}${missing}${excluded}`;
}

function formatGeneratedExamples(
  target: LoadedTarget,
  generated: readonly GeneratedExample[],
): string {
  const binding = target.behaviorBinding;
  if (generated.length === 0) {
    return `${binding}: no input variant is uncovered`;
  }

  const suggested = generated.filter(row => row.suggested === true).length;
  const header = suggested === 0 ? "" : `// ${generated.length - suggested} rows owed, ${suggested} suggested rows (nothing owed)\n`;
  const rows = header + generated.map(row => `${formatGeneratedExample(row)},\n`).join("");
  if (!target.synthesized) {
    return target.specification.implementation === undefined
      ? `${rows.trimEnd()}\n\n${formatImplementationScaffold(target)}`
      : rows.trimEnd();
  }

  return [
    `export const ${binding}Examples = c.examples(${binding}, {\n${rows}});`,
    "",
    formatImplementationScaffold(target),
    "",
    `export const ${binding}Specification = c.spec(${JSON.stringify(target.specification.name)}, {`,
    `  examples: ${binding}Examples,`,
    `  implementation: ${binding}Implementation,`,
    "});",
  ].join("\n");
}

function formatImplementationScaffold(target: LoadedTarget): string {
  const definition = target.specification.examples.behavior;
  const entries = (tags: readonly string[], what: string) =>
    tags.map(tag => `    ${formatKey(tag)}: c.todo(${JSON.stringify(`${what} for ${tag} is yet to be decided`)}),`);
  const controls = definition.effects.variantTags;
  return [
    `export const ${target.behaviorBinding}Implementation = c.implement(${target.behaviorBinding}, {`,
    ...(definition.input.discriminant === SINGLE_INPUT
      ? ['  model: c.todo("the model is yet to be decided"),']
      : ["  cases: {", ...entries(definition.input.variantTags, "decision"), "  },"]),
    ...(controls.length === 0 ? [] : ["  controls: {", ...entries(controls, "control"), "  },"]),
    "});",
  ].join("\n");
}

function formatGeneratedExample(generated: GeneratedExample): string {
  const given = indent(formatTypeScriptValue(generated.given), 4);
  const written =
    generated.with === undefined
      ? ""
      : `\n    with: ${indent(formatTypeScriptValue(generated.with), 4).trimStart()},`;
  return `  ${JSON.stringify(generated.name)}: {\n    given: ${given.trimStart()},${written}\n    expect: c.todo(${JSON.stringify(generated.reason)}),\n  }`;
}

function indent(value: string, spaces: number): string {
  const prefix = " ".repeat(spaces);
  return value
    .split("\n")
    .map((line, index) => (index === 0 ? line : `${prefix}${line}`))
    .join("\n");
}

function toIdentifier(value: string): string {
  const words = value.split(/[^A-Za-z0-9_$]+/).filter(Boolean);
  const [first = "behavior", ...rest] = words;
  return [first, ...rest.map(word => word[0]?.toUpperCase() + word.slice(1))].join("");
}

function isRunAsScript(): boolean {
  if (process.argv[1] === undefined) {
    return false;
  }
  try {
    return import.meta.url === pathToFileURL(realpathSync(process.argv[1])).href;
  } catch {
    return false;
  }
}

if (!isMainThread && workerData?.chisel === true) {
  const result = await executeCommand(cli, workerData.argv, { captureLogs: true });
  parentPort!.postMessage({ exitCode: result.error?.name === "UsageError" ? 2 : result.exitCode, logs: result.logs.entries.map(entry => ({ stream: entry.stream, message: entry.message })), ...(result.error ? { error: result.error.message } : {}) });
} else if (!isMainThread && workerData?.chiselGroup !== undefined) {
  const { file, name, only, except, options } = workerData.chiselGroup as GroupJob;
  // The specification is loaded once, on the first group, and every group this thread is sent is searched against it.
  const loaded = loadSpecifications(file, name).then(all => selectedProperties(all, only, except).find(item => item.name === name));
  parentPort!.on("message", async (message: { index: number }) => {
    try {
      const declaration = await loaded;
      parentPort!.postMessage({ summary: declaration === undefined ? null : checkMachineGroup(declaration, message.index, options) ?? null });
    } catch (error) {
      parentPort!.postMessage({ error: error instanceof Error ? error.message : String(error) });
    }
  });
} else if (isRunAsScript() && process.argv[2] === "repl") {
  // A session reads stdin for as long as the user types, so it runs here and not in a worker that a timeout ends.
  const result = await executeCommand(cli, process.argv.slice(2));
  if (result.error) console.error(`Error: ${result.error.message}`);
  process.exitCode = result.error?.name === "UsageError" ? 2 : result.exitCode;
} else if (isRunAsScript()) {
  const argv = process.argv.slice(2);
  const at = argv.indexOf("--timeout");
  const assigned = argv.find(arg => arg.startsWith("--timeout="));
  // `equivalent` waits for Lean, so its default is the one its --timeout declares.
  const fallback = argv[0] === "equivalent" ? 120000 : 30000;
  const timeout = Number(assigned?.slice("--timeout=".length) ?? (at >= 0 ? argv[at + 1] : fallback));
  const result = await runIsolated(argv, Number.isSafeInteger(timeout) && timeout > 0 ? timeout : fallback, { early: line => console.log(line) });
  for (const entry of result.logs) (entry.stream === "stderr" ? console.error : console.log)(entry.message);
  if (result.error) console.error(`Error: ${result.error}${argv.includes("--to-the-end") && result.error.startsWith("Execution exceeded") ? ". --to-the-end was cut by --timeout: the measurement is undetermined, never satisfied; raise --timeout to measure on" : ""}`);
  process.exitCode = result.exitCode;
}

interface GroupJob { readonly file: string; readonly name: string; readonly only: readonly string[]; readonly except: readonly string[]; readonly options: Parameters<typeof checkMachine>[1] }

// Worker threads that search the groups of one machine, each loading the specification once (a specification holds functions, which cannot be sent) and
// then searching every group it is handed; there are as many as groups are being searched at once, never more than `--jobs`.
function groupLanes(job: GroupJob): { run(index: number): Promise<GroupSummary | undefined>; close(): void } {
  const entry = new URL(import.meta.url.endsWith(".ts") ? "./cli.ts" : "./cli.js", import.meta.url).href;
  const all: Worker[] = [];
  const free: Worker[] = [];
  const spawn = () => {
    const worker = new Worker(`const { workerData } = require("node:worker_threads");
      import("tsx/esm/api").then(({ tsImport }) => tsImport(workerData.entry, workerData.entry));`, {
      eval: true, workerData: { entry, chiselGroup: job }, resourceLimits: { maxOldGenerationSizeMb: 256 },
    });
    all.push(worker);
    return worker;
  };
  return {
    run: index => new Promise((done, fail) => {
      const worker = free.pop() ?? spawn();
      const finish = () => { worker.off("message", onMessage); worker.off("error", onError); worker.off("exit", onExit); };
      const onMessage = (message: { summary?: GroupSummary | null; error?: string }) => {
        finish();
        free.push(worker);
        if (message.error !== undefined) fail(new Error(message.error)); else done(message.summary ?? undefined);
      };
      const onError = (error: Error) => { finish(); fail(error); };
      const onExit = (code: number) => { finish(); fail(new Error(`A worker searching group ${index} of ${job.name} exited without a result (${code})`)); };
      worker.on("message", onMessage);
      worker.on("error", onError);
      worker.on("exit", onExit);
      worker.postMessage({ index });
    }),
    close: () => { for (const worker of all) void worker.terminate(); },
  };
}

// In the worker, each phase is posted to the parent, which says it on stderr
// once the run has gone on a while; run in process, nothing is said.
function postProgress(phase: string): void {
  if (!isMainThread && workerData?.chisel === true) parentPort!.postMessage({ kind: "progress", message: phase });
}

function feasibilityOptions(args: {
  readonly feasibilityCombinations?: number | undefined;
  readonly feasibilityWays?: number | undefined;
}): { readonly combinations?: number; readonly ways?: number } {
  return {
    ...(args.feasibilityCombinations === undefined ? {} : { combinations: args.feasibilityCombinations }),
    ...(args.feasibilityWays === undefined ? {} : { ways: args.feasibilityWays }),
  };
}
