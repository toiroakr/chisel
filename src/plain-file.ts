// A file whose machines are written with functions of values (`plain.ts`), loaded once more so that each function carries its source, which `terms` reads.
// What loads it is Vite, as in a Vitest run with the plugin of `source.ts`: a command runs in no such run, so it brings the plugin itself.
import { dirname, relative, resolve } from "node:path";
import { SpecificationError } from "./behavior.js";
import { isMachineSpecification, sourceMutants } from "./machine-check.js";
import type { MachineSpecification } from "./machine-check.js";
import type { Assumption } from "./lift.js";

export interface ReadMachine { readonly specification: MachineSpecification<unknown, unknown>; readonly assumes: readonly Assumption[] }

// The laws the command was asked for (`--only`, `--except`), both as the specification holds them and as they were written: one left out is not read, so it need not be one that can be.
function askedFor(found: MachineSpecification<unknown, unknown>, asked: MachineSpecification<unknown, unknown>): MachineSpecification<unknown, unknown> {
  const WRITTEN = Symbol.for("chisel.written"), written = { ...(found as unknown as Record<symbol, Record<string, unknown>>)[WRITTEN] }, kept: Record<string, unknown> = {};
  for (const kind of ["invariants", "transitions", "events", "reaches", "liveness"] as const) {
    const names = new Set((asked[kind] ?? []).map(law => law.name)), of = written[kind];
    if (found[kind] !== undefined) kept[kind] = found[kind].filter(law => names.has(law.name));
    if (Array.isArray(of)) written[kind] = of.filter((law: { readonly name: string }) => names.has(law.name));
    else if (typeof of === "object" && of !== null) written[kind] = Object.fromEntries(Object.entries(of).filter(([name]) => names.has(name)));
  }
  return Object.defineProperty({ ...found, ...kept }, WRITTEN, { value: written });
}

export async function readFile(file: string): Promise<(asked: MachineSpecification<unknown, unknown>) => ReadMachine> {
  const tools = async () => {
    try { return await Promise.all([import("vite"), import("./source.js"), import("./lift.js")]); } catch (error) {
      if ((error as { code?: string }).code !== "ERR_MODULE_NOT_FOUND" || !/'vite'/.test((error as Error).message)) throw error;
      throw new SpecificationError("This command reads the source of a machine written with @toiroakr/chisel/plain with Vite, which is not installed: npm install --save-dev vite@8");
    }
  };
  const [{ runnerImport }, { source }, { mutants, terms }] = await tools();
  const path = resolve(file);
  const { module } = await runnerImport<Readonly<Record<string, unknown>>>(path, {
    root: dirname(path), configFile: false, envFile: false, logLevel: "error", resolve: { tsconfigPaths: true }, plugins: [source({ include: [/./] })],
  });
  return asked => {
    const { name } = asked, declared = Object.values(module).find((value): value is MachineSpecification<unknown, unknown> => isMachineSpecification(value) && value.name === name);
    if (declared === undefined) throw new SpecificationError(`${file} exports no machine specification named ${name} when its source is read`);
    const found = askedFor(declared, asked), read = terms(found);
    sourceMutants.set(read.specification.machine.update as object, function* () {
      // Two mistakes on one line may read alike, and an accepted one is known by what it reads.
      const said = new Map<string, number>();
      for (const { description, specification, assumes } of mutants(found)) {
        const written = relative(process.cwd(), description), times = (said.get(written) ?? 0) + 1;
        said.set(written, times);
        yield { description: times === 1 ? written : `${written} (${times})`, machine: specification.machine, assumes };
      }
    });
    return read;
  };
}
