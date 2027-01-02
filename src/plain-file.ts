// A file whose machines are written with functions of values (`plain.ts`), loaded once more so that each function carries its source, which `terms` reads.
// What loads it is Vite, as in a Vitest run with the plugin of `source.ts`: a command runs in no such run, so it brings the plugin itself.
import { dirname, relative, resolve } from "node:path";
import { SpecificationError } from "./behavior.js";
import { isMachineSpecification, sourceMutants } from "./machine-check.js";
import type { MachineSpecification } from "./machine-check.js";
import type { Assumption } from "./lift.js";

export interface ReadMachine { readonly specification: MachineSpecification<unknown, unknown>; readonly assumes: readonly Assumption[] }

export async function readFile(file: string): Promise<(name: string) => ReadMachine> {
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
  return name => {
    const found = Object.values(module).find((value): value is MachineSpecification<unknown, unknown> => isMachineSpecification(value) && value.name === name);
    if (found === undefined) throw new SpecificationError(`${file} exports no machine specification named ${name} when its source is read`);
    const read = terms(found);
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
