import { sharedValues } from "./tla-shared.js";

// Read the result file, not the package's pre-parsed result: JSON.parse without
// source tokens silently rounds integers outside JavaScript's safe range.
type Value = boolean | number | bigint | string | Value[] | { [key: string]: Value };
type State = Record<string, Value>;
interface CheckResult {
  status: "success" | "invariant-violation" | "error";
  distinctStates: number;
  generatedStates: number;
  violation?: { name: string; trace: { state: State; action?: string }[] };
  failure?: { message: string };
}
interface RawResult {
  states: State[];
  actions: { name: string }[];
  violated: string[];
  generated: number | null;
  distinct: number | null;
  left: number | null;
}

// Prefer the pinned native binary on supported platforms. The bundled WASM
// fallback is available for unsupported platforms and explicit comparisons.
async function execute(name: string, source: string, config: string): Promise<{ status: number; output: string; bytes: Uint8Array | undefined }> {
  const { manyanBinary, runNative } = await import("./native-manyan.js");
  const binary = await manyanBinary();
  if (binary !== undefined) return runNative(name, source, config, binary);
  const { run } = await import("@soasme/manyan");
  const result = await run(["-strict", "-result", "chisel-result.json", name + ".tla"], { files: { [name + ".tla"]: source, [name + ".cfg"]: config } });
  return { status: result.status, output: result.output, bytes: result.files["chisel-result.json"] };
}

export async function check(options: { source: string; config: string; onPrint?: (line: string) => void }): Promise<CheckResult> {
  const name = options.source.match(/^\s*-+ MODULE ([A-Za-z][A-Za-z0-9_]*) -+/m)?.[1];
  if (!name) throw new Error("Missing TLA+ module name");
  // Strict arithmetic is needed even for signed 64-bit fields: scaled
  // decimal multiplication can need wider intermediate results.
  const result = await execute(name, sharedValues(options.source), options.config);
  const bytes = result.bytes;
  const raw = bytes && JSON.parse(new TextDecoder().decode(bytes), (_key: string, value: unknown, context?: { source?: string }) => {
    if (typeof value !== "number" || Number.isSafeInteger(value)) return value;
    if (!context?.source || !/^-?\d+$/.test(context.source)) throw new Error("Non-integer in Manyan result");
    return BigInt(context.source);
  }) as RawResult | undefined;
  const count = (value: unknown) => typeof value === "number" && Number.isSafeInteger(value) && value >= 0 ? value : 0;
  const counts = { distinctStates: count(raw?.distinct), generatedStates: count(raw?.generated) };
  // The only PrintT observer Chisel emits is a graph edge, not arbitrary
  // user-provided stdout. Other diagnostics must not count as edges.
  if (options.onPrint) for (const line of result.output.split(/\r?\n/))
    if (/^<<-?\d+, <<-?\d+, "[A-Za-z]+">>, -?\d+>>$/.test(line)) options.onPrint(line);
  if (result.status === 0 && raw && raw.left === 0 && typeof raw.distinct === "number" && typeof raw.generated === "number")
    return { status: "success", ...counts };
  if (result.status === 12 && raw && raw.violated.length === 1 && raw.states.length > 0) {
    return { status: "invariant-violation", ...counts, violation: {
      name: raw.violated[0]!,
      trace: raw.states.map((state, index) => {
        const action = raw.actions[index]?.name;
        return { state, ...(action === undefined ? {} : { action }) };
      }),
    } };
  }
  return { status: "error", ...counts, failure: { message: result.output || `Manyan exited with status ${result.status}` } };
}

export function formatValue(value: Value): string {
  if (typeof value === "bigint" || typeof value === "number") return String(value);
  if (typeof value === "boolean") return value ? "TRUE" : "FALSE";
  if (typeof value === "string") return JSON.stringify(value);
  if (Array.isArray(value)) return "<<" + value.map(formatValue).join(", ") + ">>";
  if (value && typeof value === "object") {
    if ("#tla" in value && typeof value["#tla"] === "string") return value["#tla"];
    if ("#set" in value && Array.isArray(value["#set"])) return "{" + value["#set"].map(formatValue).join(", ") + "}";
    if ("#map" in value) {
      const pairs = value["#map"];
      if (!Array.isArray(pairs) || !pairs.every(pair => Array.isArray(pair) && pair.length === 2))
        throw new Error("Malformed Manyan function");
      const entries = pairs as [Value, Value][];
      if (entries.length > 0 && entries.every(([key], index) => key === index + 1))
        return "<<" + entries.map(([, item]) => formatValue(item)).join(", ") + ">>";
      return "(" + entries.map(([key, item]) => "(" + formatValue(key) + " :> " + formatValue(item) + ")").join(" @@ ") + ")";
    }
    const fields = Object.entries(value).sort(([left], [right]) => left < right ? -1 : left > right ? 1 : 0);
    return "[" + fields.map(([key, item]) => key + " |-> " + formatValue(item)).join(", ") + "]";
  }
  throw new Error("Unsupported value in Manyan result");
}
