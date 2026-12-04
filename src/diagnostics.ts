// The table of the diagnostic codes the CLI prints, behind `chisel doc`. It is imported by the CLI only, so the runtime entries
// (src/index.ts and the profiles) never carry it. The CLI writes every diagnostic line through `diagnosticLine`, and
// test/diagnostics.test.ts fails when a `CHISELnnn` code appears in src/ without an entry here, or an entry is never printed.

export interface Diagnostic {
  readonly code: string;
  readonly title: string;
  readonly command: string;
  readonly meaning: string;
  readonly example: string;
  readonly fix: string;
}

const entries = [
  {
    code: "CHISEL001",
    title: "A construction guarantee is not proved",
    command: "verify",
    meaning:
      "`chisel verify` could not prove one decision of an implementation: its status after the code is `refuted` (an input was found that breaks a construction or an invariant; the counterexample is in the reason) or `undetermined` (nothing was found, but nothing was proved either, for example because the decision is an opaque callback or a search limit was reached). Both fail the command with exit code 1, and an undetermined decision is never reported as verified.",
    example: [
      "export const implementation = c.implement(invoice, {",
      "  cases: {",
      "    request: c.action(\"issue\", { run: input => ({ result: { type: \"invoice\", amount: input.amount }, effects: [] }) }),",
      "  },",
      "});",
      "// chisel verify ./invoice.spec.ts",
      "// ./invoice.spec.ts: error CHISEL001: invoice/issue: undetermined: Use model() to make all constructions and decisions inspectable",
    ].join("\n"),
    fix:
      "For `undetermined: Use model() ...`, write the case with `model(id, builder)` so that chisel can read its expression. For `refuted`, change the model or the invariant so that the counterexample in the reason is refused or answered correctly. For a search limit, raise `--candidates` or `--ways`, or split the decision into smaller ones.",
  },
  {
    code: "CHISEL002",
    title: "Two implementations are not proved equivalent",
    command: "equivalent",
    meaning:
      "`chisel equivalent` could not prove with Lean 4 that the two exports answer alike for every input of one case they share. After the code the line says `refuted` (an input on which they answer differently, with both answers) or `undetermined` (for example no `lean` executable was found, the case is not written with `model()`, only one side has the case, or the behavior has dependencies). The command exits 1 unless every case is proved, and an undetermined case is never reported equivalent.",
    example: [
      "chisel equivalent ./maximum.ts --left original --right swapped",
      "./maximum.ts: error CHISEL002: original/swapped/request: undetermined: no lean executable was found (set options.lean or CHISEL_LEAN)",
    ].join("\n"),
    fix:
      "For a missing `lean`, install Lean 4 and pass `--lean <path>` or set `CHISEL_LEAN`. For a case not written with `model()` or one that has dependencies, rewrite it with `model()` or compare it by examples instead. For `refuted`, one of the two implementations is wrong on the printed input: fix it or accept that they differ. For a timeout, raise `--lean-timeout` or `--timeout`.",
  },
] as const satisfies readonly Diagnostic[];

export type DiagnosticCode = (typeof entries)[number]["code"];

export const diagnostics: readonly Diagnostic[] = entries;

// The one place a diagnostic line is written, in the form an editor's problem matcher reads (docs/editor-task.json).
export function diagnosticLine(code: DiagnosticCode, file: string, message: string): string {
  return `${file}: error ${code}: ${message}`;
}

export function findDiagnostic(code: string): Diagnostic | undefined {
  const wanted = code.trim().toUpperCase();
  return diagnostics.find(entry => entry.code === wanted);
}

export function searchDiagnostics(term: string): readonly Diagnostic[] {
  const needle = term.trim().toLowerCase();
  return diagnostics.filter(entry => [entry.code, entry.title, entry.command, entry.meaning, entry.fix].some(text => text.toLowerCase().includes(needle)));
}

export function formatDiagnostic(entry: Diagnostic): string {
  return [`${entry.code}: ${entry.title} (chisel ${entry.command})`, "", "Meaning", entry.meaning, "", "Example", entry.example, "", "Fix", entry.fix].join("\n");
}
