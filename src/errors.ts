export class SpecificationError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "SpecificationError";
  }
}

// Report a clear argument error when a function receives a different kind of Chisel value.
export function taking(name: string, kinds: readonly string[], expected: string, value: unknown): void {
  const kind = (value as { readonly kind?: unknown } | null | undefined)?.kind;
  if (typeof kind === "string" && kinds.includes(kind)) return;
  const given = typeof kind === "string" ? `${/^[aeiou]/.test(kind) ? "an" : "a"} ${kind.replaceAll("-", " ")}` : value === null ? "null" : typeof value === "object" ? "another object" : typeof value;
  throw new SpecificationError(`${name} takes ${expected}, not ${given}`);
}

export function formatIssues(prefix: string, issues: readonly { readonly path: string; readonly message: string }[]): string {
  return `${prefix}: ${issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`;
}

export class TodoDecision extends SpecificationError {
  constructor(
    readonly behavior: string,
    readonly variant: string,
    readonly reason: string,
  ) {
    super(`The decision for ${variant} of ${behavior} is still todo: ${reason}`);
    this.name = "TodoDecision";
  }
}

export function todo(reason = "not decided yet"): { readonly kind: "todo"; readonly reason: string; readonly refuse: (behavior: string, variant: string) => TodoDecision } {
  return { kind: "todo", reason, refuse: (behavior, variant) => new TodoDecision(behavior, variant, reason) };
}

export class InvalidInputError extends SpecificationError {
  constructor(readonly issues: readonly { readonly path: string; readonly message: string }[]) {
    super(formatIssues("Invalid input", issues));
    this.name = "InvalidInputError";
  }
}
