export class SpecificationError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "SpecificationError";
  }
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
