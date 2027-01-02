// What the search of a machine installs (`machine-fast.ts`) to step faster: each answers as the general path next to its call does, or leaves it to that path.
// Held apart so a production run that never searches bundles none of it (`test/profiles.test.ts`).
export const fast: {
  // How many steps a template may take, where it is given more than others (`step-limit.ts`).
  steps?: (template: unknown) => number;
  held?: (rule: any) => (value: unknown) => boolean;
  compiled?: (template: unknown, options: object) => ((scope: unknown, budget: { remaining: number }) => unknown) | undefined;
  same?: (left: unknown, right: unknown) => boolean;
  equal?: (left: unknown, right: unknown) => boolean | undefined;
} = {};
