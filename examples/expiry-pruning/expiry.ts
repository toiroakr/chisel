import * as c from "../../src/runtime.js";

export const expiryCases = {
  unset: c.object({}),
  invalid: c.object({ value: c.rawString() }),
  recorded: c.object({ expiresAt: c.jsDate() }),
};
export const Expiry = c.variants("state", expiryCases);
export type Expiry = c.Infer<typeof Expiry>;
export type ReadResult = { expiry: Expiry } | { error: unknown };

export function decodeLabel(value: string | undefined): Expiry {
  if (value === undefined || value === "") return { state: "unset" };
  const match = /^s-([0-9]{1,15})$/.exec(value);
  if (match?.[0] === value && match[1] !== undefined) {
    const instant = new Date(Number(match[1]) * 1000);
    if (Number.isFinite(instant.getTime())) return { state: "recorded", expiresAt: instant };
  }
  return { state: "invalid", value };
}

export function encodeLabel(instant: Date): string {
  const milliseconds = instant.getTime();
  if (!Number.isFinite(milliseconds) || milliseconds < 0) throw new RangeError("Expected a nonnegative valid Date");
  return `s-${Math.floor(milliseconds / 1000)}`;
}
