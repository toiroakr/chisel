// The temporal kinds a machine proof carries as one whole number, shared by the Lean and the TLA+ proof backends: an instant and a time of day
// as nanoseconds, a JavaScript Date as milliseconds. A date and a date-time are not carried: Temporal keeps the calendar they were written in
// (`2020-01-01[u-ca=hebrew]` parses as is, and `deepEqual` tells it from the ISO date), which a number of the timeline would lose, so a
// machine state differing only in calendar would collapse to one state and a transition property skipped as unchanged would be unchecked.
import { fixedLength, nanosecondOfDay, temporalKindOf, TIMELINE_RANGE } from "./temporal.js";

export type CarriedTemporal = "instant" | "time" | "jsDate";

export const CARRIED: ReadonlySet<string> = new Set<CarriedTemporal>(["instant", "time", "jsDate"]);

export const carriedRange: Readonly<Record<CarriedTemporal, readonly [bigint, bigint]>> = {
  instant: [TIMELINE_RANGE.instant.low.numerator, TIMELINE_RANGE.instant.high.numerator],
  time: [0n, 86_399_999_999_999n],
  jsDate: [-8_640_000_000_000_000n, 8_640_000_000_000_000n],
};

export const refusedCalendar = (kind: string): string =>
  `${kind} (Temporal keeps the calendar a ${kind === "date" ? "date" : "date-time"} was written in, which a number of the timeline would lose; an instant, a time and a JavaScript Date are carried)`;

// What a value of a carried kind is as a whole number, or undefined where the value is none of them.
export function carriedUnits(value: unknown): { readonly kind: CarriedTemporal; readonly units: bigint } | undefined {
  if (value instanceof Date) return Number.isNaN(value.getTime()) ? undefined : { kind: "jsDate", units: BigInt(value.getTime()) };
  const kind = temporalKindOf(value);
  if (kind === "instant") return { kind, units: (value as { epochNanoseconds: bigint }).epochNanoseconds };
  if (kind === "time") return { kind, units: nanosecondOfDay(value as never) };
  return undefined;
}

// How many nanoseconds one unit of a `plus`/`minus` of an instant is: only the clock units, since a time of day wraps at midnight.
const CLOCK = ["hours", "minutes", "seconds", "milliseconds"];
export const instantUnit = (unit: string): bigint | undefined => CLOCK.includes(unit) ? fixedLength(unit)?.numerator : undefined;
