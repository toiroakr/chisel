// The temporal kinds a machine proof carries as one whole number, shared by the Lean and the TLA+ proof backends: an instant and a time of day
// as nanoseconds, a JavaScript Date as milliseconds. A date and a date-time are not carried: Temporal keeps the calendar they were written in
// (`2020-01-01[u-ca=hebrew]` parses as is, and `deepEqual` tells it from the ISO date), which a number of the timeline would lose, so a
// machine state differing only in calendar would collapse to one state and a transition property skipped as unchanged would be unchecked.
import { TIMELINE_RANGE } from "./temporal.js";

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
  const tag = typeof value === "object" && value !== null ? Object.prototype.toString.call(value) : "";
  if (tag === "[object Temporal.Instant]") return { kind: "instant", units: (value as { epochNanoseconds: bigint }).epochNanoseconds };
  if (tag === "[object Temporal.PlainTime]") {
    const time = value as Record<"hour" | "minute" | "second" | "millisecond" | "microsecond" | "nanosecond", number>;
    const units = ((BigInt(time.hour) * 60n + BigInt(time.minute)) * 60n + BigInt(time.second)) * 1_000_000_000n + BigInt(time.millisecond) * 1_000_000n + BigInt(time.microsecond) * 1_000n + BigInt(time.nanosecond);
    return { kind: "time", units };
  }
  return undefined;
}

// How many units of the carried kind one unit of a `plus`/`minus` is: only an instant moves by clock units, and a time of day wraps at midnight.
export const instantUnit: Readonly<Record<string, bigint>> = { hours: 3_600_000_000_000n, minutes: 60_000_000_000n, seconds: 1_000_000_000n, milliseconds: 1_000_000n };
