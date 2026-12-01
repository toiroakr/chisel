import { registerKind } from "../lean/rule.js";

const TAGS = new Set(["Instant", "PlainDate", "PlainTime", "PlainDateTime", "PlainYearMonth", "ZonedDateTime", "Duration"].map(name => `Temporal.${name}`));
type Moment = { readonly [Symbol.toStringTag]: string; readonly constructor: { compare(left: unknown, right: unknown): number }; equals(other: unknown): boolean };

const tagOf = (value: unknown): unknown => typeof value === "object" && value !== null ? (value as Moment)[Symbol.toStringTag] : undefined;
const alike = (left: unknown, right: unknown): boolean => TAGS.has(tagOf(left) as string) && tagOf(left) === tagOf(right);

registerKind({
  name: "temporal",
  is: value => TAGS.has(tagOf(value) as string),
  order: (left, right) => {
    if (!alike(left, right)) throw new TypeError(`Cannot order ${String(tagOf(left))} against ${String(tagOf(right))}`);
    return (left as Moment).constructor.compare(left, right);
  },
  same: (left, right) => alike(left, right) && (left as Moment).equals(right),
});
