import { Decimal } from "decimal.js";
import { registerKind } from "../lean/rule.js";

const exact = (value: unknown): Decimal => {
  if (Decimal.isDecimal(value)) return value as Decimal;
  if (typeof value === "number" || typeof value === "bigint") return new Decimal(String(value));
  throw new TypeError(`Cannot compare a Decimal with ${typeof value}`);
};

registerKind({
  name: "decimal.js",
  is: Decimal.isDecimal,
  order: (left, right) => exact(left).comparedTo(exact(right)),
  same: (left, right) => Decimal.isDecimal(left) && Decimal.isDecimal(right) && (left as Decimal).comparedTo(right as Decimal) === 0,
});
