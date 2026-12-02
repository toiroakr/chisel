import { isRational } from "../exact.js";
import type { Rational } from "../exact.js";
import { registerKind } from "../lean/rule.js";

registerKind({
  name: "rational",
  is: isRational,
  order: (left, right) => {
    if (!isRational(left) || !isRational(right)) throw new TypeError("Cannot order a Rational with anything but a Rational");
    return (left as Rational).comparedTo(right);
  },
  same: (left, right) => isRational(left) && isRational(right) && left.comparedTo(right) === 0,
});
