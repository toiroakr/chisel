import { expect, it } from "vitest";
import { deepEqual } from "../src/equal.js";
import { Rational } from "../src/exact.js";
import { fast } from "../src/fast.js";
import { installFastPaths } from "../src/machine-fast.js";

it("compares a state holding a Rational by its two parts", () => {
  installFastPaths();
  const state = (numerator: bigint, denominator = 1n) => ({ lines: [{ amount: new Rational(numerator, denominator) }] });
  expect(fast.same!(state(1n, 2n), state(2n, 4n))).toBe(true);
  expect(fast.same!(state(1n, 2n), state(1n, 3n))).toBe(false);
  expect(fast.same!(state(1n), state(2n))).toBe(false);
  const copied = { lines: [{ amount: { numerator: 1n, denominator: 1n } }] };
  expect(fast.same!(state(1n), copied)).toBe(false);
  expect(deepEqual(state(1n), copied)).toBe(false);
});

it("leaves a class of the same name that holds more to the general path", () => {
  installFastPaths();
  class Money { constructor(readonly numerator: bigint, readonly denominator: bigint, readonly currency: unknown) { Object.freeze(this); } comparedTo() { return 0; } }
  Object.defineProperty(Money, "name", { value: "Rational" });
  expect(deepEqual({ price: new Money(1n, 1n, "JPY") }, { price: new Money(1n, 1n, "USD") })).toBe(false);
  const shared = new Money(1n, 1n, { changed: 0 });
  expect(fast.same!({ price: shared }, { price: shared })).toBe(false);
});
