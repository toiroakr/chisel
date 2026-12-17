// A behavior whose input is one object is held as a sum of one case, so that every analysis reads it as it reads a case of a sum. This discriminant marks it: a value of it carries no discriminant, and one that has none is accepted.
export const SINGLE_INPUT = "#input";
export const SINGLE_CASE = "input";
// Only the wrapper a behavior makes carries this, so a sum written with the discriminant by hand is refused rather than read as a single input.
export const SINGLE_MARK = Symbol.for("chisel.single-input");
export const singleTable = <T>(input: T) => ({ [SINGLE_CASE]: input, [SINGLE_MARK]: true as const });
export const reserved = (discriminant: string, table: object): boolean => discriminant === SINGLE_INPUT && !(SINGLE_MARK in table);

export const isSingleInput = (discriminant: string): boolean => discriminant === SINGLE_INPUT;

// The value of a case: the fields themselves for the one case of a single input, else the fields with the discriminant naming the case.
export const taggedFields = (discriminant: string, tag: string, fields: object): object =>
  discriminant === SINGLE_INPUT ? fields : { [discriminant]: tag, ...fields };
