// A behavior whose input is one object is held as a sum of one case, so that every analysis reads it as it reads a case of a sum. This discriminant marks it: a value of it carries no discriminant, and one that has none is accepted.
export const SINGLE_INPUT = "#input";
export const SINGLE_CASE = "input";

export const isSingleInput = (discriminant: string): boolean => discriminant === SINGLE_INPUT;

// The value of a case: the fields themselves for the one case of a single input, else the fields with the discriminant naming the case.
export const taggedFields = (discriminant: string, tag: string, fields: object): object =>
  discriminant === SINGLE_INPUT ? fields : { [discriminant]: tag, ...fields };
