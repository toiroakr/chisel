import { Decimal } from "decimal.js";
import { registerDecimal } from "./exact.js";

registerDecimal(Decimal);

export { Decimal };
