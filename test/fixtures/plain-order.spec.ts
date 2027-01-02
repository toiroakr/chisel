// A machine written with functions of values, with a loop and a value changed in place, for the commands that read a machine.
import * as c from "../../src/index.js";
import { machine, specify } from "../../src/plain.js";
import { full } from "./plain-order.helper.js";

const State = c.object({ status: c.enum(["open", "paid", "shipped"]), lines: c.array(c.enum(["a", "b"])).max(2) });
const Command = c.variants("type", { add: c.object({ line: c.enum(["a", "b"]) }), pay: c.object({}), ship: c.object({}) });
type State = c.Infer<typeof State>;

const counted = (lines: State["lines"]) => {
  const counts = { a: 0, b: 0 };
  for (const line of lines) counts[line] += 1;
  return counts;
};

export const order = specify(machine("plain-order", {
  state: State, command: Command, initial: [{ status: "open", lines: [] }],
  update: (state, command) => {
    if (command.type === "add") return state.status === "open" && !full(state.lines) && counted(state.lines)[command.line] === 0 ? { state: { ...state, lines: [...state.lines, command.line] } } : { refused: "the order takes no such line" };
    if (command.type === "pay") return state.status === "open" && state.lines.length > 0 ? { state: { ...state, status: "paid" } } : { refused: "nothing to pay" };
    return state.status === "paid" ? { state: { ...state, status: "shipped" } } : { refused: "not paid" };
  },
}), {
  invariants: { noLineTwice: state => counted(state.lines).a <= 1 && counted(state.lines).b <= 1, paidForSomething: state => state.status === "open" || state.lines.length > 0 },
  reaches: { shipped: state => state.status === "shipped" },
});
