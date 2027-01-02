// Sums a list of the state in a loop, and throws where no command leads, which a command that reads it says it assumes.
import * as c from "../../src/index.js";
import { machine, specify } from "../../src/plain.js";

const State = c.object({ boxes: c.array(c.object({ kind: c.enum(["big", "small"]), count: c.int().min(0).max(2) })).max(2) });
const Command = c.variants("type", { put: c.object({ kind: c.enum(["big", "small"]), count: c.int().min(1).max(2) }), take: c.object({}) });

const total = (boxes: c.Infer<typeof State>["boxes"]) => {
  let sum = 0;
  for (const box of boxes) {
    if (box.count === 0) throw new Error("an empty box is kept nowhere");
    sum += box.count;
  }
  return sum;
};

export const stock = specify(machine("plain-stock", {
  state: State, command: Command, initial: [{ boxes: [] }],
  update: (state, command) => {
    if (command.type === "take") return state.boxes.length === 0 ? { refused: "nothing there" } : { state: { boxes: state.boxes.slice(1) } };
    return state.boxes.length < 2 && total(state.boxes) + command.count <= 3 ? { state: { boxes: [...state.boxes, { kind: command.kind, count: command.count }] } } : { refused: "no room" };
  },
}), {
  invariants: { atMostThree: state => total(state.boxes) <= 3 },
  reaches: { full: state => total(state.boxes) === 3 },
});
