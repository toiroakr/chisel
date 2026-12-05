import * as c from "../../src/runtime.js";
import { specifyMachine } from "../../src/verification.js";

const State = c.object({ n: c.int().min(0) });
const Command = c.variants("type", { tick: c.object({}) });

const counter = c.machine("many starts", {
  state: State,
  command: Command,
  initial: Array.from({ length: 340_000 }, (_, n) => ({ n })),
  update: state => ({ state: { n: state.n } }),
});

export const manyStarts = specifyMachine(counter, {});
