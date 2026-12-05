---
"@toiroakr/chisel": patch
---

`toItf` writes the status the run had (`status: "ok"` for a run that held, `violation` for a counterexample) and, given the state `schema`, Quint's `#map`, `{ tag, value }`, `#set` (`sets`) and `Some(...)` picks; `fromItf` reads them back (with `schema` for sums), so a trace from `quint run --mbt` replays in `replayMachine`. `chisel docs` lists at most 50 initial states and says how many it left out.
