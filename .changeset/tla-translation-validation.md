---
"@toiroakr/chisel": minor
---

Breaking (migration note): `==` and `!=` on objects, arrays and null now compare what they hold in TypeScript (`checkMachine`, `evaluateCommand`, `holds`), where two equal objects or arrays were never equal (`$eq` was false and `$ne` true). A machine with an invariant, guard or transition condition that compares two objects, two arrays or a value with null can therefore give a different result, so run `checkMachine` again on every machine that does, and read again a result that was `broken` or `held` only because two equal objects counted as different. `checkMachineTla` also reports a new status, `mismatch`, and refuses more of what TLA+ cannot take (listed below), so a machine it checked before may now be `undetermined` or `mismatch`.

Check the TLA+ translation of a machine against the TypeScript it came from, and make the two agree where they did not.

`checkMachineTla` (`chisel model-check --engine tla`) now compares the translated `Step` with `evaluateCommand` for every reachable state and every command (and the `StateDomain` and `CommandDomain` with the ones TypeScript enumerates), through a renderer of its own, before it checks the machine. A translation that disagrees is reported as `mismatch`, with the state, the command, what TypeScript gives and what the translation gives, instead of a verdict taken from it. The report carries `validation` (`{ status: "validated" | "sampled", pairs, of }`); `validationLimit` (`--validation-limit`, 20000 pairs by default) bounds the pairs, and a spread over more is sampled.

`==` and `!=` on objects, arrays and null now compare what they hold in TypeScript (`checkMachine`, `evaluateCommand`, `holds`), as they did in TLA+: `invariant("eq", s => s.a.$eq(s.b))` over two equal objects was broken in the first and held in the second. A state or command that holds a field `kind: "effect"` is no longer taken for one of the machine's own effect records, which made `TypeOK` false and the translation raise a false alarm.

What TLA+ cannot take is refused before the check, with what to change: an integer of 2^31 or more, a string with a control character TLA+ has no escape for, a sequence or a record compared with null, an ordering of an enum, a boolean or a string, and a field of a command that may be left out (as for the state).
