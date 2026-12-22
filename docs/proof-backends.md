# Proof backends after tla-ts

Chisel no longer installs or calls tla-ts. Verification is lazy-loaded and no solver is imported by the runtime profile.

| Task | Engine | Additional installation |
| --- | --- | --- |
| TLA+ model checking, validation, replay, interleavings | Manyan (strict arithmetic) | None with bundled WASM; optionally `CHISEL_MANYAN` |
| Small finite inductive domains | Manyan | Same |
| Universal induction in the supported SMT fragment | Z3 over mathematical integers | None with bundled WASM; optionally `CHISEL_Z3` |
| Other supported universal induction | Lean 4 | A Lean toolchain (`CHISEL_LEAN` or `--lean`) |

`proveMachine(spec)`, `proveMachine(spec, { backend: "auto" })`, and the legacy `{ backend: "tla" }` use the dispatcher. `{ backend: "smt" }` requires Z3 and never silently falls back to another symbolic engine. `{ backend: "lean" }` keeps the existing detailed theorem/axiom/trace report. The CLI has the same names. All successful default reports include `engine`; `source` is the old diagnostic TLA module (where writable), not a proof certificate for Z3 or Lean.

## What constitutes a proof?

1. A finite check may prove induction only if both domains are exhaustive and every schema state satisfying the invariant is an initial state of the augmented check. The actual initial states are also checked. A valid normal reachability run alone is not sufficient. The independent TLA+ translation must be fully validated, never sampled, and Manyan must complete successfully. The checked action is restricted to one step; whether an emitted-command queue terminates is not part of an inductive claim. Budget exhaustion is inconclusive.
2. The SMT lowering constructs a separate typed tree directly from the Chisel rule and model IR. It checks each initial, state contract, emitted-command and invariant obligation by asserting its negation with the schema and invariant hypotheses. Only UNSAT of every query proves induction. SAT is a possible counterexample, not a verified runtime trace. A timeout, solver error or unknown is undetermined. No 32-bit or bitvector truncation is used; signed 64-bit bounds and safe number range are explicit constraints, with intermediate arithmetic safety conditions for JavaScript numbers.
3. The fallback Lean backend must close every generated theorem on Lean's standard axioms, including any extra distinct-key obligations. A refusal, failed tactic, missing Lean executable, or extra axiom is not proof. The default result keeps the previous proved/undetermined shape, while the explicit Lean backend exposes axiom and broken trace details.

The SMT fragment supports integer and bigint positions, booleans, enum/literal equality, required object fields, arithmetic add/subtract/multiply, linear number expressions, choices, scalar comparisons, and Boolean connectives. It deliberately refuses arrays, arbitrary text, records, optional fields, variants, effects, paired transitions, preconditions, local constructors and other untranslated expressions. Some of those work with finite Manyan or Lean. The diagnostic TLA renderer's conservative refusals are still applied before the Lean fallback to avoid silently erasing local schema checks. A supported SMT proof is not constrained by the TLA diagnostic printer's old numeric limits.

## Trust and limitations

- Neither the SMT lowering nor Lean's generated source translation is proved correct against the entire TypeScript runtime. The Lean development of the TLA translation concerns a different semantic model; it is not a proof of the new SMT compiler. Regression tests and independent finite translation validation complement it.
- Integer proofs interpret numbers mathematically; signed zero in structural equality is not universally modeled. SMT refuses transition/precondition structural equality, rather than collapsing signed zero there. Reachability, liveness and interleavings are separate checks.
- Manyan and Z3 are native engines written in C/C++, not Go or Rust; their WASM builds keep the default npm setup JVM-free. Lean still needs a toolchain for complex open-domain proofs, so not every proof is executable with only two native binaries yet.
- The Z3 WASM npm package increases the verification installation size (about 41 MB unpacked for 5.5.0); it is not loaded by production runtime imports. Native Z3 is an optional alternative to running the WASM engine.
- Tests requiring the Lean fallback use the pinned CI toolchain. The SMT regression suite explicitly checks proofs with a nonexistent Lean path.

Historical figures in `lean-benchmark.md` and `lean-unbounded.md` refer to the previous backend, not a performance comparison with the new one.
