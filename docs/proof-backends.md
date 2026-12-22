# Proof backends after tla-ts

Chisel no longer installs or calls tla-ts. Verification is lazy-loaded and no checker is imported by the runtime profile.

| Task | Engine | Additional installation |
| --- | --- | --- |
| TLA+ model checking, validation, replay, interleavings | Manyan (strict arithmetic) | None with bundled native executable or WASM fallback; optionally `CHISEL_MANYAN` |
| Small finite inductive domains | Manyan | Same |
| Other supported universal induction | Lean 4 | A Lean toolchain (`CHISEL_LEAN` or `--lean`) |

`proveMachine(spec)`, `proveMachine(spec, { backend: "auto" })`, and the legacy `{ backend: "tla" }` use the same dispatcher. `{ backend: "lean" }` keeps the existing detailed theorem/axiom/trace report. The CLI has the same names. Successful default reports include `engine`; `source` is the diagnostic TLA module, not a Lean proof certificate.

## What constitutes a proof?

1. A finite check may prove induction only if both domains are exhaustive and every schema state satisfying the invariant is an initial state of the augmented check. The actual initial states are also checked. A valid reachability run alone is insufficient. The native validation also checks both signs of zero before collapsing them into TLA+ integers. The independent TLA+ translation must be fully validated, never sampled, and Manyan must complete successfully. The checked action is restricted to one step; emitted-command queue termination is not part of induction. Budget exhaustion is inconclusive.
2. The existing Lean backend must close all generated theorems on Lean's standard axioms, including additional distinct-key obligations. A refusal, failed tactic, missing Lean executable, or extra axiom is not proof. The default result keeps the previous proved/undetermined shape; the explicit Lean backend exposes axiom and broken trace details.

## Trust and limitations

- Manyan supports exact signed 64-bit arithmetic without a JVM. The published npm package bundles pinned Linux/macOS x64/arm64 executables, selected automatically, plus WASM for other platforms. Windows upstream builds require a Cygwin DLL and are not bundled. `CHISEL_MANYAN=wasm` forces WASM; a compatible absolute executable path overrides selection. Native Manyan is written in C, not Go or Rust. No network downloads occur when installing or running the package. From a source checkout run `npm run prepare:manyan` to prepare the host binary.
- Open-domain proofs that previously needed no additional installation may now require Lean. This is an intentional migration limitation; when Lean is unavailable the proof is undetermined, never falsely successful.
- The generated Lean source translation is not proved correct against the entire TypeScript runtime. The Lean development of the TLA translation concerns a different semantic model. Regression tests and independent finite translation validation complement it.
- The default Lean fallback conservatively refuses explicit number operations whose intermediate safe-integer bounds cannot be established from the schema, and integer division whose exactness is not established. The existing explicit Lean backend retains its own mathematical interpretation.
- The TLA renderer's conservative refusals are still applied before the default Lean fallback to avoid silently erasing local schema checks. Explicit Lean proofs have their own supported fragment.
- Tests requiring Lean use the pinned CI toolchain. Finite regression tests explicitly check proofs with a nonexistent Lean path.

Historical figures in `lean-benchmark.md` and `lean-unbounded.md` refer to the previous backend, not a performance comparison with the new one.
