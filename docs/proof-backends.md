# Proof backends after tla-ts

Chisel no longer installs or calls tla-ts. Verification is lazy-loaded and no checker is imported by the runtime profile.

| Task | Engine | Additional installation |
| --- | --- | --- |
| TLA+ model checking, validation, replay, interleavings | Manyan (strict arithmetic) | Automatic cached native download or WASM fallback; optionally `CHISEL_MANYAN` |
| Small finite inductive domains | Manyan | Same |
| Other supported universal induction | Lean 4 | A Lean toolchain (`CHISEL_LEAN` or `--lean`) |

`proveMachine(spec)`, `proveMachine(spec, { backend: "auto" })`, and the legacy `{ backend: "tla" }` use the same dispatcher. `{ backend: "lean" }` keeps the existing detailed theorem/axiom/trace report. The CLI has the same names. Successful default reports include `engine`; `source` is the diagnostic TLA module, not a Lean proof certificate.

## Proofs that need another form

The `smt` backend (native Z3) and its `z3` option, `--z3` flag and
`CHISEL_Z3` variables have been removed. Small finite domains still use
Manyan. Neither remaining engine proves the following over an unbounded
domain. The result is `undetermined`, never a false proof.

- Exact `int64` division with `divide`.
- Reading an array element with `$at(index)`, including a constant index.
- A `map` that rewrites the objects of an array, and a keyed transition
  over such a `map`.
- A precondition that is always false, such as `idle: () => false`. Lean
  proves the same promise written over the state, `idle: s => s.$ne(s)`.

The default dispatcher refuses some machines before calling Lean. Pass
`backend: "lean"` for arrays of objects with optional fields, a `map` over
integers and `bind`. Its [trust boundary](#trust-and-limitations) differs:
it reads numbers as mathematical integers.
`checkMachine` still searches all of these machines within its bounds.

## What constitutes a proof?

1. A finite check may prove induction only if both domains are exhaustive and every schema state satisfying the invariant is an initial state of the augmented check. The actual initial states are also checked. A valid reachability run alone is insufficient. The native validation also checks both signs of zero before collapsing them into TLA+ integers. The independent TLA+ translation must be fully validated, never sampled, and Manyan must complete successfully. The checked action is restricted to one step; emitted-command queue termination is not part of induction. Budget exhaustion is inconclusive.
2. The existing Lean backend must close all generated theorems on Lean's standard axioms, including additional distinct-key obligations. A refusal, failed tactic, missing Lean executable, or extra axiom is not proof. The default result keeps the previous proved/undetermined shape; the explicit Lean backend exposes axiom and broken trace details.

## Trust and limitations

- Manyan supports exact signed 64-bit arithmetic without a JVM. On the first check, Chisel fetches only the pinned release asset matching `process.platform` and `process.arch`, verifies its SHA-256 and each required archive member, and caches it for subsequent checks. No native executable is downloaded during npm installation or build; npm still installs the WASM dependency. Linux and macOS support x64/arm64; Windows uses Chisel-built, native x64 and arm64 executables requiring only Windows system DLLs. Native Manyan is written in C, not Go or Rust.
- The cache defaults to `$XDG_CACHE_HOME/chisel/manyan` (or `~/.cache/chisel/manyan`), `~/Library/Caches/chisel/manyan` on macOS, and `%LOCALAPPDATA%/chisel/manyan` on Windows. Set `CHISEL_MANYAN_CACHE` to change it. `CHISEL_MANYAN=wasm` prevents native downloads; an absolute executable path overrides selection. An unavailable or unverified archive/cache falls back to WASM with a warning. A source checkout can prewarm its host cache using `npm run prepare:manyan`. The npm package contains no native binary; Windows release assets are published separately before the npm release.
- Upstream tests a Cygwin-free MinGW-w64 build but does not currently publish it. Chisel cross-compiles the pinned upstream source with a pinned Zig compiler, verifies exact executable hashes and PE architecture/imports, and tests the result in Windows CI. The Windows build supports one worker only, has no fork-based parallel checking, and uses in-memory metadata. Windows 10/11 system libraries (Universal CRT) are required; no extra DLL, Cygwin, compiler or JVM installation is needed. Until the matching assets are published, Windows falls back to WASM.
- Open-domain proofs that previously needed no additional installation may now require Lean. This is an intentional migration limitation; when Lean is unavailable the proof is undetermined, never falsely successful.
- The generated Lean source translation is not proved correct against the entire TypeScript runtime. The Lean development of the TLA translation concerns a different semantic model. Regression tests and independent finite translation validation complement it.
- The default Lean fallback conservatively refuses explicit number operations whose intermediate safe-integer bounds cannot be established from the schema, and integer division whose exactness is not established. The existing explicit Lean backend retains its own mathematical interpretation.
- The TLA renderer's conservative refusals are still applied before the default Lean fallback to avoid silently erasing local schema checks. Explicit Lean proofs have their own supported fragment.
- Tests requiring Lean use the pinned CI toolchain. Finite regression tests explicitly check proofs with a nonexistent Lean path.

Historical figures in `lean-benchmark.md` and `lean-unbounded.md` refer to the previous backend, not a performance comparison with the new one.
