# Measuring verification backends

[Proof backends](proof-backends.md) describes the support and trust boundaries. These measurements separate the Manyan migration (#525), native SMT support (#530 and #531), and later changes. The baseline is the parent of #525. A successful finite check and a universal induction proof are different results.

## Local wall time

The table gives medians in milliseconds on an Apple M3, macOS 26.6.2 arm64, Node 26.15.1. Each row ran in a fresh Node process in the order shown. Within a row the workloads ran left to right. Each cell used one untimed warm-up and five consecutive timed calls, with no outlier removal. The script prints all five samples. Timing includes translation, validation and any per-call child process launches. It excludes initial setup, downloads and model construction. The replay columns include checking the expected trace and replaying it.

| Revision and backend | Order check | Counter and replay | Finite induction | int64 and replay |
| --- | ---: | ---: | ---: | ---: |
| `f50f595` tla-ts 0.0.21 | 28.6 | 28.4 | 51.7 | Refused |
| `18e84d8` Manyan native | 55.6 | 88.6 | 48.9 | 137.9 |
| `18e84d8` Manyan WASM | 182.1 | 614.1 | 184.4 | 654.9 |
| `2638aa6` Manyan native | 104.9 | 105.6 | 49.8 | 124.1 |
| `2638aa6` Manyan WASM | 371.4 | 929.7 | 331.1 | 589.7 |

The old checker completed the small order and replay cases faster. Native Manyan was faster than WASM on all four workloads at both revisions. These are observations on a shared machine. For example, the five native int64 runs at `2638aa6` ranged from 100.1 to 282.0 ms. Avoid inferring a revision-to-revision speed change from a single run.

The benchmark asserts the following on every warm-up and timed run.

- The order example holds with 21 distinct states and all 20 translation pairs validated.
- The counter breaks the named invariant at 2. All three pairs are validated, the states are exactly 0, 1 and 2, and the trace replays.
- The guarded finite counter proves all four named obligations. Lean is deliberately unavailable and the new dispatcher must identify Manyan.
- The wide trace replays all three adjacent values ending at 9223372036854775807, with all six pairs validated. The baseline must report an undetermined result with its 32-bit diagnostic. Timing that refusal as a check would be misleading.

Manyan 0.33.2 runs in strict mode. Native mode requires the managed binary and fails if selection falls back to WASM. The script forces WASM for its separate run. Neither a sampled translation validation nor an exhausted exploration budget counts as a proof. Complex open-domain obligations can still require Lean.

## Native SMT

The Linux x64 native CI job runs the `smt` benchmark with the verified Z3 executable after its solver tests. Its **Measure native SMT proofs and check solver verdicts** log records the OS, CPU, Node and solver versions, executable bytes, samples and medians. It uses the same warm-up and timing method as above. The workloads, in order, are a guarded increment over the full signed 64-bit domain, an unguarded increment, and an object with a bounded array of nonnegative int64 values and a quantified invariant.

Both successful proofs must name the SMT engine and discharge every expected obligation. The unguarded case must be undetermined with the state contract's SAT diagnostic. Missing executables, unknown results and other errors cannot satisfy it. There is no timing threshold. The local machine above had no Z3 executable, so its table contains only measurements of the checker and finite induction.

## Distribution size

All sizes are bytes. The npm columns cover Chisel alone, including its source maps. The checker column sums regular file lengths of the installed backend dependency and the transitive packages unique to it. It excludes filesystem block rounding, the npm cache and native downloads.

| Revision | Chisel tarball | Unpacked Chisel | Installed checker |
| --- | ---: | ---: | ---: |
| `f50f595` before #525 | 895,771 | 4,240,246 | 81,328,732 |
| `18e84d8` #525 | 915,548 | 4,320,982 | 2,295,595 |
| `b9574e3` #530 | 923,788 | 4,362,727 | 2,295,595 |
| `2750339` #531 | 931,840 | 4,402,884 | 2,295,595 |
| `2638aa6` later snapshot | 1,038,812 | 4,990,980 | 2,295,595 |

#525 removed `tla-ts`, `@typescript/typescript6` and its `@typescript/old` alias. It added `@soasme/manyan` including WASM. This reduced installed checker files by 79,033,137 bytes and increased Chisel's tarball by 19,777 bytes. #530 and #531 together added 16,292 tarball bytes without adding a solver dependency. The later snapshot includes other features and attribution files.

The native Manyan executable measured 1,554,840 bytes on this host. For comparison, the [pinned asset manifest](../src/z3-assets.json) at `2638aa6` specifies 46,997,577 download bytes and 33,950,640 executable bytes for macOS arm64 Z3 5.5.0. These are separate on-demand costs. Neither executable ships in the npm tarball.

### Runtime bundles

The minified Node ESM bundles were byte-identical by SHA-256 at the first four revisions, including both solver PRs. Later runtime changes are included in the last column. The script checks the esbuild input graph for verification code and solver imports.

| Entry | Through #531, minified / gzip | `2638aa6`, minified / gzip |
| --- | ---: | ---: |
| Package root | 17,301 / 6,541 | 17,391 / 6,565 |
| Runtime | 69,248 / 22,706 | 73,659 / 24,275 |
| Decision fixture from the runtime size test | 9,679 / 3,998 | 9,769 / 4,027 |

## Reproduction

Use a clean source tree per revision and copy [the benchmark](../bench/proof-backends.mjs) to the same path in each. Pin Node 26.15.1 across checkouts, including ones whose tool configuration selects an earlier patch. The measurements used npm 11.21.3, TypeScript 7.0.2 and esbuild 0.28.2 with `temporal-spec` external. For `2638aa6`, the offline test environment had the previous development-only fast-check 5.0.0 installed instead of 5.0.1. The benchmark and package build do not use fast-check.

```sh
npm ci --ignore-scripts
node_modules/.bin/tsc -p tsconfig.build.json
node --import tsx bench/proof-backends.mjs size
```

Run `node --import tsx bench/proof-backends.mjs legacy` only at `f50f595`. On the Manyan revisions run the following commands.

```sh
node --import tsx bench/proof-backends.mjs native
node --import tsx bench/proof-backends.mjs wasm
```

On a supported host at `2638aa6` or later, use the managed solver for the symbolic workloads.

```sh
CHISEL_TEST_Z3=$(node --import tsx scripts/prepare-z3.ts)
export CHISEL_TEST_Z3
node --import tsx bench/proof-backends.mjs smt
```
