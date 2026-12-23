# Expiry-pruning consumer benchmark

An independent fixture motivated by [Tailor SDK's expiry-deletion decision at 7073b795](https://github.com/tailor-platform/sdk/blob/7073b795e9722cb6af1071a32229e9f4baedfa98/packages/sdk/src/cli/commands/workspace/expiry-deletion.ts) (issue #545). This is not SDK code or a patch to that repository. It does not invoke the Tailor service.

## Decision migration

The SDK's observed 0.8.5-style decision declares an empty effect channel, repeats the answer union, supplies empty controls and returns `performSync(...).result`. It verifies the candidate-if-and-only-if property. `baseline.ts` is a runnable independent explicit-style comparison fixture, with the **same five** properties as `decision.ts` to avoid crediting the compact API for dropping guarantees.

In a consumer using the current runtime API, change constant cases to `always`, omit unused effects and controls, derive types from schemas with `Infer`, and call `decide` on the exact implementation verified in the test. Shared expiry variants reuse the decoded shape, including raw, unnormalized invalid text.

```ts
const read = { expiry: decodeLabel("s-123") };
const verdict = decideExpiry(read, new Date(123_000));
// { verdict: "candidate" }
```

| Measured scope | Nonblank, non-comment physical lines |
|---|---:|
| Explicit comparison decision (baseline.ts) | 64 |
| Compact decision (decision.ts) | 43 |
| Shared label codec/type (expiry.ts; used by both) | 23 |
| Explicit vs compact, including shared codec | 87 vs 66 |

That is 32.8% fewer decision lines (24.1% including the shared codec), at the shown formatting, with no new Chisel DSL. The referenced downstream decision file has 70 such lines, including its application-specific error wrapper; that file is **not** the equal-scope comparator. The baseline is benchmark-only, not a second production path.

## What is established

- Chisel's construction/path verifier establishes five postconditions across the four normalized read variants, including exact reasons and the inclusive expiry boundary. Both baseline and compact fixtures return `verified` for every path. Five intentionally wrong decision implementations are refuted, including replacing <= with <.
- The platform label codec is ordinary TypeScript. The supported encoder domain is valid nonnegative JavaScript Dates; its resolution is one second. The decoder also accepts leading zeroes and rejects out-of-range, truncated, malformed and non-ASCII labels, including a trailing newline outside the platform label grammar. Fixed-seed properties (300 cases each) compare the Date decision and label roundtrip with independent arithmetic oracles across their declared bounds; they are samples plus boundary cases, **not universal codec proofs**. Structured JSON transport instead uses the existing `c.encode` / `c.decode` schema codec, preserving invalid raw text and rejecting malformed Dates with diagnostic paths.
- `deletion.ts` reuses the compact decision for both reads. A composed permission and conditional-intention model verifies the permission predicate, preserved identity/revision/key, at-most-once intention, and schema compatibility between stages. Tests refute omitted target/confirmation/dry-run checks and duplicate intentions. The adapter checks the emitted effect payload before invoking the port; the at-most-once protocol alone does not prove the payload.
- The destructive adapter refuses dry-run/unconfirmed requests before reading (candidate listing can use the pure decision separately). It looks up the persistent operation key bound to the target before reading; a completed retry returns duplicate even after deletion, and key reuse for another target returns conflict. An unavailable ledger fails closed. For an unseen key it first reads the workspace and returns kept if that read fails or does not identify a valid expired candidate; only after those checks does it perform the second read, check identity and unchanged revision, and request one conditional deletion. Tests exercise an in-memory port rejecting a revision changed after the final read, duplicate requests, wrong target, failed reads, unknown expiry, missing confirmation and dry run. Unicode normalization cannot change identifiers at the boundary: non-well-formed or non-NFC identifiers are refused rather than normalized. No actual remote deletion is exercised. No claim of race safety or cross-request idempotency is made unless a real service implements atomic compare-and-delete **and** persistent target-bound operation-key deduplication and lookup. A concurrent completion during reads may still produce kept; this fixture does not promise linearizable outcome classification for every interleaving. Each read-only lookup has a five-second wait deadline: a timed-out workspace read returns kept, while a timed-out operation ledger lookup rejects before reading or deleting. A late read result cannot authorize deletion; the deadline is not transport cancellation or proof of remote liveness. A rejected destructive call is propagated rather than retried; the fixture imposes no destructive-call timeout or claim about its outcome. Raw external response validation and real transport/concurrency tests remain consumer responsibilities.

Verification uses the current in-process `verify` path/domain checker, default candidate/way budgets (4096/10000); it does not invoke an external solver for these properties. A result of `undetermined` is not success. The full sequence of JavaScript parsing, read/compare and remote effects is not represented as one machine-checked theorem.

## Reproduce

```sh
npm ci
npm run typecheck
npx vitest run test/expiry-pruning-example.test.ts test/expiry-pruning-deletion-example.test.ts
node --import tsx bench/expiry-pruning.ts
```

The benchmark prewarms every implementation five times, rotates the execution order each round, and reports 30 warmed runs with min, median and max, actual verifier status per path, and host Node/platform. Example local Linux x64 observations (Node 24.24.0, 2026-12-24 JST): explicit 6.2 ms median, compact 5.5 ms, conditional composition 31.8 ms. These are not CI wall-clock predictions or performance gates. Repeat on the actual consumer/CI host before inferring an improvement. The integration model is extra safety scope, not counted as a replacement for the original pure decision.
