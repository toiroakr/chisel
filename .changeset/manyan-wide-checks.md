---
"@toiroakr/chisel": minor
---

Use Manyan for finite TLA+ model checks, translation validation, and replay. Signed 64-bit integer literals and bigint arithmetic can be checked without rounding counterexamples to JavaScript numbers. Download and cache only the matching native Manyan release by default (Linux/macOS x64/arm64, native Windows x64/arm64 without extra DLLs), use WASM if unavailable, or configure CHISEL_MANYAN explicitly. Remove tla-ts entirely. Induction now chooses a completely validated finite Manyan check or the existing Lean theorem backend for open domains. The old backend name tla is an alias for auto; a Lean installation may now be required for open-domain proofs that previously used tla-ts. Successful proof results identify the actual engine.
