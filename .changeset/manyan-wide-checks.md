---
"@toiroakr/chisel": minor
---

Use Manyan for finite TLA+ model checks, translation validation, and replay. Signed 64-bit integer literals and bigint arithmetic can be checked without rounding counterexamples to JavaScript numbers. Use bundled native Manyan on Linux/macOS x64/arm64 by default, WASM on other platforms, or configure CHISEL_MANYAN explicitly. Remove tla-ts entirely. Induction now chooses a completely validated finite Manyan check or the existing Lean theorem backend for open domains. The old backend name tla is an alias for auto; a Lean installation may now be required for open-domain proofs that previously used tla-ts. Successful proof results identify the actual engine.
