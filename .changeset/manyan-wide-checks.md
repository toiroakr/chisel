---
"@toiroakr/chisel": minor
---

Use Manyan for finite TLA+ model checks, translation validation, and replay. Signed 64-bit integer literals and bigint arithmetic can be checked without rounding counterexamples to JavaScript numbers. Use the bundled WASM engine or specify a native Manyan executable with CHISEL_MANYAN. Remove tla-ts entirely. Induction now chooses a completely validated finite Manyan check or the existing Lean theorem backend for open domains. The old backend name tla is an alias for auto; a Lean installation may now be required for open-domain proofs that previously used tla-ts. The JSON result identifies the actual engine.
