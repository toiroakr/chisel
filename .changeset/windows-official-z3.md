---
"@toiroakr/chisel": patch
---

`--backend smt` downloads and verifies the official Z3 on Windows x64 and ARM64 on first use, as it does on Linux and macOS. The Visual C++ runtime libraries it needs are taken from the same official wheel and kept beside it, so neither Python nor the Visual C++ redistributable has to be installed.
