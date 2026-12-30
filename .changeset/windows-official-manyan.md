---
"@toiroakr/chisel": patch
---

On Windows x64 and ARM64, Chisel downloads the official Manyan 0.38.2 from PyPI in place of an executable of its own build, and keeps the library it needs and its third-party notices beside it. Neither Python nor Cygwin has to be installed. Windows on ARM64 runs the x64 executable in emulation.
