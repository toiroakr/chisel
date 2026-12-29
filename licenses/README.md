# Notices for downloaded native executables

## Windows Manyan executable

Chisel builds the Windows x64 and ARM64 binaries from Manyan v0.33.2 (MIT),
using the Zig 0.17.1 C compiler and its MinGW-w64 runtime. These notices
accompany the executable and are included in the npm package. The original
source is checksum-verified before applying the single non-SEH setjmp compatibility
change recorded in `scripts/build-manyan-windows.py` and `src/manyan-windows.json`.
The `zig.2` release does not replace any `zig.1` asset. Linux x64 is the
canonical release build host: two independent Linux builds must match the
pinned digests, and native Windows CI executes those exact artifacts.

- Manyan source: https://github.com/soasme/manyan/tree/0f482cce8e8aba5f0dd517e79735b25f690c8a8f
- The [Zig 0.17.1 Linux x64 wheel](https://pypi.org/project/ziglang/0.17.1/#files) is pinned by [the requirements file](https://github.com/toiroakr/chisel/blob/main/scripts/zig-requirements.txt). Its library sources were compared with [the upstream tag commit](https://codeberg.org/ziglang/zig/commit/be248cc1fdc3cc654f9ec8ba68514bcb93b204fe). The [comparison](https://github.com/toiroakr/chisel/blob/main/docs/security-verification.md#zig-advisory-identities) records omitted files and empty test placeholders. Compiler binary provenance remains unverified.
- MinGW-w64 sources and per-file notices shipped in that wheel: `lib/libc/mingw`.

### Windows cache and notice recovery

The immutable [manyan-v0.33.2-zig.2 release](https://github.com/toiroakr/chisel/releases/tag/manyan-v0.33.2-zig.2)
contains two executables, its original README and three notices for
[Manyan](manyan.txt), [MinGW-w64](mingw-w64.txt) and [Zig](zig.txt).
Chisel takes the executable from that release and installs the twelve notice
files from the Chisel package beside `manyan.exe`.

In addition to the three notices above, this package includes the
[libc++ license](zig-libcxx.txt) and eight supplements from the Zig 0.17.1
audit of byte-identical rebuilds.

- [Selected MinGW source notices](zig-0.17.1-manyan-mingw-selected.txt)
- [MinGW disclaimers and authors](zig-0.17.1-manyan-mingw-references.txt)
- [Observed header comments](zig-0.17.1-manyan-headers.txt)
- [Direct CRT and GCC-derived header notices](zig-0.17.1-manyan-crt-stdarg.txt)
- [WIDL source notices](mingw-w64-widl.txt)
- [Math source notices from musl](zig-0.17.1-manyan-musl-math.txt)
- [musl copyright](zig-0.17.1-manyan-musl.txt)
- [LLVM compiler-rt notices](zig-0.17.1-manyan-llvm.txt)

If a cached notice fails verification, stop Chisel and check the
corresponding file in the installed package's `licenses` directory against
the SHA-256 in the error message. If the packaged copy is damaged,
reinstall the same verified package first. Remove only the invalid cache
entry without following symlinks. Keep the verified executable.

Chisel can restore missing notices at the next use when the remaining
notices pass verification and the cache is writable and supports hard links.
On a writable filesystem without hard links, copy each verified notice
to its missing path as a regular file with the same name before restarting
Chisel. For a read-only cache, ask its maintainer to restore the files or
point `CHISEL_MANYAN_CACHE` at a new writable directory.

The [link audit](https://github.com/toiroakr/chisel/blob/main/docs/manyan-windows-link-audit.md)
records the observed symbols and outstanding header review. The header
index is supporting evidence. These files do not establish complete
attribution or authorize a new release.

## Linux Manyan executables

The [supplemental notices](manyan-linux-runtime.txt) accompany the Linux
Manyan 0.33.2 downloads. They include glibc 2.39 and GCC 13.3.0 license
texts, the GCC Runtime Library Exception and both source packages' copyright
files. The [audit](https://github.com/toiroakr/chisel/blob/main/docs/manyan-linux-runtime-audit.md) records the Ubuntu
snapshots and the limits of the archive matches. The texts preserve upstream
wording, including historical version references in the packaging files.
Applicability of exceptions and source or relinking obligations remains open.

## Manyan WASM fallback

The fixed upstream Manyan 0.33.2 npm WASM and generated JavaScript were
reproduced in the recorded Emscripten 7.0.0 SDK image. This package includes the
[observed attribution corpus](emscripten-7.0.0-manyan-wasm.txt). The [attribution audit](https://github.com/toiroakr/chisel/blob/main/docs/manyan-wasm-attribution.md)
records exact observed archive members, source and header evidence, and
generated-JavaScript source candidates. This is a conservative notice set,
not proof of complete code retention or legal clearance. It does not
change the upstream package or previously published immutable releases.
