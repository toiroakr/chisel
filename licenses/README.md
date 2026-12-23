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
- Zig source and license: https://github.com/ziglang/zig/tree/0.17.1
- MinGW-w64 sources and per-file notices shipped in Zig: https://github.com/ziglang/zig/tree/0.17.1/lib/libc/mingw

## Z3 native executable

The managed Z3 5.5.0 CLI is extracted from official platform wheels. See
[Z3 source](https://github.com/Z3Prover/z3/tree/z3-5.5.0) and
[z3.txt](z3.txt) for its MIT license. Only the native CLI is extracted.

## Windows Z3 source build (not yet distributed)

The reproducibility experiment builds the Z3 5.5.0 CLI from the pinned
source archive using Zig 0.15.2 targeting Windows GNU x64 and ARM64,
with static C++ runtime and no separate Z3 or C++ runtime DLLs. In
addition to the Z3 MIT notice, retain the notices from the pinned Zig 0.15.2
wheel. Its top-level `LICENSE` and `lib/libc/mingw/COPYING` were compared
byte-for-byte with [zig.txt](zig.txt) and [mingw-w64.txt](mingw-w64.txt);
they are identical. Their 0.15.2 source references are
[Zig LICENSE](https://github.com/ziglang/zig/blob/0.15.2/LICENSE) and
[MinGW-w64 COPYING](https://github.com/ziglang/zig/blob/0.15.2/lib/libc/mingw/COPYING).
Also retain the original LLVM runtime notices distributed with this Zig version:

- [libc++](zig-libcxx.txt) ([source](https://github.com/ziglang/zig/tree/0.15.2/lib/libcxx))
- [libc++abi](zig-libcxxabi.txt) ([source](https://github.com/ziglang/zig/tree/0.15.2/lib/libcxxabi))
- [libunwind](zig-libunwind.txt) ([source](https://github.com/ziglang/zig/tree/0.15.2/lib/libunwind))

Zig's compiler runtime and MinGW-w64 sources are available at the pinned
[Zig source tag](https://github.com/ziglang/zig/tree/0.15.2).
The CMake and Ninja tools are build-time tools, not shipped runtime
components. These files preserve the upstream top-level notices; the
applicable per-file MinGW-w64/runtime notices must also be audited
before the Windows Z3 binaries are published.
