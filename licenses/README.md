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

### Supplemental audit notices (Zig 0.17.1)

Later byte-identical audited rebuilds of the immutable Manyan release
identified selected MinGW archive members, direct CRT and musl-derived
compiler runtime math functions. Preserve the exact version-specific
[selected-source notices](zig-0.17.1-manyan-mingw-selected.txt),
[musl copyright](zig-0.17.1-manyan-musl.txt), and
[direct CRT / GCC-derived header notices](zig-0.17.1-manyan-crt-stdarg.txt).
See the [link audit](https://github.com/toiroakr/chisel/blob/main/docs/manyan-windows-link-audit.md) for the observed
map symbols and outstanding header review. The extra notices are repository
and future package evidence; the existing immutable assets are not changed.
Do not treat these supplemental notices as proof that the entire linked/header
license audit or authorization for a new release is complete.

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
reproduced in the recorded Emscripten 7.0.0 SDK image. Preserve the
[observed attribution corpus](emscripten-7.0.0-manyan-wasm.txt) in future
Chisel packages. The [attribution audit](https://github.com/toiroakr/chisel/blob/main/docs/manyan-wasm-attribution.md)
records exact observed archive members, source and header evidence, and
generated-JavaScript source candidates. This is a conservative notice set,
not proof of complete code retention or legal clearance. It does not
change the upstream package or previously published immutable releases.

## Z3 native executable

The managed Z3 5.5.0 CLI is extracted from official platform wheels. See
[Z3 source](https://github.com/Z3Prover/z3/tree/z3-5.5.0) and
[z3.txt](z3.txt) for its MIT license. Only the native CLI is extracted from
the wheel. The managed cache also preserves the checksum-verified upstream
source license and consolidated source attributions from
[z3-windows-source.txt](z3-windows-source.txt), under the platform-neutral
name `Z3-SOURCE-NOTICES.txt`. For historical reasons the package's source
notice filename refers to Windows; the source attributions apply to the same
Z3 5.5.0 source version on the official Linux/macOS wheels as well. Existing
verified binary-only caches gain this file without downloading or replacing
the executable. The managed executable is not returned if notice migration
or verification fails. Automatic legacy migration requires a writable cache
directory and hard-link support. For a read-only or hard-link-unsupported
cache, stop all Chisel processes, and prepopulate the regular file
`Z3-SOURCE-NOTICES.txt` next to the cached executable while the directory is
writable (or prepare on a writable hard-link-capable filesystem). Copy the
exact packaged `licenses/z3-windows-source.txt` bytes, with SHA-256
`2c90791d4397261e25658fb2ad0bc7c98b292606e55f2cc816f431f38b224d3b`.
If a notice is corrupt or a symbolic link, remove only that notice while
Chisel is stopped and restore the exact regular file; retain the verified
executable. Chisel checks the notice again on use. This does not establish complete
wheel-specific linked-runtime attribution or authorize Windows redistribution.

### Linux x64 Z3 runtime notice

The [x64 supplement](z3-linux-x64-runtime.txt) preserves the glibc and
libstdc++ notices selected by the [object comparison](https://github.com/toiroakr/chisel/blob/main/docs/z3-linux-x64-notices.md).
For manual recovery copy this file beside the Linux x64 Z3 executable as
`z3-linux-x64-runtime-f5cb3d8e48ec.txt` after verifying SHA-256
`f5cb3d8e48ec0fbf948e6d89352c661e341b94db43e04a1d0d487ace9b7aafe5`.

### Linux ARM64 Z3 runtime notice

The [runtime supplement](z3-linux-arm64-runtime.txt) preserves the glibc
and GCC notices for selected functions in the Linux ARM64 CLI. See the
[comparison](https://github.com/toiroakr/chisel/blob/main/docs/z3-linux-arm64-notices.md).
On that target the managed cache needs both the source notice and
`z3-linux-arm64-runtime-bf7bb932455e.txt`. For manual recovery copy the
supplement under that exact name beside the executable. Its SHA-256 is
`bf7bb932455e02ebb1ae6e960a337aa269f3761856fd61fad45a84240e3c0c41`.
Other targets do not use this supplement.

## Windows Z3 source build (not yet distributed)

The reproducibility experiment builds the Z3 5.5.0 CLI from the pinned
source archive using Zig 0.15.2 targeting Windows GNU x64 and ARM64,
with static C++ runtime and no separate Z3 or C++ runtime DLLs. In
addition to the Z3 MIT notice, preserve the exact upstream source license and
consolidated native source copyright notices in [z3-windows-source.txt](z3-windows-source.txt),
including non-Microsoft contributors. Retain the notices from the pinned Zig 0.15.2
wheel. Its top-level `LICENSE` and `lib/libc/mingw/COPYING` were compared
byte-for-byte with [zig.txt](zig.txt) and [mingw-w64.txt](mingw-w64.txt);
they are identical. Their 0.15.2 source references are
[Zig LICENSE](https://github.com/ziglang/zig/blob/0.15.2/LICENSE) and
[MinGW-w64 COPYING](https://github.com/ziglang/zig/blob/0.15.2/lib/libc/mingw/COPYING).
Also retain the original LLVM runtime notices distributed with this Zig version:

- [libc++](zig-libcxx.txt) ([source](https://github.com/ziglang/zig/tree/0.15.2/lib/libcxx))
- [libc++abi](zig-libcxxabi.txt) ([source](https://github.com/ziglang/zig/tree/0.15.2/lib/libcxxabi))
- [libunwind](zig-libunwind.txt) ([source](https://github.com/ziglang/zig/tree/0.15.2/lib/libunwind))

The exact-build dependency and Zig cache inventories also identified per-file
notices not represented by those top-level files. They are preserved here
conservatively for the Windows Z3 binary distribution:

- [MinGW-w64 winpthreads sources and headers](zig-mingw-pthread.txt), including
  the Lockless Inc. binary-redistribution conditions, Intel Corporation's MIT
  notice in mutex and spinlock sources, and the ACE attribution in `cond.c`;
- [GCC-derived `stdarg.h`](zig-mingw-stdarg.txt), including its special
  inclusion exception;
- [Unicode data used by libc++ formatting tables](zig-libcxx-unicode.txt);
- [libc++ Ryu sources](zig-libcxx-ryu.txt), including the Boost Software
  License's machine-executable object-code exception;
- [Additional Windows runtime notices](zig-windows-runtime.txt), including
  the Lucent/David M. Gay gdtoa, BSD/ISC, Cephes, musl and LLVM attribution
  notices identified by scanning the union of both build-cache inventories.

The cache also contains Wine-derived LGPL-tagged interface headers used by
six GUID/property-key compilation units. The exact candidates were checked
against the complete nonzero constant data in separately compiled 0.15.2
objects: none occurred in either executable, and the objects have no code.
The publication workflow repeats this exclusion check before comparing the
two independent builds. Cache membership alone does not establish that any
particular archive member is retained in the executable.

Zig's compiler runtime and MinGW-w64 sources are available at the pinned
[Zig source tag](https://github.com/ziglang/zig/tree/0.15.2).
The CMake and Ninja tools are build-time tools, not shipped runtime
components. These files preserve the identified upstream top-level and
per-file notices. Publication still requires two independently reproduced
builds to match, and Windows x64 and ARM64 runners must execute those exact
candidates. The release workflow must then create a draft, attach every
candidate and notice, generate build-provenance attestations, and publish only
when immutable releases are already enabled. It re-downloads the assets and
verifies the release attestation, each asset against the immutable release,
each build-provenance attestation, and every SHA-256 digest. The workflow
checks the provenance before publication as well. An interrupted run can
resume a matching draft without replacing assets; rerun the original workflow
at the same commit to verify an already published release without modifying it.
The initial merge of the publication workflow (or a later main push changing
that workflow) starts all gates automatically; manual dispatch can also run
them. No release is published unless every gate succeeds. The tag has one
supported writer, the serialized main publication workflow.
Do not manipulate its draft through the UI, CLI or another workflow while a
run is active. GitHub does not provide a conditional draft-to-publication
operation; repository writers must coordinate any manual recovery only after
all runs and uploads have stopped.
Only after that
workflow succeeds may a separate reviewed change add the immutable asset URLs
and digests to the production manifest; no experimental executable is covered
by that manifest.
