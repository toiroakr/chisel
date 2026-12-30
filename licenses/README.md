# Notices for downloaded native executables

## Windows Manyan executables built by Chisel

Chisel now takes Manyan on Windows from the author's official wheel on PyPI,
which brings its own `LICENSE` and `THIRD-PARTY-NOTICES`. This section is
about the executables that earlier versions of Chisel downloaded.

Chisel built the Windows x64 and ARM64 binaries from Manyan v0.33.2 (MIT),
using the Zig 0.17.1 C compiler and its MinGW-w64 runtime. These notices
accompany the executable and are included in the npm package. The original
source is checksum-verified before applying the single non-SEH setjmp compatibility
change recorded in the [build script](https://github.com/toiroakr/chisel/blob/c7b514462c0414d47abfc3452768d9f121af8f4b/scripts/build-manyan-windows.py) and its [pins](https://github.com/toiroakr/chisel/blob/c7b514462c0414d47abfc3452768d9f121af8f4b/src/manyan-windows.json).
The `zig.2` release does not replace any `zig.1` asset. Linux x64 is the
canonical release build host: two independent Linux builds matched the
pinned digests, and native Windows CI ran those exact artifacts.

- Manyan source: https://github.com/soasme/manyan/tree/0f482cce8e8aba5f0dd517e79735b25f690c8a8f
- The [Zig 0.17.1 Linux x64 wheel](https://pypi.org/project/ziglang/0.17.1/#files) is pinned by [the requirements file](https://github.com/toiroakr/chisel/blob/main/scripts/zig-requirements.txt). Its library sources were compared with [the upstream tag commit](https://codeberg.org/ziglang/zig/commit/be248cc1fdc3cc654f9ec8ba68514bcb93b204fe). The [comparison](https://github.com/toiroakr/chisel/blob/main/docs/security-verification.md#zig-advisory-identities) records omitted files and empty test placeholders. Compiler binary provenance remains unverified.
- MinGW-w64 sources and per-file notices shipped in that wheel: `lib/libc/mingw`.

### Windows cache and notice recovery

The immutable [manyan-v0.33.2-zig.2 release](https://github.com/toiroakr/chisel/releases/tag/manyan-v0.33.2-zig.2)
contains two executables, its original README and three notices for
[Manyan](manyan.txt), [MinGW-w64](mingw-w64.txt) and [Zig](zig.txt).
Those versions of Chisel take the executable from that release and install
twelve notice files from their own package beside `manyan.exe`.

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

## Linux and macOS Manyan executables

Chisel takes Manyan 0.38.2 from the author's release archives. Each brings
its own `LICENSE` and `THIRD-PARTY-NOTICES`, which cover the libraries built
into the executable (glibc, c-ares, OpenSSL, curl, libarchive and zlib on
Linux; OpenSSL, curl, libarchive and zlib on macOS). Chisel checks both files
against pinned digests and keeps them beside the executable.

The [supplemental notices](manyan-linux-runtime.txt) are for the Linux
Manyan 0.33.2 executables that earlier versions of Chisel downloaded. They
include glibc 2.39 and GCC 13.3.0 license texts, the GCC Runtime Library
Exception and both source packages' copyright files. The
[audit](https://github.com/toiroakr/chisel/blob/main/docs/manyan-linux-runtime-audit.md) records the Ubuntu
snapshots and the limits of the archive matches. The texts preserve upstream
wording, including historical version references in the packaging files.

## Manyan WASM fallback

The fixed upstream Manyan 0.38.2 npm WASM and generated JavaScript were
reproduced in the recorded Emscripten 7.0.0 SDK image. This package includes the
[observed attribution corpus](emscripten-7.0.0-manyan-wasm.txt). The [attribution audit](https://github.com/toiroakr/chisel/blob/main/docs/manyan-wasm-attribution.md)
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

### macOS Z3 libc++ notice

Both macOS executables contain local definitions in the libc++ ABI
namespace. Chisel also caches [the libc++ license](zig-libcxx.txt) as
`z3-macos-libcxx-539dd7aed86e.txt` next to each executable. For manual
migration, follow the same steps as for the source notice above. The
SHA-256 of this additional file is
`539dd7aed86e8a4f12cbdd0e6c50c189c7d74847e4fecc64ce2c6ee3a01da38b`.

The filename reflects an existing copy in this package. Its bytes also
match [LLVM 19.1.2](https://github.com/llvm/llvm-project/blob/llvmorg-19.1.2/libcxx/LICENSE.TXT)
and [LLVM 19.1.7](https://github.com/llvm/llvm-project/blob/llvmorg-19.1.7/libcxx/LICENSE.TXT).
These are comparison points. The [macOS audit](https://github.com/toiroakr/chisel/blob/main/docs/managed-unix-sbom.md#local-c-symbols-in-the-macos-z3-wheels)
does not identify the exact headers used in the build or determine
whether any license exception applies.

### Linux x64 Z3 runtime notice

The [x64 supplement](z3-linux-x64-runtime.txt) preserves the glibc and
libstdc++ notices selected by the [object comparison](https://github.com/toiroakr/chisel/blob/main/docs/z3-linux-x64-notices.md).
For manual recovery copy this file beside the Linux x64 Z3 executable as
`z3-linux-x64-runtime-f3030847f290.txt` after verifying SHA-256
`f3030847f290356a5d485d67f6ae693fb2b839a26939e676d5a9c9e838001731`.

### Linux ARM64 Z3 runtime notice

The [runtime supplement](z3-linux-arm64-runtime.txt) preserves the glibc
and GCC notices for selected functions in the Linux ARM64 CLI. See the
[comparison](https://github.com/toiroakr/chisel/blob/main/docs/z3-linux-arm64-notices.md).
On that target the managed cache needs both the source notice and
`z3-linux-arm64-runtime-78e2af021af1.txt`. For manual recovery copy the
supplement under that exact name beside the executable. Its SHA-256 is
`78e2af021af17b003d88dbf00ccb3ef6956989b2c9f55b92cfd0caa78dfdc158`.
Other targets do not use this supplement.

## Windows Z3 source build (not yet distributed)

The reproducibility experiment builds the Z3 5.5.0 CLI from the pinned
source archive using Zig 0.15.2 targeting Windows GNU x64 and ARM64,
with static C++ runtime and no separate Z3 or C++ runtime DLLs. In
addition to the [Z3 MIT notice](z3.txt), preserve the exact upstream source license and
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
- [Windows Z3 header notices](zig-0.15.2-z3-header-notices.txt), including
  the MinGW-w64 disclaimers and authors;
- [MinGW WIDL source notices](mingw-w64-widl.txt) for generated headers and
  their referenced inputs;
- [Additional Windows runtime notices](zig-windows-runtime.txt), including
  the Lucent/David M. Gay gdtoa, BSD/ISC, Cephes, musl and LLVM attribution
  notices identified by scanning the union of both build-cache inventories.
  The file also preserves the [earlier musl math notices](../docs/z3-native-sbom.md#earlier-exp2-table)
  for the `exp2` table and related comparison sources. The
  [decimal conversion references](../docs/z3-native-sbom.md#decimal-conversion-references)
  include the Go 1.16 and Wuffs credits cited by LLVM libc.

The cache also contains Wine-derived LGPL-tagged interface headers used by
six GUID/property-key compilation units. The exact candidates were checked
against the complete nonzero constant data in separately compiled 0.15.2
objects: none occurred in either executable, and the objects have no code.
The candidate workflow repeats this exclusion check before comparing the
two independent builds. Cache membership alone does not establish that any
particular archive member is retained in the executable.

Zig's compiler runtime and MinGW-w64 sources are available at the pinned
[Zig source tag](https://github.com/ziglang/zig/tree/0.15.2).
The CMake and Ninja tools are build-time tools, not shipped runtime
components. These files preserve the identified upstream top-level and
per-file notices.

The Windows Z3 workflow verifies candidates only. A main push changing
the workflow, notice manifest, shipped notices, this file or the notice
byte policy triggers two independent builds. Both Windows architectures
must run the matching binaries before the workflow signs and verifies
their SPDX inventories. A manual dispatch fails if the release is absent.

Publication remains blocked pending the redistribution audit. The workflow
has no release writer. Signed candidate inventories do not establish build
provenance or authorize downloads. A future release must include all
notices and build provenance, use an immutable tag, and pass independent
download, checksum and attestation verification before a separate reviewed
change can add the exact assets to the production manifest.
