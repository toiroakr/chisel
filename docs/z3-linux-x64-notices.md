# Linux x64 Z3 comparison objects

The upstream [wheel build](https://github.com/Z3Prover/z3/blob/z3-5.5.0/.github/workflows/release.yml#L400-L435)
uses a mutable manylinux_2_28 image. The pinned CLI has no compilation-unit
evidence comparable to [Linux ARM64](z3-linux-arm64-notices.md). Its ELF
comment names Red Hat GCC 8.5.0-30 and 14.2.1-11. We used these as leads
for a comparison against AlmaLinux 8.10 objects.

## Reproduce the comparison

The [read-only workflow](../.github/workflows/z3-linux-runtime.yml)
replays the binary comparisons below on relevant pull requests or manual
dispatch. It checks the pinned wheel, executable, three binary RPMs, two source RPMs
and packaged notice. It extracts selected members to memory without running
the CLI or installing any RPM. The JSON artifact records the source commit,
hashes of the wheel, executable, three binary RPMs, extracted objects and
packaged notice, plus addresses, offsets, relocation fields and resulting
digests. It contains no executable bytes. The workflow fails if either
source RPM digest or the notice comparison differs. Check the workflow
result for those checks. The JSON omits the source RPM digests and the
comparison result.

For a local replay, use Python 3.11 or newer with pyelftools 0.32, curl
and bsdtar. Use an empty directory for the first download.

```sh
inputs=$(mktemp -d)
python3 scripts/z3_linux_x64.py "$inputs" --fetch > "$inputs/ranges.json"
Z3_AUDIT_INPUTS="$inputs" python3 scripts/test_z3_linux_x64.py -v
```

Omit `--fetch` to repeat the comparison offline. Expect 11 ranges covering
431 bytes and 21 relocations, including three relaxed loads. For each of
the six functions, compare the name, address, offset, size and digest
with the corresponding `unattributedFunctions` record in the managed
Unix SPDX observation. Compare the entire report before adding the
workflow commit with `z3ObjectComparison` in that observation.
The x64 command also replays the source comparison before emitting the
same object report. An existing offline cache needs one run with
`--fetch` to obtain `glibc.src.rpm` and `gcc.src.rpm`.

The comparison reconstructs all 13 sections of the supplement. It reads
seven leading glibc comments, the GCC startup comment, both C++ preambles
and the three complete license texts. The source of the nonshared C++
wrapper is the new-file hunk for `libstdc++-v3/src/nonshared17/eh_call.cc`
in `gcc14-libstdc++-compat.patch`. The check requires its include of
`../../libsupc++/eh_call.cc` and reads the included file from the GCC
tarball. It compares the two source URLs and ordered section bytes with
the packaged supplement. The audit does not install packages or run RPM
specs, patches or extracted code. It cannot establish which distribution
patches were applied in the original build.

Check the binary RPMs against the respective BaseOS and AppStream
primary metadata. Extract the objects without installing either RPM.
The matching versioned source RPMs are comparison inputs as well.

| RPM | SHA-256 |
| --- | --- |
| [glibc-devel](https://repo.almalinux.org/almalinux/8/BaseOS/x86_64/os/Packages/glibc-devel-2.28-251.el8_10.55.1.x86_64.rpm) | `42e1c480cfc1f9910b88630749e1a356fae66c17c94e78943a1967473bb88e1d` |
| [glibc source](https://repo.almalinux.org/vault/8.10/BaseOS/Source/Packages/glibc-2.28-251.el8_10.55.1.src.rpm) | `0e53795ccb8652739d6ea35eb66008de665672e900e2b523e98c0fcc245d6bc0` |
| [gcc-toolset-14-libstdc++-devel](https://repo.almalinux.org/almalinux/8/AppStream/x86_64/os/Packages/gcc-toolset-14-libstdc%2B%2B-devel-14.2.1-11.el8_10.x86_64.rpm) | `a5306cbaa5f3223de9320374aeac00dbddee817e11bab3c8217e33a131eca0a1` |
| [GCC source](https://repo.almalinux.org/vault/8.10/AppStream/Source/Packages/gcc-toolset-14-gcc-14.2.1-11.el8_10.src.rpm) | `0131355464ff7b4958d0d668b3166e05c95c9d0bc4af243ff580a10b78b123eb` |

Use the symbol sizes and addresses in the Linux x64 Z3 observation for
CLI SHA-256 `da6ff4e0768c4deb4fff02b9feb77d7f0a300fcef85dccb96dff896330e874fa`.
Compare each function with its object bytes after applying these relocations.

| Object | Symbols | Bytes | Relocations |
| --- | --- | ---: | ---: |
| `crt1.o` | `_start`, `_dl_relocate_static_pie` | 52 | 4 |
| `libc_nonshared.a(elf-init.oS)` | `__libc_csu_init`, `__libc_csu_fini` | 106 | 3 |
| `libc_nonshared.a(pthread_atfork.oS)` | `__pthread_atfork` | 16 | 2 |
| `libstdc++_nonshared.a(eh_call.o)` | `__cxa_call_terminate` | 51 | 3 |

Resolve PC32 and PLT32 from defined ELF symbols or the PLT slots
in relocation order. Use the GOT entry for `__libc_start_main`.
For the three relaxed REX_GOTPCRELX loads in `_start`, encode the
immediate moves of the resolved fini, init and main addresses into the
same registers. All 225 bytes matched without masking any fields.

## Startup sections

Use the 64-bit `crtbegin.o` from the
[GCC 14 toolset RPM](https://repo.almalinux.org/almalinux/8/AppStream/x86_64/os/Packages/gcc-toolset-14-gcc-14.2.1-11.el8_10.x86_64.rpm)
with SHA-256 `336def96706bc74cfacb9866a9f7d8dbafc479983ff261cba745800ad4216a58`.
Use `usr/lib64/crti.o` and `usr/lib64/crtn.o` from glibc-devel above.

| Object | Section | Address | Bytes | Relocations |
| --- | --- | --- | ---: | ---: |
| crtbegin.o | .text | 0x69f800 | 166 | 8 |
| crti.o | .init | 0x417000 | 22 | 1 |
| crtn.o | .init | 0x417016 | 5 | 0 |
| crti.o | .fini | 0x19cc960 | 8 | 0 |
| crtn.o | .fini | 0x19cc968 | 5 | 0 |

Compare the complete executable sections. In `crtbegin.o` verify the
offsets of `deregister_tm_clones`, `register_tm_clones`,
`__do_global_dtors_aux` and `frame_dummy` against the linked addresses.
Their symbol sizes are zero. Resolve the empty clone table to
`__TMC_END__` and BSS to `completed.0`. Use the GOT slots for the ITM
and profiling hooks. Apply each PC-relative relocation with its recorded
addend. All 206 additional bytes match, including all of .init and .fini.
These section comparisons leave the signed function inventory unchanged.

## Scope of the supplement

The [supplement](../licenses/z3-linux-x64-runtime.txt) preserves seven
glibc headers including both the init-array wrapper and its included
source, plus `sysdeps/x86_64/crti.S` and `sysdeps/x86_64/crtn.S`.
It also preserves the `libgcc/crtstuff.c` header, the distribution patch's nonshared wrapper
and the included libsupc++ header from `eh_call.cc`, plus COPYING.LIB,
COPYING3 and COPYING.RUNTIME. The comparison supports carrying these
notices. It cannot uniquely establish original source versions, complete
linkage or exception applicability. The signed observation continues to
list the six ranges as `unattributedFunctions`.
