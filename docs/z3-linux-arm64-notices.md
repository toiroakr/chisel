# Linux ARM64 Z3 runtime notices

The upstream Z3 5.5.0 Linux ARM64 wheel includes a CLI with SHA-256
`61a9fdcb995c7d0a8f63d9afed24bf60415362458c24a6ba19b9d4678aadb59a`.
The [supplement](../licenses/z3-linux-arm64-runtime.txt) preserves the
leading comments of eight source files and three accompanying license files.
The executable contains matching code even though it also imports shared
libraries. Chisel retrieves the CLI from the upstream wheel.

## Reproduce the comparison

The [read-only workflow](../.github/workflows/z3-linux-runtime.yml) checks
the pinned wheel, toolchain and packaged notice. It downloads the eleven
[comparison files](#source-references) at fixed revisions, checks each
complete file against its SHA-256 and compares all sections in order.
It reads the objects without executing the CLI or toolchain.
To repeat the comparison locally, use
Python 3.11 or newer with pyelftools 0.32, curl and bsdtar.

```sh
inputs=$(mktemp -d)
python3 scripts/z3_linux_arm64.py "$inputs" --fetch > "$inputs/ranges.json"
Z3_AUDIT_INPUTS="$inputs" python3 scripts/test_z3_linux_arm64.py -v
```

Omit `--fetch` for an offline replay. Expect 13 disjoint ranges covering
480 bytes and 36 relocations. Compare the seven functions below with
the managed Unix SPDX observation. The six other ranges cover startup
and finalization code. The JSON artifact records the wheel, executable, object, toolchain and
notice hashes alongside the ranges. Check the workflow result for the
source comparisons. The JSON omits the eleven source file hashes.
Matching ranges do not establish the original build environment or
the redistribution terms for the entire executable.

Use the x86_64 host, aarch64-none-linux-gnu target archive from
[Arm GNU Toolchain 13.3.rel1](https://gitlab.arm.com/tooling/gnu-toolchains-for-arm/-/tree/releases/13.3.rel1).
The archive SHA-256 is
`322f0b4482fc0d9fa0bb468134841f08d8c554c54ff5aa29a13a7a24bf7e1eb5`.
Use `aarch64-none-linux-gnu/libc/usr/lib64` for the startup and glibc
objects, and `lib/gcc/aarch64-none-linux-gnu/13.3.1` for libgcc.

| Object or archive member | Symbol | Bytes | Relocations |
| --- | --- | ---: | ---: |
| crt1.o | `_start` | 60 | 5 |
| crt1.o | `_dl_relocate_static_pie` | 4 | 0 |
| libc_nonshared.a (pthread_atfork.oS) | `__pthread_atfork` | 12 | 3 |
| libgcc.a (lse-init.o) | `init_have_lse_atomics` | 36 | 3 |
| libgcc.a (ldadd_4_3.o) | `__aarch64_ldadd4_rel` | 48 | 2 |
| libgcc.a (swp_1_4.o) | `__aarch64_swp1_acq_rel` | 44 | 2 |
| libgcc.a (ldadd_4_4.o) | `__aarch64_ldadd4_acq_rel` | 48 | 2 |

For each symbol, compare the object section with the file-backed code at
the linked symbol's address. Apply the object's RELA records to its copy
of the bytes. Use the linked addresses of `main`, `__dso_handle` and
`__aarch64_have_lse_atomics`. For section-relative references, resolve
the local startup label within `_start` and the flag at offset zero
of the initialization object's BSS. Resolve each external branch through
the matching jump slot in `.rela.plt`. Check that the PLT entry loads
the addressed GOT slot for that symbol.

The comparison applied all 17 relocations, including a page-relative
relocation whose encoded bits happened to remain unchanged. All 252 bytes
matched after relocation. No instruction bytes were masked or excluded.
The seven function ranges also match DWARF compilation units. This is a
comparison against a candidate archive. It cannot identify the precise
upstream build or establish complete runtime or exception coverage.

## Startup sections

Four symbols in the linked CLI have zero size: `deregister_tm_clones`,
`register_tm_clones`, `__do_global_dtors_aux` and `frame_dummy`.
Use the full executable section of the comparison object rather than
inferring a function length from adjacent labels. Check each symbol
address against its object offset. Verify the ELF section and load
segment both map the range to the same file bytes.

| Object | Section | Address | Bytes | Relocations |
| --- | --- | --- | ---: | ---: |
| crtbegin.o | .text | 0x4a43a0 | 164 | 15 |
| crti.o | .text | 0x4a4384 | 20 | 3 |
| crti.o | .init | 0x412e00 | 16 | 1 |
| crtn.o | .init | 0x412e10 | 8 | 0 |
| crti.o | .fini | 0x157519c | 12 | 0 |
| crtn.o | .fini | 0x15751a8 | 8 | 0 |

Use `crtbegin.o` from the libgcc directory and `crti.o` and `crtn.o`
from the startup directory above. Resolve the empty clone table to
`__TMC_END__`, BSS to `completed.0` and the local call to `call_weak_fn`.
Use the GOT slots for the ITM and profiling hooks, and the PLT stub
for the branch to `__gmon_start__`. The 19 relocations reproduced
228 additional bytes, including all of .init and .fini. The signed
`z3ObjectComparison` observation includes these ranges alongside the
seven functions. Only the functions have the reviewed DWARF mapping.

## Source references

The [release notes](https://gitlab.arm.com/tooling/gnu-toolchains-for-arm/-/blob/releases/13.3.rel1/release_notes.md)
identify the following comparison sources.

- [glibc](https://github.com/bminor/glibc/tree/c8cb4d2b86ece572793e31a3422ea29e88d77df5):
  `csu/static-reloc.c`, `sysdeps/aarch64/start.S`,
  `sysdeps/pthread/pthread_atfork.c`, `sysdeps/aarch64/crti.S`,
  `sysdeps/aarch64/crtn.S` and `COPYING.LIB`.
  All these source headers except `csu/static-reloc.c` contain additional linking text.
- [GCC](https://github.com/gcc-mirror/gcc/tree/7da2f895bd3294cc3f6bd202c73bce78d71c73bf):
  `libgcc/config/aarch64/lse-init.c`, `libgcc/config/aarch64/lse.S`,
  `libgcc/crtstuff.c`, `COPYING3` and `COPYING.RUNTIME`.

The comparison applies to the specific ARM64 executable above. The x64
wheel and the Windows candidates require their own evidence.
