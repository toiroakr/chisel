# Windows Manyan selected archive evidence

The existing Windows Manyan tag is immutable. Do not mutate or replace any of
its assets. This opt-in **audit-only** command records stronger evidence for
issue #543; it does not change the manifest, build flags, normal release
workflow, or authorize distribution of a new tag.

On a Linux x64 host, install the hash-pinned Zig requirements into a clean venv
and run the existing builder with a fresh evidence directory:

```sh
python -m venv /tmp/manyan-audit-venv
/tmp/manyan-audit-venv/bin/python -m pip install --require-hashes -r scripts/zig-requirements.txt
ZIG_GLOBAL_CACHE_DIR=/tmp/manyan-audit-cache ZIG_LOCAL_CACHE_DIR=/tmp/manyan-audit-local \
  /tmp/manyan-audit-venv/bin/python scripts/build-manyan-windows.py \
  --out-dir /tmp/manyan-audit-candidates --audit-dir /tmp/manyan-audit-evidence
```

The compiler uses its usual exact pinned individually hash-pinned source files and patch. The
audit captures the actual linker arguments from the verbose driver, then
replays that command in the same build directory with a new filename, a map
and the linker's verbose member-selection output. For each architecture the original and replayed EXEs must match each other
byte-for-byte and match the manifest. The parser requires the exact
observed static archive-member set and resolving symbols, checks the source
pins for selected MinGW units, and reproduces the supplemental notice file.
Unknown/duplicate members, changed source/notice bytes and missing evidence
are failures. The normal non-audit build path is unchanged.

For both architectures the actual verbose relink and original build matched
the published SHA-256s (x64 `6886ad7067e68249eb80eafc53c2e907fa679c1ab80105264f68c26ed3a170ee`;
ARM64 `1352fc909db8f6ea8b033b6abd3c06dd73136200603d6d4d0e1b0c49cd5ad5e1`).
The selected inventory contains 59/56 MinGW archive members on x64/ARM64 plus
one zigc and one compiler_rt member each. The ambiguous `misc.obj` is resolved
by its trigger `__Balloc_D2A` and gdtoa map symbols, rather than merely
assuming its basename identifies the source. No GUID/UUID/Wine/winpthread
archive member was selected in the observed traces. Import libraries and the
direct objects (including crt2) are not treated as selected static archive
members.

Read the map and full link trace in the evidence directory. A selected object
can still contain discarded sections. Absence of an archive member is not
by itself evidence that no header-derived code/data was used. The
[version-specific supplemental notices](../licenses/zig-0.17.1-manyan-mingw-selected.txt)
are full relevant source comment blocks from the pinned selected MinGW units,
not a complete license inventory. Direct CRT, all applicable headers (including
the GCC-derived stdarg exception), Zig c/compiler_rt and other required notices
remain separate audit obligations. A release must preserve every applicable
notice and pass the license, reproducibility, native execution, immutable
release and provenance gates; this optional evidence generator alone does not
satisfy those conditions.


## Direct CRT and Zig runtime evidence

The second fresh hash-pinned build/relink observed the same exact binary
digests. The linker map includes 30 direct CRT entries on each architecture,
11/15 Zig c entries, and 264/73 compiler_rt entries (x64/ARM64). The audit
pins sorted records for `crt2.obj`, `zigc:zigc_zcu.obj` and
`compiler_rt:compiler_rt_zcu.obj`, including aliases, section offsets and
virtual addresses. Other objects are outside this fingerprint. The full
map is retained for inspection. Two independent replicas from CI
run 51366304315 and two diagnostic replicas from run 51380026866 showed
different compiler_rt anonymous names on otherwise identical map records:
11 x64 and 7 ARM64 anonymous IDs differed by exactly 2**28. Independent
local exact-byte builds compared with CI run 51446908679 also showed a
uniform 3 * 2**26 offset for the same 11/7 identifiers; every low 26-bit
ordinal, both addresses, and every other runtime record matched. The
fingerprint removes the uniform high namespace of decimal 32-bit
`__anon_N` identifiers in compiler_rt, rejects mixed namespaces, and
preserves the low 26 bits, addresses, and multiplicity. This is an
empirical relabeling rule, not a claim about upstream intern-pool encoding.
The pinned fingerprints remain unchanged. Raw names and map files remain
in the audit artifact. Changes to the pinned records fail closed. Exact EXE digests, selected archive
members, and pinned source hashes remain mandatory. Examples include crt2 mainCRTStartup and compiler_rt sqrt,
sin, cos, log and exp on both architectures. The compiler_rt sources
explicitly identify musl ports; the full version-specific wheel
`lib/libc/musl/COPYRIGHT` is retained unchanged. Source digests also pin
the observed direct CRT source, Zig c and compiler_rt entry points and
conservative set of 18 musl port sources, without claiming every one is
linked or all inlined dependencies are identified.

The GCC-derived stdarg header is included in the pinned Zig 0.17.1 wheel (under the installed ziglang library). It contains a
special exception referring specifically to GCC; the actual driver
reported Clang 22.1.8. Its exact notice and the direct CRT public-domain
comment are preserved, but no legal inference that the exception applies
to every output is made. Header use/retention and all other applicable
per-file notices remain under review. Existing immutable assets must not
be modified; any corrected release requires the full publication gate.
