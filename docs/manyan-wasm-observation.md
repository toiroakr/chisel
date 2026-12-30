# Manyan 0.38.2 WASM observation

This is a read-only experiment for the licensing inventory (#543). The
upstream build job of Manyan 0.33.2 recorded Emscripten 7.0.0 and OCI index digest
`sha256:6bd7aef93408b10bf7b36642cb7c91119b302f720b9ec2d20439f73cf07fe894`,
and the same image reproduces 0.38.2. The AMD64 manifest is pinned separately. The script checks actual installed
revision and six notice files, exact upstream C inputs at commit
`dfffbf1244656137db61029758a6ca32bcaa7fd1`, and the published npm archive and
individual WASM, glue and license bytes before running the reviewed compiler
command. Both matrix jobs use separate GitHub-hosted containers with read-only
repository permissions and no publishing credentials; no PR-supplied command
or source URL is used as an input parameter.

The baseline must match the published WASM and glue lengths and SHA-256.
The second job additionally requests the linker trace and map, and must
independently produce the same published bytes. Logs and the map are evidence
of that invocation only; selected archive members, dead-code elimination,
inline material and applicable notices still require examination. A mismatch
or failed build is a diagnostic failure, not a successful reproduction.

Only structured observations, compile logs and the linker map are uploaded.
No rebuilt executable or package is distributed, attested, or added to the
production manifest. This experiment does not establish upstream provenance,
complete attribution or legal clearance.

## Reading the linker evidence

The build selects 241 distinct archive members in the linker trace and 228
in the pre-Binaryen map. A link-map observation records both sorted lists per archive
and hashes the raw compiler log and map. It rejects an empty or unexpected
archive set, a change in either count per archive, or mapped members outside
the trace. Malformed archive entries and multiple origins for a single
archive name also fail. The SHA-256 of the member lists (compact, key-sorted
JSON) must match the pinned digest
so a same-count substitution is detected. These lists identify selected
objects by name. They cannot determine which bytes survive optimization or
which headers contributed inline code.
