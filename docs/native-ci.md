# Native CI coverage

`check` remains the required aggregate status. Every PR still runs the Node
version matrix (typecheck and tests), Changeset validation, and the existing Lean
policy. For native tests, the default is full coverage: Linux x64/ARM64,
macOS x64/ARM64 and Windows x64/ARM64, including both independent Linux
reproductions of Windows Manyan and execution of the exact verified build.
Unix Manyan and Z3 use one job per architecture, with shared checkout and Node
setup; Unix does not depend on the Windows build. Windows retains native
Manyan and the Z3 lifecycle fixture. Main pushes and manual dispatches always
run the full matrix.

A PR can omit the dedicated native platform jobs only if its entire diff consists of reviewed
non-runtime paths: selected existing Markdown documentation, regular changeset
prose, regular license notices, or a version-only change to the matching root
package and lockfile. All publication scripts/workflows and Actions lockfile
changes require full coverage. Added or deleted fixed paths, executable modes,
symlinks, submodules and unknown paths also fail closed. Changes to any dependency (including development
dependencies), source, tests, build scripts, toolchain pins, or unclassified
files run all native jobs. The policy deliberately does not infer independence
between Manyan and SMT: the SMT tests also exercise the Manyan fallback.
Publication-specific validation and release gates are separate and unchanged.

The planner checks the PR merge checkout against its base SHA, using both sides
of renames, and uses the policy already on the base branch. Empty or unavailable
diffs, missing base policy, and invalid package metadata run the full matrix.
The aggregate check accepts native skips only when the successful planner
explicitly says no dedicated native platform jobs are required; failure, cancellation,
unexpected skips and missing outputs fail the check. A policy change itself
requires the full matrix. The regular test matrix and publication validation
are never replaced by this optimization.

Full Unix coverage uses two macOS runner allocations instead of four, reducing
runner contention without removing either solver's tests. Exact savings depend
on queue time; metadata-only PRs avoid the dedicated platform runner allocations,
not the ordinary Node matrix. That matrix still prepares Manyan and executes
its existing native tests; no standard test is disabled.
