#!/usr/bin/env bash
# Shared by verification and publish-only release steps. Source this script
# when the toolchain must be available in the same shell.
set -euo pipefail
LEAN_VERSION=4.36.0
LEAN_SHA256=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
archive="lean-${LEAN_VERSION}-linux.tar.zst"
test "$(cat lean/lean-toolchain)" = "leanprover/lean4:v${LEAN_VERSION}"
curl -fsSL --retry 3 -o "$RUNNER_TEMP/$archive" "https://github.com/leanprover/lean4/releases/download/v${LEAN_VERSION}/$archive"
echo "${LEAN_SHA256}  $RUNNER_TEMP/$archive" | sha256sum --check
tar --zstd -xf "$RUNNER_TEMP/$archive" -C "$RUNNER_TEMP"
export PATH="$RUNNER_TEMP/lean-${LEAN_VERSION}-linux/bin:$PATH"
echo "$RUNNER_TEMP/lean-${LEAN_VERSION}-linux/bin" >> "$GITHUB_PATH"
