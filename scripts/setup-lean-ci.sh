#!/usr/bin/env bash
# Shared by verification and publish-only release steps. Source this script
# when the toolchain must be available in the same shell.
set -euo pipefail
LEAN_VERSION=4.37.1
LEAN_SHA256=dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1
archive="lean-${LEAN_VERSION}-linux.tar.zst"
test "$(cat lean/lean-toolchain)" = "leanprover/lean4:v${LEAN_VERSION}"
curl -fsSL --retry 3 -o "$RUNNER_TEMP/$archive" "https://github.com/leanprover/lean4/releases/download/v${LEAN_VERSION}/$archive"
echo "${LEAN_SHA256}  $RUNNER_TEMP/$archive" | sha256sum --check
tar --zstd -xf "$RUNNER_TEMP/$archive" -C "$RUNNER_TEMP"
export PATH="$RUNNER_TEMP/lean-${LEAN_VERSION}-linux/bin:$PATH"
echo "$RUNNER_TEMP/lean-${LEAN_VERSION}-linux/bin" >> "$GITHUB_PATH"
