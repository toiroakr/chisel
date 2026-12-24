#!/usr/bin/env bash
set -euo pipefail

npm run version-packages

current="$(gh api "repos/$GITHUB_REPOSITORY/git/ref/heads/main" --jq .object.sha)"
if [[ ! "$current" =~ ^[0-9a-f]{40}$ || "$current" != "$GITHUB_SHA" ]]; then
  echo "::error::main changed during release PR generation. Inspect changeset-release/main before merging." >&2
  exit 1
fi
