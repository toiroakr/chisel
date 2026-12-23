#!/usr/bin/env bash
# Verify a specific immutable tag (read-only); allow time for GitHub propagation.
set -euo pipefail
tag="${1:?exact package release tag required}"
repo="${GITHUB_REPOSITORY:?repository required}"
for attempt in {1..12}; do
  # Each command must return before the bounded retry can advance.
  if timeout --kill-after=5s 45s gh release verify "$tag" --repo "$repo"; then exit 0; fi
  if [ "$attempt" -lt 12 ]; then sleep 10; fi
done
exit 1
