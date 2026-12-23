#!/usr/bin/env bash
# Reproduce the pinned candidate before signing it; never attest a download alone.
set -euo pipefail
dir="${RUNNER_TEMP:?}/manyan-candidate"
mkdir -p "$dir"
tag=$(python -c 'import json; print(json.load(open("src/manyan-windows.json"))["releaseTag"])')
mapfile -t binaries < <(python -c 'import json; print("\n".join(t["name"] for t in json.load(open("src/manyan-windows.json"))["targets"].values()))')
published=false
if gh api "repos/$GITHUB_REPOSITORY/releases/tags/$tag" > "$dir/release.json" 2> "$dir/error"; then
  if python -c 'import json,sys; sys.exit(json.load(open(sys.argv[1]))["draft"])' "$dir/release.json"; then
    published=true
    python -c 'import json,sys; assert json.load(open(sys.argv[1]))["immutable"] is True' "$dir/release.json"
    gh release verify "$tag" --repo "$GITHUB_REPOSITORY"
    mkdir -p "$dir/published"
    for name in "${binaries[@]}"; do
      gh release download "$tag" --repo "$GITHUB_REPOSITORY" --pattern "$name" --dir "$dir/published"
      gh release verify-asset "$tag" "$dir/published/$name" --repo "$GITHUB_REPOSITORY"
    done
    python scripts/build-manyan-windows.py --verify-only --out-dir "$dir/published"
    verified=true
    for name in "${binaries[@]}"; do
      if ! gh attestation verify "$dir/published/$name" --repo "$GITHUB_REPOSITORY" \
        --signer-workflow "$GITHUB_REPOSITORY/.github/workflows/release.yml" --source-ref refs/heads/main; then
        verified=false
      fi
    done
    if "$verified"; then
      cp "$dir/published/"*.exe "$dir/"
      echo "published=true" >> "$GITHUB_OUTPUT"
      echo "attest=false" >> "$GITHUB_OUTPUT"
      exit 0
    fi
  fi
elif ! grep -q 'HTTP 404' "$dir/error"; then
  cat "$dir/error" >&2
  exit 1
fi
python -m venv "$dir/venv"
"$dir/venv/bin/python" -m pip install --require-hashes -r scripts/zig-requirements.txt
ZIG_GLOBAL_CACHE_DIR="$dir/zig-global" ZIG_LOCAL_CACHE_DIR="$dir/zig-local" \
  "$dir/venv/bin/python" scripts/build-manyan-windows.py --out-dir "$dir"
if "$published"; then
  for name in "${binaries[@]}"; do cmp "$dir/published/$name" "$dir/$name"; done
fi
echo "published=$published" >> "$GITHUB_OUTPUT"
echo "attest=true" >> "$GITHUB_OUTPUT"
