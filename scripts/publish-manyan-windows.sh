#!/usr/bin/env bash
# Publish only the exact binaries pinned by Chisel. Never replace an existing asset.
set -euo pipefail
tag=$(python -c 'import json; print(json.load(open("src/manyan-windows.json"))["releaseTag"])')
version=$(python -c 'import json; print(json.load(open("src/manyan-windows.json"))["version"])')
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
if ! gh release view "$tag" --repo "$GITHUB_REPOSITORY" >/dev/null 2>&1; then
  # Keep a newly created release private until every asset has been verified.
  gh release create "$tag" --repo "$GITHUB_REPOSITORY" --target "$GITHUB_SHA" --draft --prerelease --latest=false \
    --title "Manyan $version Windows native binaries" \
    --notes "Pinned, reproducible MinGW-w64 x64 and arm64 builds; Windows system DLLs only. See src/manyan-windows.json for source commit, compiler and checksums."
fi
# Resume partial releases by adding only missing assets. A mismatched existing
# asset is a hard failure (never silently replace an allegedly pinned binary).
gh release view "$tag" --repo "$GITHUB_REPOSITORY" --json assets,isDraft,targetCommitish > "$dir/release.json"
is_draft=$(python -c 'import json,sys; print(str(json.load(open(sys.argv[1]))["isDraft"]).lower())' "$dir/release.json")
if [[ "$is_draft" == true ]]; then
  notice_ref=$(python -c 'import json,sys; print(json.load(open(sys.argv[1]))["targetCommitish"])' "$dir/release.json")
  [[ "$notice_ref" =~ ^[0-9a-f]{40}$ ]] || { echo 'Draft must identify a fixed commit' >&2; exit 1; }
else
  notice_ref="$tag"
fi
mapfile -t binaries < <(python -c 'import json; print("\n".join(t["name"] for t in json.load(open("src/manyan-windows.json"))["targets"].values()))')
mapfile -t existing < <(python -c 'import json,sys; print("\n".join(a["name"] for a in json.load(open(sys.argv[1]))["assets"]))' "$dir/release.json")
has_asset() { printf '%s\n' "${existing[@]}" | grep -Fxq -- "$1"; }
missing=()
for name in "${binaries[@]}"; do
  if has_asset "$name"; then
    gh release download "$tag" --repo "$GITHUB_REPOSITORY" --pattern "$name" --dir "$dir"
  else
    missing+=("$name")
  fi
done
if (( ${#missing[@]} )); then
  [[ "$is_draft" == true ]] || { echo 'Missing binaries in published Manyan release' >&2; exit 1; }
  python -m venv "$dir/venv"
  "$dir/venv/bin/python" -m pip install --require-hashes -r scripts/zig-requirements.txt
  "$dir/venv/bin/python" scripts/build-manyan-windows.py --out-dir "$dir/build"
  for name in "${missing[@]}"; do cp "$dir/build/$name" "$dir/$name"; done
fi
python scripts/build-manyan-windows.py --verify-only --out-dir "$dir"
for name in "${missing[@]}"; do
  gh release upload "$tag" --repo "$GITHUB_REPOSITORY" "$dir/$name"
done
for path in licenses/manyan.txt licenses/mingw-w64.txt licenses/zig.txt licenses/README.md; do
  name=${path##*/}
  # Verify the notices from the release's own revision, not the current
  # checkout: unrelated Z3 notice updates must not invalidate a Manyan release.
  mkdir -p "$dir/notices"
  gh api -H 'Accept: application/vnd.github.raw+json' "repos/$GITHUB_REPOSITORY/contents/$path?ref=$notice_ref" > "$dir/notices/$name"
  if has_asset "$name"; then
    gh release download "$tag" --repo "$GITHUB_REPOSITORY" --pattern "$name" --dir "$dir"
    cmp "$dir/notices/$name" "$dir/$name"
  else
    [[ "$is_draft" == true ]] || { echo 'Missing notice in published Manyan release' >&2; exit 1; }
    gh release upload "$tag" --repo "$GITHUB_REPOSITORY" "$dir/notices/$name"
  fi
done
if [[ "$is_draft" == true ]]; then
  gh release edit "$tag" --repo "$GITHUB_REPOSITORY" --draft=false --prerelease --latest=false
fi
