#!/usr/bin/env bash
# Publish only the exact binaries pinned by Chisel. Never replace an existing asset.
set -euo pipefail
tag=$(python -c 'import json; print(json.load(open("src/manyan-windows.json"))["releaseTag"])')
version=$(python -c 'import json; print(json.load(open("src/manyan-windows.json"))["version"])')
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
candidate="${RUNNER_TEMP:?}/manyan-candidate"
python scripts/build-manyan-windows.py --verify-only --out-dir "$candidate"
mapfile -t binaries < <(python -c 'import json; print("\n".join(t["name"] for t in json.load(open("src/manyan-windows.json"))["targets"].values()))')
notices=(licenses/manyan.txt licenses/mingw-w64.txt licenses/zig.txt licenses/README.md)
verify_provenance() {
  local path=$1
  shift
  GH_TOKEN="${ATTESTATION_TOKEN:?}" gh attestation verify "$path" --repo "$GITHUB_REPOSITORY" \
    --signer-workflow "$GITHUB_REPOSITORY/.github/workflows/release.yml" --source-ref refs/heads/main "$@"
}
verify_published() {
  gh release verify "$tag" --repo "$GITHUB_REPOSITORY"
  mkdir -p "$dir/published"
  for name in "${binaries[@]}"; do
    gh release download "$tag" --repo "$GITHUB_REPOSITORY" --pattern "$name" --dir "$dir/published"
    cmp "$candidate/$name" "$dir/published/$name"
    gh release verify-asset "$tag" "$dir/published/$name" --repo "$GITHUB_REPOSITORY"
    verify_provenance "$dir/published/$name"
  done
  for path in "${notices[@]}"; do
    name=${path##*/}
    gh release download "$tag" --repo "$GITHUB_REPOSITORY" --pattern "$name" --dir "$dir/published"
    # The original notice belongs to the immutable tag, not a later README edit.
    gh release verify-asset "$tag" "$dir/published/$name" --repo "$GITHUB_REPOSITORY"
  done
}
if gh api "repos/$GITHUB_REPOSITORY/releases/tags/$tag" > "$dir/release.json" 2> "$dir/error"; then
  if python -c 'import json,sys; sys.exit(json.load(open(sys.argv[1]))["draft"])' "$dir/release.json"; then
    python -c 'import json,sys; assert json.load(open(sys.argv[1]))["immutable"] is True' "$dir/release.json"
    verify_published
    exit 0
  fi
elif ! grep -q 'HTTP 404' "$dir/error"; then
  cat "$dir/error" >&2
  exit 1
fi
# A new or resumed draft must be protected before it becomes public.
GH_TOKEN="${IMMUTABILITY_TOKEN:?}" gh api "repos/$GITHUB_REPOSITORY/immutable-releases" \
  --header 'X-GitHub-Api-Version: 2026-03-10' | python -c 'import json,sys; assert json.load(sys.stdin)["enabled"] is True'
if ! gh release view "$tag" --repo "$GITHUB_REPOSITORY" >/dev/null 2> "$dir/error"; then
  if ! grep -Eiq 'release not found|HTTP 404' "$dir/error"; then
    cat "$dir/error" >&2
    exit 1
  fi
  gh release create "$tag" --repo "$GITHUB_REPOSITORY" --target "$GITHUB_SHA" --draft --prerelease --latest=false \
    --title "Manyan $version Windows native binaries" \
    --notes "Pinned, reproducible MinGW-w64 x64 and arm64 builds; Windows system DLLs only. See src/manyan-windows.json for source commit, compiler and checksums."
fi
gh release view "$tag" --repo "$GITHUB_REPOSITORY" --json assets,isDraft > "$dir/release.json"
python -c 'import json,sys; assert json.load(open(sys.argv[1]))["isDraft"] is True' "$dir/release.json"
mapfile -t existing < <(python -c 'import json,sys; print("\n".join(a["name"] for a in json.load(open(sys.argv[1]))["assets"]))' "$dir/release.json")
has_asset() { printf '%s\n' "${existing[@]}" | grep -Fxq -- "$1"; }
# Do not overwrite completed assets. Download every new or existing asset
# and compare it against the attested candidate or exact notice before publishing.
for name in "${binaries[@]}"; do
  verify_provenance "$candidate/$name" --source-digest "$GITHUB_SHA"
  if ! has_asset "$name"; then
    gh release upload "$tag" --repo "$GITHUB_REPOSITORY" "$candidate/$name"
  fi
  gh release download "$tag" --repo "$GITHUB_REPOSITORY" --pattern "$name" --dir "$dir"
  cmp "$candidate/$name" "$dir/$name"
done
for path in "${notices[@]}"; do
  name=${path##*/}
  if ! has_asset "$name"; then
    gh release upload "$tag" --repo "$GITHUB_REPOSITORY" "$path"
  fi
  gh release download "$tag" --repo "$GITHUB_REPOSITORY" --pattern "$name" --dir "$dir"
  cmp "$path" "$dir/$name"
done
GH_TOKEN="${IMMUTABILITY_TOKEN:?}" gh api "repos/$GITHUB_REPOSITORY/immutable-releases" \
  --header 'X-GitHub-Api-Version: 2026-03-10' | python -c 'import json,sys; assert json.load(sys.stdin)["enabled"] is True'
gh release edit "$tag" --repo "$GITHUB_REPOSITORY" --draft=false --prerelease --latest=false
verify_published
