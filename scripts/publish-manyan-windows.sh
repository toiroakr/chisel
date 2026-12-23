#!/usr/bin/env bash
# Publish only the exact binaries pinned by Chisel. Never replace an existing asset.
set -euo pipefail
tag=$(python -c 'import json; print(json.load(open("src/manyan-windows.json"))["releaseTag"])')
version=$(python -c 'import json; print(json.load(open("src/manyan-windows.json"))["version"])')
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
if gh release view "$tag" --repo "$GITHUB_REPOSITORY" >/dev/null 2>&1; then
  gh release download "$tag" --repo "$GITHUB_REPOSITORY" --pattern 'manyan-*.exe' --dir "$dir"
  python scripts/build-manyan-windows.py --verify-only --out-dir "$dir"
else
  python -m venv "$dir/venv"
  "$dir/venv/bin/python" -m pip install --require-hashes -r scripts/zig-requirements.txt
  "$dir/venv/bin/python" scripts/build-manyan-windows.py --out-dir "$dir"
  gh release create "$tag" --repo "$GITHUB_REPOSITORY" --target "$GITHUB_SHA" --prerelease --latest=false \
    --title "Manyan $version Windows native binaries" \
    --notes "Pinned, reproducible MinGW-w64 x64 and arm64 builds; Windows system DLLs only. See src/manyan-windows.json for source commit, compiler and checksums." \
    "$dir"/manyan-*.exe licenses/manyan.txt licenses/mingw-w64.txt licenses/zig.txt licenses/README.md
fi
