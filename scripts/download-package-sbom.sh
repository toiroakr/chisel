#!/usr/bin/env bash
# Fetch the two inputs only. Signature, provenance and digest checks run once.
set -euo pipefail
[[ ${VERSION:-} =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] || exit 1
output="${RUNNER_TEMP:?}/package-sbom"

fetch() {
  local url=$1 target=$2 limit=$3 timeout=$4 attempt status rc
  for attempt in {1..6}; do
    rc=0
    status=$(curl -q --fail --silent --show-error --proto '=https' --connect-timeout 20 \
      --max-time "$timeout" --max-filesize "$limit" --write-out '%{http_code}' \
      --output "$target.part" "$url") || rc=$?
    if [[ $rc == 0 && $status == 200 ]]; then
      mv -- "$target.part" "$target"
      return 0
    fi
    rm -f -- "$target.part"
    # The registry can return 404 immediately after npm reports publication.
    if [[ $rc != 22 || $status != 404 || $attempt == 6 ]]; then
      echo "Cannot fetch $url (HTTP $status, curl $rc)" >&2
      return 1
    fi
    echo "Waiting for $url to appear on npm (attempt $attempt of 6)" >&2
    sleep 10
  done
}

fetch "https://registry.npmjs.org/@toiroakr%2fchisel/$VERSION" "$output/registry.json" 1048576 90
fetch "https://registry.npmjs.org/@toiroakr/chisel/-/chisel-$VERSION.tgz" "$output/chisel-$VERSION.tgz" 67108864 120
