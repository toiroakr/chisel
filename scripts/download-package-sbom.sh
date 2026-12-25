#!/usr/bin/env bash
set -euo pipefail
[[ ${VERSION:-} =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] || exit 1
output="${RUNNER_TEMP:?}/package-sbom"
retry_delay=30
retries_left=30

fetch() {
  local url=$1 target=$2 limit=$3 timeout=$4 status rc
  while true; do
    rc=0
    status=$(curl -q --fail-with-body --silent --show-error --proto '=https' --connect-timeout 20 \
      --max-time "$timeout" --max-filesize "$limit" --write-out '%{http_code}' \
      --output "$target.part" "$url") || rc=$?
    if [[ $rc == 0 && $status == 200 ]]; then
      mv -- "$target.part" "$target"
      return 0
    fi
    rm -f -- "$target.part"
    # The registry can return 404 for minutes after npm reports publication.
    if [[ $rc != 22 || $status != 404 || $retries_left == 0 ]]; then
      echo "Cannot fetch $url (HTTP $status, curl $rc)" >&2
      return 1
    fi
    echo "Waiting for $url to appear on npm ($((retries_left * retry_delay))s left)" >&2
    retries_left=$((retries_left - 1))
    sleep "$retry_delay"
  done
}

fetch "https://registry.npmjs.org/@toiroakr%2fchisel/$VERSION" "$output/registry.json" 1048576 90
fetch "https://registry.npmjs.org/@toiroakr/chisel/-/chisel-$VERSION.tgz" "$output/chisel-$VERSION.tgz" 67108864 120

# npm audit must fetch and verify its own bundles, even after this availability check.
fetch "https://registry.npmjs.org/-/npm/v1/attestations/@toiroakr%2fchisel@$VERSION" "$output/attestation-probe.json" 4194304 60
rm -- "$output/attestation-probe.json"
