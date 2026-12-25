set -euo pipefail
schema=$(mktemp)
trap 'rm -f "$schema"' EXIT
if ! curl --fail --silent --show-error --retry 2 --retry-max-time 27 --max-time 12 \
    https://raw.githubusercontent.com/spdx/spdx-spec/v2.3/schemas/spdx-schema.json -o "$schema"; then
  curl --fail --silent --show-error --retry 1 --retry-max-time 13 --max-time 12 \
    -H 'Accept: application/vnd.github.raw+json' \
    https://api.github.com/repos/spdx/spdx-spec/git/blobs/ee61e6686e885f8139c132647fd0b4f483b8fb81 -o "$schema"
fi
printf '%s  %s\n' 239208b7ac287b3cf5d9a9af23f9d69863971102a5e1587a27a398b43490b89b "$schema" | sha256sum --check --strict
npm ci --prefix scripts/spdx --ignore-scripts --no-audit --no-fund
node scripts/spdx/validate.mjs "$schema" "$1"
