set -euo pipefail
schema=$(mktemp)
trap 'rm -f "$schema"' EXIT
curl --fail --silent --show-error --retry 3 --max-time 45 \
  https://raw.githubusercontent.com/spdx/spdx-spec/v2.3/schemas/spdx-schema.json -o "$schema"
printf '%s  %s\n' 239208b7ac287b3cf5d9a9af23f9d69863971102a5e1587a27a398b43490b89b "$schema" | sha256sum --check --strict
npm ci --prefix scripts/spdx --ignore-scripts --no-audit --no-fund
node scripts/spdx/validate.mjs "$schema" "$1"
