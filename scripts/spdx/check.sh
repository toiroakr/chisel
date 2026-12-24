set -euo pipefail
schema=$(mktemp)
trap 'rm -f "$schema"' EXIT
curl --fail --silent --show-error --retry 3 --max-time 45 \
  https://raw.githubusercontent.com/spdx/spdx-spec/v2.3/schemas/spdx-schema.json -o "$schema"
npm ci --prefix scripts/spdx --ignore-scripts --no-audit --no-fund
node scripts/spdx/validate.mjs "$schema" "$1"
