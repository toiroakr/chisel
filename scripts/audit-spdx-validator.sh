#!/usr/bin/env bash
set -euo pipefail

# The SPDX validator is a separate, build-only npm project. Audit its entire
# locked graph without running repository npm configuration or package scripts.
if [ "$#" -ne 1 ]; then
  echo "Expected one report path" >&2
  exit 2
fi
report_dir="$(dirname -- "$1")"
mkdir -p -- "$report_dir"
report="$(cd -P -- "$report_dir" && pwd -P)/$(basename -- "$1")"
if [ ! -d scripts/spdx ] || [ -L scripts/spdx ] ||
   [ ! -f scripts/spdx/package.json ] || [ -L scripts/spdx/package.json ] ||
   [ ! -f scripts/spdx/package-lock.json ] || [ -L scripts/spdx/package-lock.json ]; then
  printf '{"error":"Missing or non-regular SPDX validator lock metadata"}\n' > "$report"
  exit 1
fi

audit_dir="$(mktemp -d)"
trap 'rm -rf -- "$audit_dir"' EXIT
cp -- scripts/spdx/package.json scripts/spdx/package-lock.json "$audit_dir/"
cd "$audit_dir"
export NPM_CONFIG_USERCONFIG="$audit_dir/user.npmrc"
export NPM_CONFIG_GLOBALCONFIG="$audit_dir/global.npmrc"
touch "$NPM_CONFIG_USERCONFIG" "$NPM_CONFIG_GLOBALCONFIG"

status=0
npm audit --package-lock-only --ignore-scripts --registry=https://registry.npmjs.org/ \
  --audit-level=low --json > "$report" || status=$?
if [ ! -s "$report" ]; then
  printf '{"error":"SPDX validator audit produced no report","exitCode":%s}\n' "$status" > "$report"
  exit 1
fi
if [ "$status" -ne 0 ]; then
  exit "$status"
fi
# A successful process without a valid zero-advisory report is not a pass.
node --input-type=module -e '
  import { readFileSync } from "node:fs";
  const result = JSON.parse(readFileSync(process.argv[1], "utf8"));
  const counts = result?.metadata?.vulnerabilities;
  const findings = result?.vulnerabilities;
  const dependencies = result?.metadata?.dependencies;
  const lock = JSON.parse(readFileSync("package-lock.json", "utf8"));
  const object = value => value !== null && typeof value === "object" && !Array.isArray(value);
  if (result?.auditReportVersion !== 2 || result?.error || !object(findings) ||
      Object.keys(findings).length !== 0 || !object(counts) || !object(dependencies) ||
      !["prod", "dev", "optional", "peer", "peerOptional", "total"].every(
        key => Number.isSafeInteger(dependencies[key]) && dependencies[key] >= 0) ||
      !object(lock.packages) || !Object.hasOwn(lock.packages, "") ||
      dependencies.total <= 0 || dependencies.total !== Object.keys(lock.packages).length - 1 ||
      !["info", "low", "moderate", "high", "critical", "total"].every(key => counts[key] === 0))
    throw new Error("SPDX validator advisory audit was malformed or nonzero");
' "$report"
