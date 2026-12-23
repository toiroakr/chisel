#!/usr/bin/env bash
set -euo pipefail
source scripts/setup-lean-ci.sh
bash scripts/publish-manyan-windows.sh
npm run release
