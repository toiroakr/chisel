#!/usr/bin/env bash
# The release workflow now builds/attests/publishes before npm publication.
# This compatibility entry point only verifies the immutable release.
set -euo pipefail
python scripts/publish-manyan-windows.py verify
