#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if command -v flock >/dev/null 2>&1; then
  exec flock /tmp/entropy-fluctuation-lean.lock python3 verify_evidence.py "$@"
fi
exec python3 verify_evidence.py "$@"
