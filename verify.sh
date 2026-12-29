#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
if [[ ${1:-} == --cache ]]; then
  shift
  lake exe cache get
fi
if [[ $# -ne 0 ]]; then
  echo "Usage: ./verify.sh [--cache]" >&2
  exit 2
fi
lake env lean --version
python3 audit/coverage.py
lake build Shock Challenge
lake env lean audit/Phase1.lean
lake env lean audit/Verify.lean
lake env lean --run audit/Compare.lean
lake env lean --run audit/Paths.lean
lake env python3 audit/negative.py
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Shock
printf '%s\n' 'Shock passed the fresh kernel replay. All checks passed.'
