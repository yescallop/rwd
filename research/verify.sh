#!/usr/bin/env bash
# Run from any directory with the pinned Lean toolchain and the Python
# verification requirements installed. Preserve the Mathlib binary cache.
set -euo pipefail
cd "$(dirname "$0")/.."
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1
python_bin=${PYTHON:-python3}

if ! command -v lake >/dev/null || ! command -v rg >/dev/null; then
  echo "Verification requires Lake (elan) and ripgrep on PATH." >&2
  exit 1
fi
"$python_bin" -c 'import numpy, scipy; import sys; assert sys.version_info >= (3, 10) and __debug__'
if [[ ! -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
lake clean rwd
build_log=$(mktemp)
trap 'rm -f "$build_log"' EXIT
lake build 2>&1 | tee "$build_log"
# ripgrep returns 0 for a match, 1 for no match, and >1 on error.
reject_matches() {
  if rg "$@"; then return 1; else [[ $? == 1 ]]; fi
}
reject_matches -i 'warning:|⚠' "$build_log"
reject_matches -n '\bsorry\b|^\s*(private\s+|protected\s+)?axiom\b' Rwd Rwd.lean
echo "Lean build and source checks passed."

"$python_bin" -B research/angular_count.py --full-seven --disjoint-eight
"$python_bin" -B research/explore.py
"$python_bin" -B research/check_chords.py
"$python_bin" -B research/check_uniform.py
"$python_bin" -B research/probe_nine_closure.py
echo "All milestone checks passed."
