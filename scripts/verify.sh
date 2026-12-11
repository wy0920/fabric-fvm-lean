#!/usr/bin/env bash
# Reviewer sanity check: build the formalization and verify the
# "no sorry / no axiom" claim.
#
# Usage (from the repository root):
#   ./scripts/verify.sh
#
# Requires elan + lake on PATH. The first run downloads precompiled Mathlib
# (`lake exe cache get`, ~2 GB); subsequent runs are incremental.

set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PKG="$ROOT/fvm_new"

echo "== 1/3 fetching precompiled Mathlib oleans =="
cd "$PKG"
lake exe cache get

echo "== 2/3 building FVM (base layer) and FVMNew (Sections 2-4) =="
lake build

echo "== 3/3 checking for sorry / axiom =="
if grep -rn '\bsorry\b' FVM/ FVMNew/ ; then
  echo "FAIL: found 'sorry'"; exit 1
else
  echo "OK: no 'sorry'"
fi
if grep -rn '^\s*axiom\b\|\badmit\b\|\bunsafe\b' FVM/ FVMNew/ ; then
  echo "FAIL: found 'axiom'"; exit 1
else
  echo "OK: no 'axiom'"
fi

echo "== theorem count =="
grep -rc '^theorem ' FVMNew/*.lean | awk -F: '{s+=$2} END {print s" theorems"}'
echo "== done =="
