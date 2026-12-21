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

echo "== 1/4 fetching precompiled Mathlib oleans =="
cd "$PKG"
lake exe cache get

echo "== 2/4 building FVM (base layer) and FVMNew (Sections 2-4) =="
lake build

echo "== 3/4 checking source for placeholders =="
if grep -rnE '\b(sorry|admit|unsafe|implemented_by|native_decide)\b' FVM/ FVMNew/ ; then
  echo "FAIL: found a forbidden placeholder or unsafe declaration"; exit 1
else
  echo "OK: no sorry/admit/unsafe/implemented_by/native_decide"
fi
if grep -rnE '^[[:space:]]*axiom[[:space:]]' FVM/ FVMNew/ ; then
  echo "FAIL: found a custom axiom"; exit 1
else
  echo "OK: no custom axiom"
fi

echo "== theorem count =="
grep -rn '^theorem ' FVMNew/ | wc -l | awk '{print $1" theorems"}'

echo "== 4/4 E2E axiom audit =="
AUDIT_LOG="$(mktemp)"
trap 'rm -f "$AUDIT_LOG"' EXIT
lake env lean Stage0Audit.lean | tee "$AUDIT_LOG"
if grep 'depends on axioms:' "$AUDIT_LOG" | grep -vF '[propext, Classical.choice, Quot.sound]' ; then
  echo "FAIL: unexpected axioms in Stage0Audit"; exit 1
fi
echo "E2E positive axiom reports: $(grep -c 'depends on axioms:' "$AUDIT_LOG")"
echo "Expected removed-name checks: $(grep -c '^Unknown identifier' "$AUDIT_LOG")"
echo "== done =="
