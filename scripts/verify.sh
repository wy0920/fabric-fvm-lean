#!/usr/bin/env bash
# Verify the final Lean development: build, source scan, and axiom audit.
# Usage (from the repository root): ./scripts/verify.sh
# Requires elan and lake on PATH.

set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PKG="$ROOT/fvm_new"
cd "$PKG"

echo "== fetching precompiled Mathlib oleans =="
lake exe cache get

echo "== building final FVMNew library =="
lake build FVMNew

echo "== checking source for placeholders =="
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
grep -rn '^theorem ' FVM/ FVMNew/ | wc -l | awk '{print $1" theorem declarations"}'

echo "== axiom audit =="
AUDIT_LOG="$(mktemp)"
trap 'rm -f "$AUDIT_LOG"' EXIT
lake env lean Stage0Audit.lean | tee "$AUDIT_LOG"
if grep 'depends on axioms:' "$AUDIT_LOG" | grep -vF '[propext, Classical.choice, Quot.sound]' ; then
  echo "FAIL: unexpected axioms in Stage0Audit"; exit 1
fi
REPORTS="$(grep -c 'depends on axioms:' "$AUDIT_LOG")"
UNKNOWN="$(grep -c '^Unknown identifier' "$AUDIT_LOG" || true)"
echo "axiom reports: $REPORTS"
echo "unknown identifiers: $UNKNOWN"
if [ "$REPORTS" -ne 16 ] || [ "$UNKNOWN" -ne 0 ]; then
  echo "FAIL: unexpected audit report counts"; exit 1
fi
echo "== done =="
