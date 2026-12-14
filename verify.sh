#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

if ! command -v lake >/dev/null 2>&1; then
  if [ -n "${ELAN_HOME:-}" ] && [ -x "$ELAN_HOME/bin/lake" ]; then
    export PATH="$ELAN_HOME/bin:$PATH"
  elif [ -x "$HOME/.elan/bin/lake" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
  fi
fi

echo "=== Toolchain ==="
lean --version

echo "=== [1/3] Forbidden-construct scan (proof and verification files) ==="
# Note: Challenge.lean intentionally contains the single Comparator statement stub `sorry`.
if grep -rnE '\bsorry\b|\badmit\b|\baxiom\b|native_decide|unsafe|implemented_by|extern|ofReduceBool|trustCompiler|\bopaque\b|\bpartial\b|set_option' C6/ C6.lean Solution.lean Verify.lean; then
  echo "FAIL: forbidden or suspicious construct detected" >&2
  exit 1
fi
echo "OK: zero forbidden constructs"

echo "=== [2/3] Clean build of C6, Challenge, and Solution ==="
rm -rf .lake/build/lib/lean/C6* .lake/build/ir/C6* \
       .lake/build/lib/lean/Challenge* .lake/build/ir/Challenge* \
       .lake/build/lib/lean/Solution* .lake/build/ir/Solution*
lake build C6 Challenge Solution

echo "=== [3/3] Independent statement & axiom check (Verify.lean) ==="
AXIOM_OUT="$(lake env lean Verify.lean)"
echo "$AXIOM_OUT"
if ! echo "$AXIOM_OUT" | grep -q "'verified_union_closed_39_100' depends on axioms: \[propext, Classical.choice, Quot.sound\]"; then
  echo "FAIL: unexpected axiom set" >&2
  exit 1
fi

echo "PASS: all Lean 4 checks succeeded."
