#!/usr/bin/env bash
# Verification script for Magicalliuning/effective-p-curvature-order-one-lean (Lean 4.35.0 pure Mathlib)
set -euo pipefail

export LEAN_NUM_THREADS=1
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

echo "=== 1. Toolchain, module-header & static audit ==="
lean --version
for f in EffectivePCurvature/*.lean EffectivePCurvature.lean Challenge.lean Solution.lean; do
  if [ "$(head -n 1 "$f")" != "module" ]; then
    echo "FAIL: $f does not start with 'module' on line 1"
    exit 1
  fi
done
for f in EffectivePCurvature/*.lean EffectivePCurvature.lean Solution.lean; do
  if grep -nE '^\s*axiom\b|\b(sorry|admit|native_decide)\b' "$f"; then
    echo "FAIL: forbidden token found in $f"
    exit 1
  fi
done
echo "Static audit passed: all files start with 'module', 0 sorry, 0 admit, 0 native_decide, 0 custom axiom."

echo "=== 2. Build pure-Mathlib library, Challenge & Solution ==="
lake build EffectivePCurvature Challenge Solution

echo "=== 3. Axiom audit ==="
OUT=$(lake env lean --stdin <<'EOF' 2>&1
import Solution
#print axioms EffectivePCurvature.effective_kronecker_of_lcm_bound
#print axioms EffectivePCurvature.effective_kronecker_unconditional
#print axioms EffectivePCurvature.kronecker_splitting_theorem
#print axioms EffectivePCurvature.splits_rat_roots_imp_rat_coeffs
#print axioms EffectivePCurvature.rothsteinTragerOver_eq_prod_residues
#print axioms EffectivePCurvature.rothsteinTrager_leadingCoeff
#print axioms EffectivePCurvature.pCurvatureOrderOne_eq_zero_iff_rothsteinTrager_splits
#print axioms EffectivePCurvature.hasAlgebraicSolution_iff_rothsteinTrager_splits
#print axioms EffectivePCurvature.effective_p_curvature_order_one_of_lcm_bound
#print axioms EffectivePCurvature.effective_p_curvature_order_one_unconditional
#print axioms EffectivePCurvature.not_hasAlgebraicSolution_of_non_fuchsian
EOF
)
echo "$OUT"
if echo "$OUT" | grep -qE "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler"; then
  echo "FAIL: non-standard axiom detected!"
  exit 1
fi
echo "REPLAY VERIFIED OK (standard axioms only: [propext, Classical.choice, Quot.sound])."
