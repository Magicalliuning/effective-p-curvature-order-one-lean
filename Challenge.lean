module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Challenge Statements: Effective Kronecker & Order-One `p`-Curvature (`arXiv:2510.00892v4`)

Standalone pure-Mathlib (`Lean v4.35.0`) challenge file declaring all 11 target theorems
from Florian Fürnsinn & Lucas Pannier (`arXiv:2510.00892v4`):
- Theorem 1 (`effective_kronecker_of_lcm_bound`, `effective_kronecker_unconditional`)
- Classical Kronecker splitting theorem (`kronecker_splitting_theorem`)
- `prop:Qb` (`splits_rat_roots_imp_rat_coeffs`)
- `thm:RTres` (`rothsteinTragerOver_eq_prod_residues`) and leading coefficient (`rothsteinTrager_leadingCoeff`)
- `prop:TFAEp` & `prop:Put` (`pCurvatureOrderOne_eq_zero_iff_rothsteinTrager_splits`)
- `prop:TFAE0` (`hasAlgebraicSolution_iff_rothsteinTrager_splits`)
- Theorem 2 (`effective_p_curvature_order_one_of_lcm_bound`,
  `effective_p_curvature_order_one_unconditional`, `not_hasAlgebraicSolution_of_non_fuchsian`).
-/

@[expose] public section

noncomputable section
namespace EffectivePCurvature

open Polynomial Finset

/-- The total Hermite–Padé order `σ(M, N) = (2M + 1)N + 2M = (2M + 1)(N + 1) - 1`. -/
def sigma (M N : ℕ) : ℕ := (2 * M + 1) * N + 2 * M

/-- Least common multiple `lcm(1, 2, ..., N)`. -/
def lcmUpto (N : ℕ) : ℕ := (Finset.Icc 1 N).lcm id

/-- Discriminant-resultant invariant `Δ_R = |res(R, R')|`. -/
def polyDiscRes (R : ℤ[X]) : ℕ :=
  (R.resultant (Polynomial.derivative R)).natAbs

/-- Radical-like factor `δ(Δ) = ∏_{p ∣ Δ} p^(1 / (p - 1))`. -/
def deltaRad (Δ : ℕ) : ℝ :=
  ∏ p ∈ Δ.primeFactors, (p : ℝ) ^ (1 / ((p : ℝ) - 1))

/-- Parameter `M = ⌈C₀ * |r_n|^3 * δ(Δ₀)^3⌉` of `arXiv:2510.00892v4` Theorem 1. -/
def kroneckerM (C₀ : ℝ) (rn Δ₀ : ℕ) : ℕ :=
  Nat.ceil (C₀ * (rn : ℝ) ^ 3 * (deltaRad Δ₀) ^ 3)

/-- Parameter `N = ⌈6.076 * B * M⌉` of `arXiv:2510.00892v4` Theorem 1. -/
def kroneckerN (C₀ B : ℝ) (rn Δ₀ : ℕ) : ℕ :=
  Nat.ceil (6.076 * B * (kroneckerM C₀ rn Δ₀ : ℝ))

/-- Effective prime bound `σ = (2M + 1) N + 2M` of `arXiv:2510.00892v4` Theorem 1. -/
def kroneckerSigma (C₀ B : ℝ) (rn Δ₀ : ℕ) : ℕ :=
  sigma (kroneckerM C₀ rn Δ₀) (kroneckerN C₀ B rn Δ₀)

/-- Canonical derivation `d/dx` on `RatFunc K`, defined via `(num' * denom - num * denom') / denom^2`. -/
def ratDeriv (K : Type*) [Field K] (u : RatFunc K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (u.num.derivative * u.denom - u.num * u.denom.derivative) /
    (algebraMap K[X] (RatFunc K) u.denom) ^ 2

/-- Jacobson's formula for the order-one `p`-curvature of `y' = u y`: `u^p + u^(p-1)`. -/
def pCurvatureOrderOne {K : Type*} [Field K] (p : ℕ) (u : RatFunc K) : RatFunc K :=
  u ^ p + (ratDeriv K)^[p - 1] u

/-- A first-order ODE `y' = u y` over `K(x)` has a nonzero algebraic solution if there exists
a field extension `E / RatFunc K`, a `K`-derivation `D` on `E` extending `ratDeriv K`, and
a nonzero algebraic element `y : E` over `RatFunc K` satisfying `D y = u · y`. -/
def HasAlgebraicSolution {K : Type*} [Field K] (u : RatFunc K) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra (RatFunc K) E) (_ : Algebra K E)
    (_ : IsScalarTower K (RatFunc K) E) (D : Derivation K E E),
    (∀ f : RatFunc K, D (algebraMap (RatFunc K) E f) =
      algebraMap (RatFunc K) E (ratDeriv K f)) ∧
    ∃ y : E, y ≠ 0 ∧ IsAlgebraic (RatFunc K) y ∧ D y = algebraMap (RatFunc K) E u * y

/-- Rothstein–Trager resultant `R(w) = res_x(b(x), a(x) - w b'(x))` over any commutative ring `R`,
computed with Sylvester degrees `(b.natDegree, b.natDegree - 1)`. -/
def rothsteinTragerOver {R : Type*} [CommRing R] (a b : R[X]) : R[X] :=
  Polynomial.resultant (b.map Polynomial.C)
    (a.map Polynomial.C - Polynomial.C Polynomial.X * (Polynomial.derivative b).map Polynomial.C)
    b.natDegree (b.natDegree - 1)

/-- Integer Rothstein–Trager resultant `R(w) = res_x(b(x), a(x) - w b'(x)) ∈ ℤ[w]`. -/
def rothsteinTrager (a b : ℤ[X]) : ℤ[X] := rothsteinTragerOver a b

theorem effective_kronecker_of_lcm_bound
    (R R₀ : ℤ[X]) (hR_lc : 0 < R.leadingCoeff)
    (hdvd : R₀ ∣ R) (hΔ₀ : polyDiscRes R₀ ≠ 0)
    (hsame_roots : ∀ z : ℂ, Polynomial.aeval z R = 0 ↔ Polynomial.aeval z R₀ = 0)
    {C₀ B : ℝ} (hC₀ : 2.826 ≤ C₀) (hB : 1 ≤ B)
    (hlcm : ∀ N : ℕ, (lcmUpto N : ℝ) ≤ C₀ ^ N)
    (hB_roots : ∀ z : ℂ, Polynomial.aeval z R = 0 → ‖z‖ ≤ B) :
    (R.map (Int.castRingHom ℚ)).Splits ↔
      ∀ p : ℕ, p.Prime → p ≤ kroneckerSigma C₀ B R.leadingCoeff.natAbs (polyDiscRes R₀) →
        ¬ p ∣ R.leadingCoeff.natAbs →
        (R.map (Int.castRingHom (ZMod p))).Splits := by
  sorry

theorem effective_kronecker_unconditional
    (R R₀ : ℤ[X]) (hR_lc : 0 < R.leadingCoeff)
    (hdvd : R₀ ∣ R) (hΔ₀ : polyDiscRes R₀ ≠ 0)
    (hsame_roots : ∀ z : ℂ, Polynomial.aeval z R = 0 ↔ Polynomial.aeval z R₀ = 0)
    {B : ℝ} (hB : 1 ≤ B)
    (hB_roots : ∀ z : ℂ, Polynomial.aeval z R = 0 → ‖z‖ ≤ B) :
    (R.map (Int.castRingHom ℚ)).Splits ↔
      ∀ p : ℕ, p.Prime → p ≤ kroneckerSigma 18 B R.leadingCoeff.natAbs (polyDiscRes R₀) →
        ¬ p ∣ R.leadingCoeff.natAbs →
        (R.map (Int.castRingHom (ZMod p))).Splits := by
  sorry

theorem kronecker_splitting_theorem (R : ℤ[X]) (hR_lc : 0 < R.leadingCoeff)
    (hΔ : polyDiscRes R ≠ 0)
    (hmod : ∀ p : ℕ, p.Prime → ¬ p ∣ R.leadingCoeff.natAbs →
      (R.map (Int.castRingHom (ZMod p))).Splits) :
    (R.map (Int.castRingHom ℚ)).Splits := by
  sorry

theorem splits_rat_roots_imp_rat_coeffs {K : Type*} [Field K] [CharZero K]
    (R : K[X]) (hR : R ≠ 0) (hsplit : R.Splits)
    (hroots : ∀ r ∈ R.roots, ∃ q : ℚ, (q : K) = r) :
    ∃ P : ℚ[X], P.map (Rat.castHom K) = Polynomial.C R.leadingCoeff⁻¹ * R := by
  sorry

theorem rothsteinTragerOver_eq_prod_residues {F : Type*} [Field F]
    (a b : F[X]) (hb : b ≠ 0) (hdeg : 1 ≤ b.natDegree) (hsplit : b.Splits)
    (hsimple : ∀ β ∈ b.roots, b.derivative.eval β ≠ 0)
    (hdeg_lt : a = 0 ∨ a.natDegree < b.natDegree) :
    rothsteinTragerOver a b =
      Polynomial.C ((-1 : F) ^ b.natDegree * b.resultant b.derivative b.natDegree (b.natDegree - 1)) *
        (b.roots.map (fun β => Polynomial.X - Polynomial.C (a.eval β / b.derivative.eval β))).prod := by
  sorry

theorem rothsteinTrager_leadingCoeff (a b : ℤ[X]) (hdeg : 1 ≤ b.natDegree)
    (hΔ : polyDiscRes b ≠ 0) (hdeg_lt : a = 0 ∨ a.natDegree < b.natDegree) :
    (rothsteinTrager a b).leadingCoeff =
      (-1 : ℤ) ^ b.natDegree * b.resultant b.derivative ∧
    (rothsteinTrager a b).natDegree = b.natDegree := by
  sorry

theorem pCurvatureOrderOne_eq_zero_iff_rothsteinTrager_splits
    (a b : ℤ[X]) (hdeg : 1 ≤ b.natDegree) (hdeg_lt : a = 0 ∨ a.natDegree < b.natDegree)
    {p : ℕ} [Fact p.Prime] (hndvd : ¬ p ∣ polyDiscRes b) :
    let φ := Int.castRingHom (ZMod p)
    let up : RatFunc (ZMod p) := algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (a.map φ) /
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (b.map φ)
    pCurvatureOrderOne p up = 0 ↔ ((rothsteinTrager a b).map φ).Splits := by
  sorry

theorem hasAlgebraicSolution_iff_rothsteinTrager_splits
    (a b : ℤ[X]) (hb : b ≠ 0)
    (hcop : IsCoprime (a.map (Int.castRingHom ℚ)) (b.map (Int.castRingHom ℚ))) :
    let uC : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) (a.map (Int.castRingHom ℂ)) /
      algebraMap ℂ[X] (RatFunc ℂ) (b.map (Int.castRingHom ℂ))
    HasAlgebraicSolution uC ↔
      (a = 0 ∨ a.natDegree < b.natDegree) ∧ polyDiscRes b ≠ 0 ∧
        (b.natDegree = 0 ∨ ((rothsteinTrager a b).map (Int.castRingHom ℚ)).Splits) := by
  sorry

theorem effective_p_curvature_order_one_of_lcm_bound
    (a b R₀ : ℤ[X]) (hdeg : 1 ≤ b.natDegree) (hdeg_lt : a = 0 ∨ a.natDegree < b.natDegree)
    (hΔb : polyDiscRes b ≠ 0)
    (hcop : IsCoprime (a.map (Int.castRingHom ℚ)) (b.map (Int.castRingHom ℚ)))
    (hdvd : R₀ ∣ rothsteinTrager a b) (hΔ₀ : polyDiscRes R₀ ≠ 0)
    (hsame_roots : ∀ z : ℂ, Polynomial.aeval z (rothsteinTrager a b) = 0 ↔ Polynomial.aeval z R₀ = 0)
    {C₀ B : ℝ} (hC₀ : 2.826 ≤ C₀) (hB : 1 ≤ B)
    (hlcm : ∀ N : ℕ, (lcmUpto N : ℝ) ≤ C₀ ^ N)
    (hB_roots : ∀ z : ℂ, Polynomial.aeval z (rothsteinTrager a b) = 0 → ‖z‖ ≤ B) :
    let uC : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) (a.map (Int.castRingHom ℂ)) /
      algebraMap ℂ[X] (RatFunc ℂ) (b.map (Int.castRingHom ℂ))
    HasAlgebraicSolution uC ↔
      ∀ (p : ℕ) [Fact p.Prime], p ≤ kroneckerSigma C₀ B (polyDiscRes b) (polyDiscRes R₀) →
        ¬ p ∣ polyDiscRes b →
        pCurvatureOrderOne p
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (a.map (Int.castRingHom (ZMod p))) /
           algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (b.map (Int.castRingHom (ZMod p)))) = 0 := by
  sorry

theorem effective_p_curvature_order_one_unconditional
    (a b R₀ : ℤ[X]) (hdeg : 1 ≤ b.natDegree) (hdeg_lt : a = 0 ∨ a.natDegree < b.natDegree)
    (hΔb : polyDiscRes b ≠ 0)
    (hcop : IsCoprime (a.map (Int.castRingHom ℚ)) (b.map (Int.castRingHom ℚ)))
    (hdvd : R₀ ∣ rothsteinTrager a b) (hΔ₀ : polyDiscRes R₀ ≠ 0)
    (hsame_roots : ∀ z : ℂ, Polynomial.aeval z (rothsteinTrager a b) = 0 ↔ Polynomial.aeval z R₀ = 0)
    {B : ℝ} (hB : 1 ≤ B)
    (hB_roots : ∀ z : ℂ, Polynomial.aeval z (rothsteinTrager a b) = 0 → ‖z‖ ≤ B) :
    let uC : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) (a.map (Int.castRingHom ℂ)) /
      algebraMap ℂ[X] (RatFunc ℂ) (b.map (Int.castRingHom ℂ))
    HasAlgebraicSolution uC ↔
      ∀ (p : ℕ) [Fact p.Prime], p ≤ kroneckerSigma 18 B (polyDiscRes b) (polyDiscRes R₀) →
        ¬ p ∣ polyDiscRes b →
        pCurvatureOrderOne p
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (a.map (Int.castRingHom (ZMod p))) /
           algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (b.map (Int.castRingHom (ZMod p)))) = 0 := by
  sorry

theorem not_hasAlgebraicSolution_of_non_fuchsian
    (a b : ℤ[X]) (hb : b ≠ 0)
    (hcop : IsCoprime (a.map (Int.castRingHom ℚ)) (b.map (Int.castRingHom ℚ)))
    (hfail : (a ≠ 0 ∧ b.natDegree ≤ a.natDegree) ∨ polyDiscRes b = 0) :
    ¬ HasAlgebraicSolution
      (algebraMap ℂ[X] (RatFunc ℂ) (a.map (Int.castRingHom ℂ)) /
       algebraMap ℂ[X] (RatFunc ℂ) (b.map (Int.castRingHom ℂ))) := by
  sorry

end EffectivePCurvature
end
