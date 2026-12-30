module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import EffectivePCurvature.EffectiveKronecker
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# First-Order ODEs, Rothstein–Trager Resultant, and Effective `p`-Curvature (`arXiv:2510.00892v4`)

Proves:
1. Canonical derivation `ratDeriv` on `RatFunc K` and its Leibniz / quotient / iteration rules.
2. Jacobson's order-one `p`-curvature `pCurvatureOrderOne p u = u^p + D^[p-1](u)` and the exact
   partial-fraction formula `u^p + D^[p-1](u) = ∑ (α_i^p - α_i) / (X - β_i)^p` via Wilson's theorem.
3. Genuine differential-algebraic characterization `HasAlgebraicSolution` (`prop:TFAE0`) via the
   minimal-polynomial logarithmic derivative identity (`c₀' / c₀ = d · u`).
4. Rothstein–Trager resultant `rothsteinTrager a b = res_x(b(x), a(x) - w b'(x))`, `thm:RTres`,
   `prop:TFAEp`, and `prop:Put`.
-/

@[expose] public section

noncomputable section
namespace EffectivePCurvature

open Polynomial Finset

/-! ### Part 1: Canonical Derivation on `RatFunc K` -/

/-- Canonical derivation `d/dx` on `RatFunc K`, defined via `(num' * denom - num * denom') / denom^2`. -/
def ratDeriv (K : Type*) [Field K] (u : RatFunc K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (u.num.derivative * u.denom - u.num * u.denom.derivative) /
    (algebraMap K[X] (RatFunc K) u.denom) ^ 2

lemma ratDeriv_div {K : Type*} [Field K] (a b : K[X]) (hb : b ≠ 0) :
    ratDeriv K (algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b) =
      algebraMap K[X] (RatFunc K) (a.derivative * b - a * b.derivative) /
        (algebraMap K[X] (RatFunc K) b) ^ 2 := by
  set u : RatFunc K := algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b
  have hden_ne : u.denom ≠ 0 := RatFunc.denom_ne_zero u
  have hb_rf : algebraMap K[X] (RatFunc K) b ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hb
  have hd_rf : algebraMap K[X] (RatFunc K) u.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hden_ne
  have hu_eq : algebraMap K[X] (RatFunc K) u.num / algebraMap K[X] (RatFunc K) u.denom =
      algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b :=
    RatFunc.num_div_denom u
  have hcross_rf : algebraMap K[X] (RatFunc K) (u.num * b) =
      algebraMap K[X] (RatFunc K) (a * u.denom) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hd_rf hb_rf).mp hu_eq
  have hcross : u.num * b = a * u.denom := RatFunc.algebraMap_injective K hcross_rf
  have hderiv := congrArg Polynomial.derivative hcross
  simp only [derivative_mul] at hderiv
  have hpoly : (u.num.derivative * u.denom - u.num * u.denom.derivative) * b ^ 2 =
      (a.derivative * b - a * b.derivative) * u.denom ^ 2 := by
    linear_combination (b * u.denom) * hderiv - (b.derivative * u.denom + b * u.denom.derivative) * hcross
  unfold ratDeriv
  rw [div_eq_div_iff (pow_ne_zero 2 hd_rf) (pow_ne_zero 2 hb_rf)]
  have := congrArg (algebraMap K[X] (RatFunc K)) hpoly
  simpa only [map_mul, map_pow] using this

lemma ratDeriv_algebraMap {K : Type*} [Field K] (a : K[X]) :
    ratDeriv K (algebraMap K[X] (RatFunc K) a) = algebraMap K[X] (RatFunc K) a.derivative := by
  have h := ratDeriv_div a 1 one_ne_zero
  simpa only [map_one, div_one, derivative_one, mul_zero, sub_zero, mul_one, one_pow] using h

lemma ratDeriv_C {K : Type*} [Field K] (c : K) :
    ratDeriv K (RatFunc.C c) = 0 := by
  have hC : RatFunc.C c = algebraMap K[X] (RatFunc K) (Polynomial.C c) := rfl
  rw [hC, ratDeriv_algebraMap, derivative_C, map_zero]

lemma ratDeriv_zero {K : Type*} [Field K] : ratDeriv K 0 = 0 := by
  simpa using ratDeriv_C (K := K) 0

lemma ratDeriv_one {K : Type*} [Field K] : ratDeriv K 1 = 0 := by
  simpa using ratDeriv_C (K := K) 1

lemma ratDeriv_add {K : Type*} [Field K] (u v : RatFunc K) :
    ratDeriv K (u + v) = ratDeriv K u + ratDeriv K v := by
  have hu : u = algebraMap K[X] (RatFunc K) u.num / algebraMap K[X] (RatFunc K) u.denom :=
    (RatFunc.num_div_denom u).symm
  have hv : v = algebraMap K[X] (RatFunc K) v.num / algebraMap K[X] (RatFunc K) v.denom :=
    (RatFunc.num_div_denom v).symm
  have hdu : u.denom ≠ 0 := RatFunc.denom_ne_zero u
  have hdv : v.denom ≠ 0 := RatFunc.denom_ne_zero v
  have hdu_rf : algebraMap K[X] (RatFunc K) u.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hdu
  have hdv_rf : algebraMap K[X] (RatFunc K) v.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hdv
  have hsum : u + v = algebraMap K[X] (RatFunc K) (u.num * v.denom + v.num * u.denom) /
      algebraMap K[X] (RatFunc K) (u.denom * v.denom) := by
    conv_lhs => rw [hu, hv]
    rw [div_add_div _ _ hdu_rf hdv_rf, map_add, map_mul, map_mul, map_mul]
    ring
  rw [hsum, ratDeriv_div _ _ (mul_ne_zero hdu hdv)]
  conv_rhs => rw [hu, hv, ratDeriv_div _ _ hdu, ratDeriv_div _ _ hdv]
  rw [div_add_div _ _ (pow_ne_zero 2 hdu_rf) (pow_ne_zero 2 hdv_rf)]
  have hpoly : ((u.num * v.denom + v.num * u.denom).derivative * (u.denom * v.denom) -
      (u.num * v.denom + v.num * u.denom) * (u.denom * v.denom).derivative) =
      (u.num.derivative * u.denom - u.num * u.denom.derivative) * v.denom ^ 2 +
      (v.num.derivative * v.denom - v.num * v.denom.derivative) * u.denom ^ 2 := by
    simp only [derivative_add, derivative_mul]
    ring
  rw [hpoly, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, mul_pow]
  field_simp [hdu_rf, hdv_rf]

lemma ratDeriv_neg {K : Type*} [Field K] (u : RatFunc K) :
    ratDeriv K (-u) = -ratDeriv K u := by
  have h := ratDeriv_add u (-u)
  rw [add_neg_cancel, ratDeriv_zero] at h
  linear_combination -h

lemma ratDeriv_sub {K : Type*} [Field K] (u v : RatFunc K) :
    ratDeriv K (u - v) = ratDeriv K u - ratDeriv K v := by
  rw [sub_eq_add_neg, ratDeriv_add, ratDeriv_neg, sub_eq_add_neg]

lemma ratDeriv_mul {K : Type*} [Field K] (u v : RatFunc K) :
    ratDeriv K (u * v) = ratDeriv K u * v + u * ratDeriv K v := by
  have hu : u = algebraMap K[X] (RatFunc K) u.num / algebraMap K[X] (RatFunc K) u.denom :=
    (RatFunc.num_div_denom u).symm
  have hv : v = algebraMap K[X] (RatFunc K) v.num / algebraMap K[X] (RatFunc K) v.denom :=
    (RatFunc.num_div_denom v).symm
  have hdu : u.denom ≠ 0 := RatFunc.denom_ne_zero u
  have hdv : v.denom ≠ 0 := RatFunc.denom_ne_zero v
  have hdu_rf : algebraMap K[X] (RatFunc K) u.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hdu
  have hdv_rf : algebraMap K[X] (RatFunc K) v.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hdv
  have hprod : u * v = algebraMap K[X] (RatFunc K) (u.num * v.num) /
      algebraMap K[X] (RatFunc K) (u.denom * v.denom) := by
    conv_lhs => rw [hu, hv]
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [hprod, ratDeriv_div _ _ (mul_ne_zero hdu hdv)]
  conv_rhs => rw [hu, hv, ratDeriv_div _ _ hdu, ratDeriv_div _ _ hdv]
  have hpoly : (u.num * v.num).derivative * (u.denom * v.denom) -
      (u.num * v.num) * (u.denom * v.denom).derivative =
      (u.num.derivative * u.denom - u.num * u.denom.derivative) * (v.num * v.denom) +
      (u.num * u.denom) * (v.num.derivative * v.denom - v.num * v.denom.derivative) := by
    simp only [derivative_mul]
    ring
  rw [hpoly]
  simp only [map_add, map_mul]
  field_simp [hdu_rf, hdv_rf]

lemma ratDeriv_sum {ι K : Type*} [Field K] (s : Finset ι) (f : ι → RatFunc K) :
    ratDeriv K (∑ i ∈ s, f i) = ∑ i ∈ s, ratDeriv K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratDeriv_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, ratDeriv_add, ih]

lemma ratDeriv_C_mul {K : Type*} [Field K] (c : K) (u : RatFunc K) :
    ratDeriv K (RatFunc.C c * u) = RatFunc.C c * ratDeriv K u := by
  rw [ratDeriv_mul, ratDeriv_C, zero_mul, zero_add]

lemma ratDeriv_iter_sum {ι K : Type*} [Field K] (k : ℕ) (s : Finset ι) (f : ι → RatFunc K) :
    (ratDeriv K)^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, (ratDeriv K)^[k] (f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ratDeriv_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Function.iterate_succ_apply']

lemma ratDeriv_iter_C_mul {K : Type*} [Field K] (k : ℕ) (c : K) (u : RatFunc K) :
    (ratDeriv K)^[k] (RatFunc.C c * u) = RatFunc.C c * (ratDeriv K)^[k] u := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, ratDeriv_C_mul, ← Function.iterate_succ_apply' (ratDeriv K) k u]

lemma ratDeriv_inv_X_sub_C_pow {K : Type*} [Field K] (β : K) (m : ℕ) :
    ratDeriv K (1 / (RatFunc.X - RatFunc.C β) ^ (m + 1)) =
      -((m + 1 : ℕ) : RatFunc K) / (RatFunc.X - RatFunc.C β) ^ (m + 2) := by
  have hden : (Polynomial.X - Polynomial.C β) ^ (m + 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero β)
  have hmap : algebraMap K[X] (RatFunc K) ((Polynomial.X - Polynomial.C β) ^ (m + 1)) =
      (RatFunc.X - RatFunc.C β) ^ (m + 1) := by
    rw [map_pow, map_sub]; rfl
  have h1 : (1 : RatFunc K) / (RatFunc.X - RatFunc.C β) ^ (m + 1) =
      algebraMap K[X] (RatFunc K) 1 /
        algebraMap K[X] (RatFunc K) ((Polynomial.X - Polynomial.C β) ^ (m + 1)) := by
    rw [map_one, hmap]
  rw [h1, ratDeriv_div _ _ hden, derivative_one, zero_mul, zero_sub, one_mul, derivative_pow,
    derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  simp only [map_neg, map_mul, map_pow, map_natCast, map_sub, hmap]
  have hX_ne : RatFunc.X - RatFunc.C β ≠ 0 := by
    intro h0
    have hX : (algebraMap K[X] (RatFunc K)) (Polynomial.X - Polynomial.C β) = 0 := by
      simpa [map_sub] using h0
    exact Polynomial.X_sub_C_ne_zero β ((map_eq_zero_iff _ (RatFunc.algebraMap_injective K)).mp hX)
  have hp1 : (RatFunc.X - RatFunc.C β) ^ (m + 1) ≠ 0 := pow_ne_zero _ hX_ne
  have hp2 : (RatFunc.X - RatFunc.C β) ^ (m + 2) ≠ 0 := pow_ne_zero _ hX_ne
  rw [div_eq_div_iff (pow_ne_zero 2 hp1) hp2]
  have hexp : (RatFunc.X - RatFunc.C β) ^ m * (RatFunc.X - RatFunc.C β) ^ (m + 2) =
      ((RatFunc.X - RatFunc.C β) ^ (m + 1)) ^ 2 := by
    rw [← pow_add, ← pow_mul, show m + (m + 2) = (m + 1) * 2 by omega]
  rw [Nat.add_sub_cancel]
  change -(((m + 1 : ℕ) : RatFunc K) * (RatFunc.X - RatFunc.C β) ^ m) * (RatFunc.X - RatFunc.C β) ^ (m + 2) =
    -((m + 1 : ℕ) : RatFunc K) * ((RatFunc.X - RatFunc.C β) ^ (m + 1)) ^ 2
  rw [← neg_mul, mul_assoc, hexp]

lemma ratDeriv_iter_inv_X_sub_C {K : Type*} [Field K] (β : K) (k : ℕ) :
    (ratDeriv K)^[k] (1 / (RatFunc.X - RatFunc.C β)) =
      (-1 : RatFunc K) ^ k * (k.factorial : RatFunc K) / (RatFunc.X - RatFunc.C β) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hconst : (-1 : RatFunc K) ^ k * (k.factorial : RatFunc K) / (RatFunc.X - RatFunc.C β) ^ (k + 1) =
        RatFunc.C ((-1 : K) ^ k * (k.factorial : K)) * (1 / (RatFunc.X - RatFunc.C β) ^ (k + 1)) := by
      have hC : RatFunc.C ((-1 : K) ^ k * (k.factorial : K)) =
          (-1 : RatFunc K) ^ k * (k.factorial : RatFunc K) := by
        simp [map_mul, map_pow, map_neg, map_one, map_natCast]
      rw [hC, mul_one_div]
    rw [hconst, ratDeriv_C_mul, ratDeriv_inv_X_sub_C_pow]
    have hC : RatFunc.C ((-1 : K) ^ k * (k.factorial : K)) =
        (-1 : RatFunc K) ^ k * (k.factorial : RatFunc K) := by
      simp [map_mul, map_pow, map_neg, map_one, map_natCast]
    rw [hC, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

/-- The canonical `K`-derivation on `RatFunc K`. -/
def ratFuncDerivation (K : Type*) [Field K] : Derivation K (RatFunc K) (RatFunc K) where
  toFun := ratDeriv K
  map_add' := ratDeriv_add
  map_smul' c u := by
    have hsmul : ∀ w : RatFunc K, c • w = RatFunc.C c * w := fun w => by
      rw [Algebra.smul_def]; rfl
    simp only [RingHom.id_apply, hsmul, ratDeriv_C_mul]
  map_one_eq_zero' := ratDeriv_one
  leibniz' u v := by
    change ratDeriv K (u * v) = u • ratDeriv K v + v • ratDeriv K u
    rw [ratDeriv_mul, smul_eq_mul, smul_eq_mul, mul_comm (ratDeriv K u) v, add_comm]

/-! ### Part 2: Order-One `p`-Curvature & Jacobson Partial-Fraction Criterion -/

/-- Jacobson's formula for the order-one `p`-curvature of `y' = u y`: `u^p + u^(p-1)`. -/
def pCurvatureOrderOne {K : Type*} [Field K] (p : ℕ) (u : RatFunc K) : RatFunc K :=
  u ^ p + (ratDeriv K)^[p - 1] u

/-- Exact partial-fraction formula for `pCurvatureOrderOne` in characteristic `p`:
`u^p + u^(p-1) = ∑ (α_i^p - α_i) / (X - β_i)^p`. -/
theorem pCurvatureOrderOne_sum_simple_poles {F ι : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] (s : Finset ι) (α β : ι → F) :
    pCurvatureOrderOne p (∑ i ∈ s, RatFunc.C (α i) / (RatFunc.X - RatFunc.C (β i))) =
      ∑ i ∈ s, RatFunc.C (α i ^ p - α i) / (RatFunc.X - RatFunc.C (β i)) ^ p := by
  have hp : p.Prime := Fact.out
  unfold pCurvatureOrderOne
  have hchar_rf : CharP (RatFunc F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have hpow : (∑ i ∈ s, RatFunc.C (α i) / (RatFunc.X - RatFunc.C (β i))) ^ p =
      ∑ i ∈ s, RatFunc.C (α i ^ p) / (RatFunc.X - RatFunc.C (β i)) ^ p := by
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, map_pow]
  have hderiv : (ratDeriv F)^[p - 1] (∑ i ∈ s, RatFunc.C (α i) / (RatFunc.X - RatFunc.C (β i))) =
      ∑ i ∈ s, (-RatFunc.C (α i)) / (RatFunc.X - RatFunc.C (β i)) ^ p := by
    rw [ratDeriv_iter_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_one_div, ratDeriv_iter_C_mul, ratDeriv_iter_inv_X_sub_C]
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    rw [hp1]
    have hwilson : (-1 : RatFunc F) ^ (p - 1) * ((p - 1).factorial : RatFunc F) = -1 := by
      have hw_zmod : ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma p
      have hw_rf : ((p - 1).factorial : RatFunc F) = -1 := by
        have hcast := congrArg (ZMod.castHom (dvd_refl p) (RatFunc F)) hw_zmod
        rw [map_natCast, map_neg, map_one] at hcast
        exact hcast
      rw [hw_rf]
      rcases eq_or_ne p 2 with rfl | hp2
      · norm_num
        have h2 : (2 : RatFunc F) = 0 := CharP.cast_eq_zero (RatFunc F) 2
        linear_combination h2
      · have hodd : Odd p := hp.odd_of_ne_two hp2
        have heven : Even (p - 1) := by
          rcases hodd with ⟨k, rfl⟩
          exact ⟨k, by omega⟩
        rcases heven with ⟨k, hk⟩
        rw [hk, ← two_mul, pow_mul]
        norm_num
    rw [hwilson]; ring
  rw [hpow, hderiv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, ← add_div]; ring

/-- Linear independence of `1 / (X - β_i)^p` for pairwise distinct poles `β_i`:
`∑ c_i / (X - β_i)^p = 0 ↔ ∀ i, c_i = 0`. -/
theorem sum_div_X_sub_C_pow_eq_zero_iff {F ι : Type*} [Field F] [DecidableEq ι]
    (s : Finset ι) (c β : ι → F) (hβ : Set.InjOn β s) (m : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ s, RatFunc.C (c i) / (RatFunc.X - RatFunc.C (β i)) ^ m = 0) ↔
      ∀ i ∈ s, c i = 0 := by
  constructor
  · intro hsum i hi
    let P : F[X] := ∏ j ∈ s, (Polynomial.X - Polynomial.C (β j)) ^ m
    have hmul : algebraMap F[X] (RatFunc F) P *
        (∑ j ∈ s, RatFunc.C (c j) / (RatFunc.X - RatFunc.C (β j)) ^ m) = 0 := by
      rw [hsum, mul_zero]
    rw [Finset.mul_sum] at hmul
    have hterm : ∀ j ∈ s, algebraMap F[X] (RatFunc F) P *
        (RatFunc.C (c j) / (RatFunc.X - RatFunc.C (β j)) ^ m) =
        algebraMap F[X] (RatFunc F)
          (Polynomial.C (c j) * ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (β k)) ^ m) := by
      intro j hj
      have hPsplit : P = (Polynomial.X - Polynomial.C (β j)) ^ m *
          ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (β k)) ^ m :=
        (Finset.mul_prod_erase s (fun k => (Polynomial.X - Polynomial.C (β k)) ^ m) hj).symm
      have hXne : RatFunc.X - RatFunc.C (β j) ≠ 0 := by
        intro h0
        exact Polynomial.X_sub_C_ne_zero (β j)
          ((map_eq_zero_iff _ (RatFunc.algebraMap_injective F)).mp (by simpa [map_sub] using h0))
      rw [hPsplit]
      simp only [map_mul, map_pow, map_sub]
      change ((RatFunc.X - RatFunc.C (β j)) ^ m *
          algebraMap F[X] (RatFunc F) (∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (β k)) ^ m)) *
          (RatFunc.C (c j) / (RatFunc.X - RatFunc.C (β j)) ^ m) =
        RatFunc.C (c j) *
          algebraMap F[X] (RatFunc F) (∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (β k)) ^ m)
      field_simp [pow_ne_zero m hXne]
    rw [Finset.sum_congr rfl hterm, ← map_sum] at hmul
    have hpoly : ∑ j ∈ s, Polynomial.C (c j) *
        ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (β k)) ^ m = 0 :=
      (map_eq_zero_iff _ (RatFunc.algebraMap_injective F)).mp hmul
    have heval := congrArg (Polynomial.eval (β i)) hpoly
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum] at heval
    have hsingle : ∑ j ∈ s, (Polynomial.C (c j) *
        ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (β k)) ^ m).eval (β i) =
        c i * ∏ k ∈ s.erase i, (β i - β k) ^ m := by
      rw [Finset.sum_eq_single i]
      · simp [Polynomial.eval_prod]
      · intro j hj hji
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have hi_mem : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
        have hzero : ∏ k ∈ s.erase j, ((Polynomial.X - Polynomial.C (β k)) ^ m).eval (β i) = 0 :=
          Finset.prod_eq_zero hi_mem (by simp [zero_pow (by omega : m ≠ 0)])
        rw [hzero, mul_zero]
      · intro hni; exact absurd hi hni
    rw [hsingle] at heval
    have hprod_ne : ∏ k ∈ s.erase i, (β i - β k) ^ m ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      rw [Finset.mem_erase] at hk
      refine pow_ne_zero m (sub_ne_zero.mpr ?_)
      intro heq
      exact hk.1 (hβ hk.2 hi heq.symm)
    exact (mul_eq_zero.mp heval).resolve_right hprod_ne
  · intro h0
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [h0 i hi]

/-- In characteristic `p`, `pCurvatureOrderOne` of `∑ α_i / (X - β_i)` (with distinct poles)
vanishes iff every residue satisfies `α_i^p = α_i` (i.e. lies in `𝔽_p`). -/
theorem pCurvatureOrderOne_sum_eq_zero_iff {F ι : Type*} [Field F] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] [CharP F p] (s : Finset ι) (α β : ι → F) (hβ : Set.InjOn β s) :
    pCurvatureOrderOne p (∑ i ∈ s, RatFunc.C (α i) / (RatFunc.X - RatFunc.C (β i))) = 0 ↔
      ∀ i ∈ s, α i ^ p = α i := by
  have hp : p.Prime := Fact.out
  rw [pCurvatureOrderOne_sum_simple_poles,
    sum_div_X_sub_C_pow_eq_zero_iff s (fun i => α i ^ p - α i) β hβ p hp.pos]
  simp [sub_eq_zero]

/-! ### Part 3: Genuine Algebraic Solutions & Minimal-Polynomial Logarithmic Derivative -/

/-- A first-order ODE `y' = u y` over `K(x)` has a nonzero algebraic solution if there exists
a field extension `E / RatFunc K`, a `K`-derivation `D` on `E` extending `ratDeriv K`, and
a nonzero algebraic element `y : E` over `RatFunc K` satisfying `D y = u · y`. -/
def HasAlgebraicSolution {K : Type*} [Field K] (u : RatFunc K) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra (RatFunc K) E) (_ : Algebra K E)
    (_ : IsScalarTower K (RatFunc K) E) (D : Derivation K E E),
    (∀ f : RatFunc K, D (algebraMap (RatFunc K) E f) =
      algebraMap (RatFunc K) E (ratDeriv K f)) ∧
    ∃ y : E, y ≠ 0 ∧ IsAlgebraic (RatFunc K) y ∧ D y = algebraMap (RatFunc K) E u * y

/-- **Liouville Minimal-Polynomial Lemma**: if `y' = u y` has a nonzero algebraic solution over
`K(x)`, then there exist `d ≥ 1` and `c₀ ≠ 0` in `RatFunc K` with `c₀' / c₀ = d · u`! -/
theorem exists_logDeriv_eq_mul_of_hasAlgebraicSolution {K : Type*} [Field K] [CharZero K]
    {u : RatFunc K} (hsol : HasAlgebraicSolution u) :
    ∃ (d : ℕ) (c₀ : RatFunc K), 1 ≤ d ∧ c₀ ≠ 0 ∧ ratDeriv K c₀ = (d : RatFunc K) * u * c₀ := by
  rcases hsol with ⟨E, _, _, _, _, D, hDext, y, hy0, hyalg, hDy⟩
  have hyint : IsIntegral (RatFunc K) y := IsAlgebraic.isIntegral hyalg
  set P : (RatFunc K)[X] := minpoly (RatFunc K) y
  have hP_monic : P.Monic := minpoly.monic hyint
  have hP_irred : Irreducible P := minpoly.irreducible hyint
  have hP_eval : Polynomial.aeval y P = 0 := minpoly.aeval (RatFunc K) y
  set d : ℕ := P.natDegree
  have hd_pos : 1 ≤ d := minpoly.natDegree_pos hyint
  have hc0_ne : P.coeff 0 ≠ 0 := by
    intro h0
    have hX_dvd : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr h0
    have hX_irred : Irreducible (Polynomial.X : (RatFunc K)[X]) := Polynomial.irreducible_X
    rcases hP_irred.dvd_iff.mp hX_dvd with hunit | hassoc
    · exact absurd (Polynomial.isUnit_iff.mp hunit) (by
        rintro ⟨r, _, hr⟩
        have := congrArg Polynomial.natDegree hr
        simp at this)
    · rcases hassoc with ⟨u', hu'⟩
      have hev := congrArg (Polynomial.aeval y) hu'
      simp only [hP_eval, map_mul, Polynomial.aeval_X, zero_mul] at hev
      exact hy0 hev.symm
  -- Differentiate ∑_{k=0}^d P_k y^k = 0 using D(y) = u y, then subtract d * u * P(y) = 0
  have hDpow : ∀ k : ℕ, D (y ^ k) = (k : RatFunc K) • (algebraMap (RatFunc K) E u * y ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, D.leibniz, ih, hDy]
      simp only [smul_eq_mul, Algebra.smul_def, map_natCast]
      push_cast; ring
  have hDsum : D (Polynomial.aeval y P) =
      ∑ k ∈ range (d + 1),
        algebraMap (RatFunc K) E (ratDeriv K (P.coeff k) + (k : RatFunc K) * u * P.coeff k) * y ^ k := by
    rw [Polynomial.aeval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, D.leibniz, hDext, hDpow k]
    simp only [smul_eq_mul, Algebra.smul_def, map_add, map_mul, map_natCast]
    ring
  rw [hP_eval, map_zero] at hDsum
  -- Form Q(T) = ∑_{k < d} (P_k' + (k - d) u P_k) T^k of degree < d with Q(y) = 0
  let Q : (RatFunc K)[X] := ∑ k ∈ range d,
    Polynomial.C (ratDeriv K (P.coeff k) + ((k : RatFunc K) - (d : RatFunc K)) * u * P.coeff k) *
      Polynomial.X ^ k
  have hQ_eval : Polynomial.aeval y Q = 0 := by
    have hPsum : Polynomial.aeval y P = ∑ k ∈ range (d + 1),
        algebraMap (RatFunc K) E (P.coeff k) * y ^ k := by
      rw [Polynomial.aeval_eq_sum_range]
      simp only [Algebra.smul_def]
      rfl
    have hsub : (0 : E) =
        (∑ k ∈ range (d + 1),
          algebraMap (RatFunc K) E (ratDeriv K (P.coeff k) + (k : RatFunc K) * u * P.coeff k) * y ^ k) -
        algebraMap (RatFunc K) E ((d : RatFunc K) * u) *
          (∑ k ∈ range (d + 1), algebraMap (RatFunc K) E (P.coeff k) * y ^ k) := by
      rw [← hDsum, ← hPsum, hP_eval, mul_zero, sub_zero]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ] at hsub
    have htop : algebraMap (RatFunc K) E (ratDeriv K (P.coeff d) + (d : RatFunc K) * u * P.coeff d) * y ^ d -
        algebraMap (RatFunc K) E ((d : RatFunc K) * u) * (algebraMap (RatFunc K) E (P.coeff d) * y ^ d) = 0 := by
      have hPd : P.coeff d = 1 := hP_monic.leadingCoeff
      rw [hPd, ratDeriv_one, zero_add, mul_one, map_one, one_mul, sub_self]
    rw [htop, add_zero] at hsub
    calc Polynomial.aeval y Q
        = ∑ k ∈ range d,
            algebraMap (RatFunc K) E (ratDeriv K (P.coeff k) + ((k : RatFunc K) - (d : RatFunc K)) * u * P.coeff k) *
              y ^ k := by
          simp [Q, map_sum, map_mul, map_pow]
      _ = ∑ k ∈ range d,
            (algebraMap (RatFunc K) E (ratDeriv K (P.coeff k) + (k : RatFunc K) * u * P.coeff k) * y ^ k -
              algebraMap (RatFunc K) E ((d : RatFunc K) * u) * (algebraMap (RatFunc K) E (P.coeff k) * y ^ k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [map_add, map_sub, map_mul]
          ring
      _ = 0 := hsub.symm
  have hQ_zero : Q = 0 := by
    by_contra hQne
    have hQdeg : Q.natDegree < d := by
      have hsum_lt : ∀ s : Finset ℕ,
          (∀ k ∈ s, (Polynomial.C (ratDeriv K (P.coeff k) +
            ((k : RatFunc K) - (d : RatFunc K)) * u * P.coeff k) * Polynomial.X ^ k).natDegree < d) →
          (∑ k ∈ s, Polynomial.C (ratDeriv K (P.coeff k) +
            ((k : RatFunc K) - (d : RatFunc K)) * u * P.coeff k) * Polynomial.X ^ k).natDegree < d := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simpa using (by omega : 0 < d)
        | @insert a t ha ih =>
          intro hlt
          rw [Finset.sum_insert ha]
          exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
            (max_lt (hlt a (Finset.mem_insert_self a t))
              (ih fun k hk => hlt k (Finset.mem_insert_of_mem hk)))
      refine hsum_lt (range d) fun k hk => ?_
      have hk' : k < d := Finset.mem_range.mp hk
      calc (Polynomial.C _ * Polynomial.X ^ k).natDegree
          ≤ (Polynomial.C _).natDegree + (Polynomial.X ^ k).natDegree := Polynomial.natDegree_mul_le
        _ = k := by rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
        _ < d := hk'
    have hle : (minpoly (RatFunc K) y).natDegree ≤ Q.natDegree :=
      Polynomial.natDegree_le_of_dvd (minpoly.dvd (RatFunc K) y hQ_eval) hQne
    change d ≤ Q.natDegree at hle
    omega
  have hcoeff0 : Q.coeff 0 = 0 := by rw [hQ_zero, Polynomial.coeff_zero]
  have hQ0 : Q.coeff 0 = ratDeriv K (P.coeff 0) + ((0 : RatFunc K) - (d : RatFunc K)) * u * P.coeff 0 := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [hk0.symm]
    · intro h0; exact absurd (Finset.mem_range.mpr hd_pos) h0
  rw [hQ0] at hcoeff0
  refine ⟨d, P.coeff 0, hd_pos, hc0_ne, ?_⟩
  linear_combination hcoeff0

/-- **Converse of Liouville's Lemma**: if `ratDeriv K c₀ = d * u * c₀` with `d ≥ 1` and `c₀ ≠ 0`,
then `y' = u y` has a nonzero algebraic solution in `AdjoinRoot P` for an irreducible factor `P`
of `X^d - C c₀` over `RatFunc K`. -/
theorem hasAlgebraicSolution_of_exists_logDeriv {K : Type} [Field K] [CharZero K]
    {u : RatFunc K} {d : ℕ} {c₀ : RatFunc K} (hd : 1 ≤ d) (hc₀ : c₀ ≠ 0)
    (hlog : ratDeriv K c₀ = (d : RatFunc K) * u * c₀) :
    HasAlgebraicSolution u := by
  let F := RatFunc K
  let f : F[X] := Polynomial.X ^ d - Polynomial.C c₀
  have hf_deg : f.natDegree = d := by
    have hlt : (Polynomial.C c₀).degree < (Polynomial.X ^ d : F[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (by omega : 0 < d))
    have hsub : f = Polynomial.X ^ d + (-Polynomial.C c₀) := sub_eq_add_neg _ _
    rw [hsub, Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using hlt),
      Polynomial.natDegree_X_pow]
  have hf_nu : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
  obtain ⟨P, hP_irred, hP_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_nu hf_ne
  have : Fact (Irreducible P) := ⟨hP_irred⟩
  let E : Type := AdjoinRoot P
  let y : E := AdjoinRoot.root P
  -- Show y^d = algebraMap F E c₀ and y ≠ 0
  rcases hP_dvd with ⟨Q, hPQ⟩
  have hf_eval : Polynomial.aeval y f = 0 := by
    rw [hPQ, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hyd : y ^ d = algebraMap F E c₀ := by
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hf_eval
    exact sub_eq_zero.mp hf_eval
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hc0_map : algebraMap F E c₀ = 0 := by
      rw [← hyd, hy0, zero_pow (by omega : d ≠ 0)]
    exact hc₀ ((map_eq_zero_iff _ (algebraMap F E).injective).mp hc0_map)
  -- Construct K-derivation D₀ : F[X] → E with D₀(C a) = a' and D₀(X) = u * y
  let D0fun : F[X] → E := fun g =>
    (∑ k ∈ range (g.natDegree + 1), algebraMap F E (ratDeriv K (g.coeff k)) * y ^ k) +
      Polynomial.aeval y g.derivative * (algebraMap F E u * y)
  have hD0_eq : ∀ (g : F[X]) (N : ℕ), g.natDegree < N →
      D0fun g = (∑ k ∈ range N, algebraMap F E (ratDeriv K (g.coeff k)) * y ^ k) +
        Polynomial.aeval y g.derivative * (algebraMap F E u * y) := by
    intro g N hN
    dsimp only [D0fun]
    congr 1
    refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk => ?_
    have hge : g.natDegree < k := by
      simp only [Finset.mem_range] at hk; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hge, ratDeriv_zero, map_zero, zero_mul]
  have hD0_add : ∀ g₁ g₂ : F[X], D0fun (g₁ + g₂) = D0fun g₁ + D0fun g₂ := by
    intro g₁ g₂
    set N := max g₁.natDegree g₂.natDegree + 1
    have h1 : g₁.natDegree < N := by omega
    have h2 : g₂.natDegree < N := by omega
    have h12 : (g₁ + g₂).natDegree < N := lt_of_le_of_lt (Polynomial.natDegree_add_le g₁ g₂) (by omega)
    rw [hD0_eq (g₁ + g₂) N h12, hD0_eq g₁ N h1, hD0_eq g₂ N h2, derivative_add, map_add]
    have hsum : ∑ k ∈ range N, algebraMap F E (ratDeriv K ((g₁ + g₂).coeff k)) * y ^ k =
        (∑ k ∈ range N, algebraMap F E (ratDeriv K (g₁.coeff k)) * y ^ k) +
        (∑ k ∈ range N, algebraMap F E (ratDeriv K (g₂.coeff k)) * y ^ k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_add, ratDeriv_add, map_add, add_mul]
    rw [hsum]; ring
  have hD0_monomial : ∀ (k : ℕ) (a : F),
      D0fun (Polynomial.monomial k a) =
        algebraMap F E (ratDeriv K a) * y ^ k +
        algebraMap F E a * ((k : E) * y ^ (k - 1) * (algebraMap F E u * y)) := by
    intro k a
    rw [hD0_eq (Polynomial.monomial k a) (k + 1) (lt_of_le_of_lt (Polynomial.natDegree_monomial_le a) (by omega))]
    rw [Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_monomial, ↓reduceIte, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial, map_mul, map_natCast]
      ring
    · intro j _ hjk
      simp [Polynomial.coeff_monomial, hjk.symm, ratDeriv_zero]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
  have hD0_mul : ∀ g₁ g₂ : F[X],
      D0fun (g₁ * g₂) = D0fun g₁ * Polynomial.aeval y g₂ + Polynomial.aeval y g₁ * D0fun g₂ := by
    intro g₁ g₂
    induction g₁ using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_mul, hD0_add, hp, hq, hD0_add, map_add]; ring
    | monomial k a =>
      induction g₂ using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [mul_add, hD0_add, hp, hq, hD0_add, map_add]; ring
      | monomial m b =>
        rw [Polynomial.monomial_mul_monomial, hD0_monomial, hD0_monomial, hD0_monomial, ratDeriv_mul a b]
        simp only [Polynomial.aeval_monomial, map_add, map_mul]
        have hpow_term : ((k + m : ℕ) : E) * y ^ (k + m - 1) * (algebraMap F E u * y) =
            ((k : E) * y ^ (k - 1) * (algebraMap F E u * y)) * y ^ m +
            y ^ k * ((m : E) * y ^ (m - 1) * (algebraMap F E u * y)) := by
          cases k with
          | zero => simp
          | succ k' =>
            cases m with
            | zero => simp
            | succ m' =>
              have e1 : k' + 1 + (m' + 1) - 1 = k' + m' + 1 := by omega
              rw [e1]; push_cast; ring
        rw [hpow_term, pow_add]; ring
  -- Show D0fun f = 0, hence D0fun P = 0 (since Q(y) ≠ 0 by separability of X^d - c₀)
  have hPy : Polynomial.aeval y P = 0 := by
    dsimp only [y]; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hD0_f : D0fun f = 0 := by
    have hf_sub : f = Polynomial.monomial d 1 + Polynomial.monomial 0 (-c₀) := by
      ext n
      simp only [f, sub_eq_add_neg, Polynomial.coeff_add, Polynomial.coeff_neg,
        Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_monomial]
      by_cases hnd : n = d
      · subst hnd; simp [show n ≠ 0 by omega, show (0 : ℕ) ≠ n by omega]
      · by_cases hn0 : n = 0
        · subst hn0; simp [show d ≠ 0 by omega, show (0 : ℕ) ≠ d by omega]
        · simp [hnd, hn0, Ne.symm hnd, Ne.symm hn0]
    have hneg : ratDeriv K (-c₀) = -ratDeriv K c₀ := ratDeriv_neg c₀
    rw [hf_sub, hD0_add, hD0_monomial, hD0_monomial, hneg, ratDeriv_one]
    simp only [map_zero, zero_mul, zero_add, map_one, one_mul,
      pow_zero, mul_one, Nat.cast_zero]
    have hd_pow : y ^ (d - 1) * (algebraMap F E u * y) = algebraMap F E u * y ^ d := by
      have : y ^ (d - 1) * y = y ^ d := by
        conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ]
      linear_combination algebraMap F E u * this
    have h1 : algebraMap F E (-((d : F) * u * c₀)) + (d : E) * (algebraMap F E u * algebraMap F E c₀) = 0 := by
      have h2 : (d : E) * (algebraMap F E u * algebraMap F E c₀) = algebraMap F E ((d : F) * u * c₀) := by
        rw [map_mul, map_mul, map_natCast]; ring
      have hzero : -((d : F) * u * c₀) + (d : F) * u * c₀ = 0 := by ring
      rw [h2, ← map_add, hzero, map_zero]
    rw [mul_assoc, hd_pow, hyd, hlog]
    change (d : E) * (algebraMap F E u * algebraMap F E c₀) +
      (algebraMap F E (-((d : F) * u * c₀)) + algebraMap F E (-c₀) * 0) = 0
    linear_combination h1
  have hQy_ne : Polynomial.aeval y Q ≠ 0 := by
    have hderiv := congrArg Polynomial.derivative hPQ
    rw [derivative_mul] at hderiv
    have hev := congrArg (Polynomial.aeval y) hderiv
    simp only [f, derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_add, map_mul,
      map_natCast, map_pow, Polynomial.aeval_X, hPy, zero_mul, add_zero] at hev
    intro hQ0
    rw [hQ0, mul_zero] at hev
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    have hne : (d : E) * y ^ (d - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hy_ne)
    exact hne hev
  have hD0_P : D0fun P = 0 := by
    have h := hD0_f
    rw [hPQ, hD0_mul, hPy, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hQy_ne
  -- D0fun vanishes on Ideal.span {P}, so it descends to E = AdjoinRoot P = F[X] ⧸ Ideal.span {P}
  have hD0_ker : ∀ g ∈ Ideal.span ({P} : Set F[X]), D0fun g = 0 := by
    intro g hg
    rcases Ideal.mem_span_singleton.mp hg with ⟨A, rfl⟩
    rw [hD0_mul, hD0_P, zero_mul, zero_add, hPy, zero_mul]
  let D_add : E →+ E := QuotientAddGroup.lift (Ideal.span ({P} : Set F[X])).toAddSubgroup
    (AddMonoidHom.mk' D0fun hD0_add) (fun g hg => hD0_ker g hg)
  have hD_mk : ∀ g : F[X], D_add (AdjoinRoot.mk P g) = D0fun g := fun _ => rfl
  have hD_mul : ∀ x₁ x₂ : E, D_add (x₁ * x₂) = D_add x₁ * x₂ + x₁ * D_add x₂ := by
    intro x₁ x₂
    rcases AdjoinRoot.mk_surjective x₁ with ⟨g₁, rfl⟩
    rcases AdjoinRoot.mk_surjective x₂ with ⟨g₂, rfl⟩
    rw [← map_mul, hD_mk, hD_mk, hD_mk, hD0_mul]
    dsimp only [y]
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq]
  have hD_C : ∀ a : F, D_add (algebraMap F E a) = algebraMap F E (ratDeriv K a) := by
    intro a
    have hC0 : Polynomial.C a = Polynomial.monomial 0 a := by
      ext n; simp [Polynomial.coeff_C]
    have h1 : algebraMap F E a = AdjoinRoot.mk P (Polynomial.monomial 0 a) := by
      rw [← hC0]; rfl
    rw [h1, hD_mk, hD0_monomial]
    simp
  have hD_smul : ∀ (c : K) (x : E), D_add (c • x) = c • D_add x := by
    intro c x
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply K F E]
    change D_add (algebraMap F E (RatFunc.C c) * x) = algebraMap F E (RatFunc.C c) * D_add x
    rw [hD_mul, hD_C, ratDeriv_C, map_zero, zero_mul, zero_add]
  let D : Derivation K E E :=
    { toFun := D_add
      map_add' := D_add.map_add
      map_smul' := hD_smul
      map_one_eq_zero' := by
        change D_add 1 = 0
        have h1 : (1 : E) = algebraMap F E 1 := (map_one _).symm
        rw [h1, hD_C, ratDeriv_one, map_zero]
      leibniz' := fun x₁ x₂ => by
        change D_add (x₁ * x₂) = x₁ • D_add x₂ + x₂ • D_add x₁
        rw [hD_mul, smul_eq_mul, smul_eq_mul, mul_comm (D_add x₁) x₂, add_comm] }
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, D, hD_C, y, hy_ne, ?_, ?_⟩
  · exact ⟨P, hP_irred.ne_zero, by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]⟩
  · have hX1 : (Polynomial.X : F[X]) = Polynomial.monomial 1 1 := by
      ext n; simp [Polynomial.coeff_X, Polynomial.coeff_monomial, eq_comm]
    have hy_mk : y = AdjoinRoot.mk P (Polynomial.monomial 1 1) := by
      rw [← hX1]; rfl
    change D_add y = algebraMap F E u * y
    conv_lhs => rw [hy_mk]
    rw [hD_mk, hD0_monomial, ratDeriv_one]
    simp

/-! ### Part 4: Rothstein–Trager Resultant, Partial Fractions, `thm:RTres`, `prop:TFAEp`, `prop:Put` -/

/-- Rothstein–Trager resultant `R(w) = res_x(b(x), a(x) - w b'(x))` over any commutative ring `R`,
computed with Sylvester degrees `(b.natDegree, b.natDegree - 1)`. -/
def rothsteinTragerOver {R : Type*} [CommRing R] (a b : R[X]) : R[X] :=
  Polynomial.resultant (b.map Polynomial.C)
    (a.map Polynomial.C - Polynomial.C Polynomial.X * (Polynomial.derivative b).map Polynomial.C)
    b.natDegree (b.natDegree - 1)

/-- Integer Rothstein–Trager resultant `R(w) = res_x(b(x), a(x) - w b'(x)) ∈ ℤ[w]`. -/
def rothsteinTrager (a b : ℤ[X]) : ℤ[X] := rothsteinTragerOver a b

lemma rothsteinTragerOver_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : R[X]) (hdeg : (b.map φ).natDegree = b.natDegree) :
    (rothsteinTragerOver a b).map φ = rothsteinTragerOver (a.map φ) (b.map φ) := by
  unfold rothsteinTragerOver
  rw [hdeg]
  let ψ : R[X] →+* S[X] := Polynomial.mapRingHom φ
  have h1 := Polynomial.resultant_map_map (b.map Polynomial.C)
    (a.map Polynomial.C - Polynomial.C Polynomial.X * (Polynomial.derivative b).map Polynomial.C)
    b.natDegree (b.natDegree - 1) ψ
  have hmap_C : ∀ p : R[X], (p.map Polynomial.C).map ψ = (p.map φ).map Polynomial.C := by
    intro p
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1; ext r; simp [ψ]
  have hmap_g : (a.map Polynomial.C - Polynomial.C Polynomial.X * (Polynomial.derivative b).map Polynomial.C).map ψ =
      (a.map φ).map Polynomial.C - Polynomial.C Polynomial.X * (Polynomial.derivative (b.map φ)).map Polynomial.C := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hmap_C, hmap_C,
      Polynomial.derivative_map]
    simp [ψ]
  rw [hmap_C, hmap_g] at h1
  exact h1.symm

/-- **`thm:RTres` (`arXiv:2510.00892v4`)**: over any field `F` in which `b ≠ 0` splits with
simple roots (`∀ β ∈ b.roots, b'.eval β ≠ 0`) and `a = 0 ∨ a.natDegree < b.natDegree`,
the Rothstein–Trager resultant factors explicitly over its residues `a(β) / b'(β)`:
`R(w) = (-1)^n * res(b, b') * ∏_{β ∈ b.roots} (w - a(β) / b'(β))`. -/
theorem rothsteinTragerOver_eq_prod_residues {F : Type*} [Field F]
    (a b : F[X]) (hb : b ≠ 0) (hdeg : 1 ≤ b.natDegree) (hsplit : b.Splits)
    (hsimple : ∀ β ∈ b.roots, b.derivative.eval β ≠ 0)
    (hdeg_lt : a = 0 ∨ a.natDegree < b.natDegree) :
    rothsteinTragerOver a b =
      Polynomial.C ((-1 : F) ^ b.natDegree * b.resultant b.derivative b.natDegree (b.natDegree - 1)) *
        (b.roots.map (fun β => Polynomial.X - Polynomial.C (a.eval β / b.derivative.eval β))).prod := by
  set n : ℕ := b.natDegree
  set g : (F[X])[X] := a.map Polynomial.C - Polynomial.C Polynomial.X * b.derivative.map Polynomial.C
  have hg_le : g.natDegree ≤ n - 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · rcases hdeg_lt with rfl | hlt
      · simp
      · rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]; omega
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add,
        Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]
      exact Polynomial.natDegree_derivative_le b
  -- Compute resultant (b.map C) g n (n - 1) over CommRing F[X] using resultant_mul_left & resultant_X_sub_C_left
  have hprod_aux : ∀ s : Multiset F,
      ((s.map (fun β => Polynomial.X - Polynomial.C (Polynomial.C β))).prod).natDegree = s.card ∧
      ((s.map (fun β => Polynomial.X - Polynomial.C (Polynomial.C β))).prod).resultant g s.card (n - 1) =
        (s.map (fun β => g.eval (Polynomial.C β))).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨by simp, ?_⟩
      simp
    | @cons β t ih =>
      have hmon : ((t.map (fun r => Polynomial.X - Polynomial.C (Polynomial.C r))).prod).Monic :=
        Polynomial.monic_multiset_prod_of_monic t (fun r => Polynomial.X - Polynomial.C (Polynomial.C r))
          fun r _ => Polynomial.monic_X_sub_C _
      have hdeg_cons : ((Polynomial.X - Polynomial.C (Polynomial.C β)) *
          (t.map (fun r => Polynomial.X - Polynomial.C (Polynomial.C r))).prod).natDegree = t.card + 1 := by
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hmon.ne_zero,
          Polynomial.natDegree_X_sub_C, ih.1, add_comm]
      refine ⟨by simpa [Multiset.map_cons, Multiset.prod_cons] using hdeg_cons, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
      have hmul := Polynomial.resultant_mul_left (Polynomial.X - Polynomial.C (Polynomial.C β))
        ((t.map (fun r => Polynomial.X - Polynomial.C (Polynomial.C r))).prod) g (n - 1) hg_le
      rw [Polynomial.natDegree_X_sub_C, ih.1, add_comm 1 t.card] at hmul
      rw [hmul, Polynomial.resultant_X_sub_C_left g (n - 1) (Polynomial.C β) hg_le, ih.2]
  have hfac := hsplit.eq_prod_roots
  have hcard : b.roots.card = n := hsplit.natDegree_eq_card_roots.symm
  have hb_map : b.map Polynomial.C =
      Polynomial.C (Polynomial.C b.leadingCoeff) *
        (b.roots.map (fun β => Polynomial.X - Polynomial.C (Polynomial.C β))).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun β _ => by simp
  have hRT_eval : rothsteinTragerOver a b =
      Polynomial.C (b.leadingCoeff ^ (n - 1)) *
        (b.roots.map (fun β => Polynomial.C (a.eval β) - Polynomial.X * Polynomial.C (b.derivative.eval β))).prod := by
    unfold rothsteinTragerOver
    rw [hb_map]
    set P := (b.roots.map (fun β => Polynomial.X - Polynomial.C (Polynomial.C β))).prod
    have hmul := Polynomial.resultant_mul_left (Polynomial.C (Polynomial.C b.leadingCoeff)) P g (n - 1) hg_le
    rw [Polynomial.natDegree_C, zero_add, (hprod_aux b.roots).1, hcard] at hmul
    have hP_res : P.resultant g n (n - 1) = (b.roots.map (fun β => g.eval (Polynomial.C β))).prod := by
      have h := (hprod_aux b.roots).2
      rw [hcard] at h
      exact h
    rw [hmul, hP_res]
    have hC : (Polynomial.C (Polynomial.C b.leadingCoeff)).resultant g 0 (n - 1) =
        Polynomial.C (b.leadingCoeff ^ (n - 1)) := by
      simp [map_pow]
    rw [hC]
    congr 1
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun β _ => ?_)
    have hev_map : ∀ p : F[X], (p.map Polynomial.C).eval (Polynomial.C β) = Polynomial.C (p.eval β) := by
      intro p
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_eval_map]
      simp [Polynomial.eval_map]
    simp only [g, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hev_map]
  -- Factor -b'(β) out of each linear factor C (a β) - X * C (b' β)!
  have hfactor : (b.roots.map (fun β => Polynomial.C (a.eval β) - Polynomial.X * Polynomial.C (b.derivative.eval β))).prod =
      Polynomial.C ((-1 : F) ^ n * (b.roots.map (fun β => b.derivative.eval β)).prod) *
        (b.roots.map (fun β => Polynomial.X - Polynomial.C (a.eval β / b.derivative.eval β))).prod := by
    have hmap_eq : b.roots.map (fun β => Polynomial.C (a.eval β) - Polynomial.X * Polynomial.C (b.derivative.eval β)) =
        b.roots.map (fun β => Polynomial.C (-(b.derivative.eval β)) *
          (Polynomial.X - Polynomial.C (a.eval β / b.derivative.eval β))) := by
      refine Multiset.map_congr rfl fun β hβ => ?_
      have hne : b.derivative.eval β ≠ 0 := hsimple β hβ
      rw [mul_sub, ← map_mul, neg_mul, mul_div_cancel₀ _ hne]
      simp [map_neg]; ring
    rw [hmap_eq]
    have hprod_mul : ∀ s : Multiset F,
        (s.map (fun β => Polynomial.C (-(b.derivative.eval β)) *
            (Polynomial.X - Polynomial.C (a.eval β / b.derivative.eval β)))).prod =
          Polynomial.C ((-1 : F) ^ s.card * (s.map (fun β => b.derivative.eval β)).prod) *
            (s.map (fun β => Polynomial.X - Polynomial.C (a.eval β / b.derivative.eval β))).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons β t ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, Multiset.map_cons,
          Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
        simp only [map_neg, map_mul, map_one]
        ring
    rw [hprod_mul b.roots, hcard]
  have hres_b : b.resultant b.derivative n (n - 1) =
      b.leadingCoeff ^ (n - 1) * (b.roots.map (fun β => b.derivative.eval β)).prod :=
    resultant_eq_leadingCoeff_pow_mul_prod_eval hb hsplit (Polynomial.natDegree_derivative_le b)
  rw [hRT_eval, hfactor, ← mul_assoc, ← map_mul, hres_b]
  congr 2; ring

/-- The leading coefficient of `rothsteinTrager a b` equals `(-1)^(deg b) * res(b, b')`, so
its absolute value is `Δ_b = polyDiscRes b`. -/
theorem rothsteinTrager_leadingCoeff (a b : ℤ[X]) (hdeg : 1 ≤ b.natDegree)
    (hΔ : polyDiscRes b ≠ 0) (hdeg_lt : a = 0 ∨ a.natDegree < b.natDegree) :
    (rothsteinTrager a b).leadingCoeff =
      (-1 : ℤ) ^ b.natDegree * b.resultant b.derivative ∧
    (rothsteinTrager a b).natDegree = b.natDegree := by
  have hb_ne : b ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  set bC : ℂ[X] := b.map (Int.castRingHom ℂ)
  set aC : ℂ[X] := a.map (Int.castRingHom ℂ)
  have hbC_deg : bC.natDegree = b.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) b
  have hbC_ne : bC ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hb_ne
  have hbC_split : bC.Splits := IsAlgClosed.splits bC
  have hderiv_deg : b.derivative.natDegree = b.natDegree - 1 := natDegree_derivative_int hdeg
  have hres_ne : bC.resultant bC.derivative bC.natDegree (bC.natDegree - 1) ≠ 0 := by
    rw [hbC_deg, show bC.derivative = b.derivative.map (Int.castRingHom ℂ) from Polynomial.derivative_map b _,
      ← hderiv_deg, Polynomial.resultant_map_map]
    exact Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hΔ)
  have hsimple : ∀ β ∈ bC.roots, bC.derivative.eval β ≠ 0 := by
    rw [resultant_eq_leadingCoeff_pow_mul_prod_eval hbC_ne hbC_split (Polynomial.natDegree_derivative_le bC)] at hres_ne
    intro β hβ h0
    exact (mul_ne_zero_iff.mp hres_ne).2 (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨β, hβ, h0⟩))
  have hdeg_ltC : aC = 0 ∨ aC.natDegree < bC.natDegree := by
    rcases hdeg_lt with rfl | hlt
    · exact Or.inl (by simp [aC])
    · right; rw [hbC_deg, Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ))]; exact hlt
  have hRT_C := rothsteinTragerOver_eq_prod_residues aC bC hbC_ne (by omega) hbC_split hsimple hdeg_ltC
  have hmap_RT : (rothsteinTrager a b).map (Int.castRingHom ℂ) = rothsteinTragerOver aC bC :=
    rothsteinTragerOver_map (Int.castRingHom ℂ) a b hbC_deg
  have hmonic : (bC.roots.map (fun β => Polynomial.X - Polynomial.C (aC.eval β / bC.derivative.eval β))).prod.Monic :=
    Polynomial.monic_multiset_prod_of_monic bC.roots _ fun β _ => Polynomial.monic_X_sub_C _
  have hprod_deg : (bC.roots.map (fun β => Polynomial.X - Polynomial.C (aC.eval β / bC.derivative.eval β))).prod.natDegree =
      b.natDegree := by
    have hcard : bC.roots.card = b.natDegree := by rw [← hbC_deg]; exact hbC_split.natDegree_eq_card_roots.symm
    have haux : ∀ s : Multiset ℂ,
        (s.map (fun β => Polynomial.X - Polynomial.C (aC.eval β / bC.derivative.eval β))).prod.natDegree = s.card := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons β t ih =>
        have hm : (t.map (fun r => Polynomial.X - Polynomial.C (aC.eval r / bC.derivative.eval r))).prod.Monic :=
          Polynomial.monic_multiset_prod_of_monic t _ fun r _ => Polynomial.monic_X_sub_C _
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
          Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hm.ne_zero,
          Polynomial.natDegree_X_sub_C, ih, add_comm]
    rw [haux bC.roots, hcard]
  have hc_ne : (-1 : ℂ) ^ bC.natDegree * bC.resultant bC.derivative bC.natDegree (bC.natDegree - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hres_ne
  have hdeg_C : ((rothsteinTrager a b).map (Int.castRingHom ℂ)).natDegree = b.natDegree := by
    rw [hmap_RT, hRT_C, Polynomial.natDegree_C_mul hc_ne, hprod_deg]
  have hlc_C : ((rothsteinTrager a b).map (Int.castRingHom ℂ)).leadingCoeff =
      (-1 : ℂ) ^ bC.natDegree * bC.resultant bC.derivative bC.natDegree (bC.natDegree - 1) := by
    rw [hmap_RT, hRT_C, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]
  refine ⟨?_, ?_⟩
  · apply Int.cast_injective (α := ℂ)
    have h1 : ((rothsteinTrager a b).leadingCoeff : ℂ) =
        ((rothsteinTrager a b).map (Int.castRingHom ℂ)).leadingCoeff := by
      rw [Polynomial.leadingCoeff_map_of_injective (Int.cast_injective (α := ℂ))]
      rfl
    rw [h1, hlc_C, hbC_deg,
      show bC.derivative = b.derivative.map (Int.castRingHom ℂ) from Polynomial.derivative_map b _,
      ← hderiv_deg, Polynomial.resultant_map_map]
    push_cast; rfl
  · rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) (Int.cast_injective (α := ℂ)) (rothsteinTrager a b), hdeg_C]

/-- Partial fraction decomposition for simple poles over any field `F`:
if `b` splits with distinct roots (`b.roots.Nodup`) and `a = 0 ∨ deg a < deg b`, then
`a / b = ∑_{β ∈ b.roots.toFinset} (a(β) / b'(β)) / (X - β)`. -/
theorem partial_fraction_simple_poles {F : Type*} [Field F] [DecidableEq F]
    (a b : F[X]) (hb : b ≠ 0) (hsplit : b.Splits) (hnodup : b.roots.Nodup)
    (hdeg_lt : a = 0 ∨ a.natDegree < b.natDegree) :
    algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) b =
      ∑ β ∈ b.roots.toFinset,
        RatFunc.C (a.eval β / b.derivative.eval β) / (RatFunc.X - RatFunc.C β) := by
  set s : Finset F := b.roots.toFinset
  have hsb : b = Polynomial.C b.leadingCoeff * ∏ γ ∈ s, (Polynomial.X - Polynomial.C γ) := by
    have hfac := hsplit.eq_prod_roots
    have hto : (b.roots.map (fun γ => Polynomial.X - Polynomial.C γ)).prod =
        ∏ γ ∈ s, (Polynomial.X - Polynomial.C γ) := by
      have hval : s.val = b.roots := Multiset.toFinset_val _ |>.trans (Multiset.dedup_eq_self.mpr hnodup)
      simp [Finset.prod, hval]
    rw [← hto]
    exact hfac
  have hs_card : s.card = b.natDegree := by
    have hval : s.val = b.roots := Multiset.toFinset_val _ |>.trans (Multiset.dedup_eq_self.mpr hnodup)
    change s.val.card = b.natDegree
    rw [hval]
    exact hsplit.natDegree_eq_card_roots.symm
  have hderiv_eval : ∀ β ∈ s,
      b.derivative.eval β = b.leadingCoeff * ∏ γ ∈ s.erase β, (β - γ) := by
    intro β hβ
    have hsplit_β : b = (Polynomial.X - Polynomial.C β) *
        (Polynomial.C b.leadingCoeff * ∏ γ ∈ s.erase β, (Polynomial.X - Polynomial.C γ)) := by
      conv_lhs => rw [hsb]
      rw [← Finset.mul_prod_erase s (fun γ => Polynomial.X - Polynomial.C γ) hβ]
      ring
    have hder := congrArg Polynomial.derivative hsplit_β
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hder
    have hev := congrArg (Polynomial.eval β) hder
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
      eval_prod] at hev
    exact hev
  have hderiv_ne : ∀ β ∈ s, b.derivative.eval β ≠ 0 := by
    intro β hβ
    rw [hderiv_eval β hβ]
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb) (Finset.prod_ne_zero_iff.mpr fun γ hγ => ?_)
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hγ).1.symm
  let P : F[X] := ∑ β ∈ s, Polynomial.C (a.eval β / b.derivative.eval β) *
    (Polynomial.C b.leadingCoeff * ∏ γ ∈ s.erase β, (Polynomial.X - Polynomial.C γ))
  -- Show a = P because deg (a - P) < s.card and (a - P).eval β = 0 for all β ∈ s!
  have ha_eq_P : a = P := by
    have hP_deg : P = 0 ∨ P.natDegree < s.card := by
      by_cases hP0 : P = 0
      · exact Or.inl hP0
      · right
        have hs_pos : 0 < s.card := by
          by_contra h0; push Not at h0
          have hs_emp : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
          simp [P, hs_emp] at hP0
        have hsum_lt : ∀ t : Finset F,
            (∀ β ∈ t, (Polynomial.C (a.eval β / b.derivative.eval β) *
              (Polynomial.C b.leadingCoeff * ∏ γ ∈ s.erase β, (Polynomial.X - Polynomial.C γ))).natDegree < s.card) →
            (∑ β ∈ t, Polynomial.C (a.eval β / b.derivative.eval β) *
              (Polynomial.C b.leadingCoeff * ∏ γ ∈ s.erase β, (Polynomial.X - Polynomial.C γ))).natDegree < s.card := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; simpa using hs_pos
          | @insert x u hx ih =>
            intro hlt
            rw [Finset.sum_insert hx]
            exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
              (max_lt (hlt x (Finset.mem_insert_self x u))
                (ih fun β hβ => hlt β (Finset.mem_insert_of_mem hβ)))
        refine hsum_lt s fun β hβ => ?_
        refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
        simp_rw [Polynomial.natDegree_X_sub_C]
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hβ]
        exact Nat.sub_lt hs_pos one_pos
    have hdiff_eval : ∀ β ∈ s, (a - P).eval β = 0 := by
      intro β hβ
      rw [eval_sub, sub_eq_zero]
      have hP_ev : P.eval β = a.eval β := by
        simp only [P, Polynomial.eval_finsetSum]
        rw [Finset.sum_eq_single β]
        · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
          rw [← hderiv_eval β hβ, div_mul_cancel₀ _ (hderiv_ne β hβ)]
        · intro γ hγ hγβ
          simp only [eval_mul, eval_C, eval_prod]
          have hβ_mem : β ∈ s.erase γ := Finset.mem_erase.mpr ⟨hγβ.symm, hβ⟩
          have h0 : ∏ x ∈ s.erase γ, (Polynomial.X - Polynomial.C x).eval β = 0 :=
            Finset.prod_eq_zero hβ_mem (by simp)
          rw [h0, mul_zero, mul_zero]
        · intro hn; exact absurd hβ hn
      exact hP_ev.symm
    by_contra hne
    have hsub_ne : a - P ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (a - P).natDegree < s.card := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
      · rcases hdeg_lt with rfl | hlt
        · rw [Polynomial.natDegree_zero]
          by_contra h0; push Not at h0
          have hs_emp : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
          exact hsub_ne (by simp [P, hs_emp])
        · rwa [hs_card]
      · rcases hP_deg with hP0 | hlt
        · rw [hP0, Polynomial.natDegree_zero]
          by_contra h0; push Not at h0
          have hs_emp : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
          rw [hs_emp, Finset.card_empty] at hs_card
          rcases hdeg_lt with rfl | hlt'
          · exact hsub_ne (by simp [hP0])
          · omega
        · exact hlt
    have hsub_roots : s ⊆ (a - P).roots.toFinset := fun β hβ =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr (hdiff_eval β hβ))
    have hcard_le : s.card ≤ (a - P).natDegree :=
      le_trans (Finset.card_le_card hsub_roots)
        (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' (a - P)))
    omega
  -- Divide a = P by b in RatFunc F
  have hb_rf : algebraMap F[X] (RatFunc F) b ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hb
  rw [div_eq_iff hb_rf, Finset.sum_mul]
  conv_lhs => rw [ha_eq_P]
  simp only [P, map_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  set Q_β : F[X] := Polynomial.C b.leadingCoeff * ∏ γ ∈ s.erase β, (Polynomial.X - Polynomial.C γ)
  have hb_β : b = (Polynomial.X - Polynomial.C β) * Q_β := by
    conv_lhs => rw [hsb]
    rw [← Finset.mul_prod_erase s (fun γ => Polynomial.X - Polynomial.C γ) hβ]
    dsimp only [Q_β]; ring
  have hXne : RatFunc.X - RatFunc.C β ≠ 0 := by
    intro h0
    exact Polynomial.X_sub_C_ne_zero β
      ((map_eq_zero_iff _ (RatFunc.algebraMap_injective F)).mp (by simpa [map_sub] using h0))
  conv_lhs => rw [map_mul]
  conv_rhs => arg 2; rw [hb_β, map_mul, map_sub]
  change RatFunc.C (a.eval β / b.derivative.eval β) * algebraMap F[X] (RatFunc F) Q_β =
    RatFunc.C (a.eval β / b.derivative.eval β) / (RatFunc.X - RatFunc.C β) *
      ((RatFunc.X - RatFunc.C β) * algebraMap F[X] (RatFunc F) Q_β)
  field_simp [hXne]

lemma mapRingHom_nonZeroDivisors_le {K F : Type*} [Field K] [Field F] (φ : K →+* F) :
    nonZeroDivisors K[X] ≤ Submonoid.comap (Polynomial.mapRingHom φ) (nonZeroDivisors F[X]) := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  exact (Polynomial.map_ne_zero_iff φ.injective).mpr hp

/-- Ring homomorphism `RatFunc K →+* RatFunc F` induced by a field embedding `φ : K →+* F`. -/
def ratFuncMap {K F : Type*} [Field K] [Field F] (φ : K →+* F) : RatFunc K →+* RatFunc F :=
  IsLocalization.map (RatFunc F) (Polynomial.mapRingHom φ) (mapRingHom_nonZeroDivisors_le φ)

lemma ratFuncMap_algebraMap {K F : Type*} [Field K] [Field F] (φ : K →+* F) (p : K[X]) :
    ratFuncMap φ (algebraMap K[X] (RatFunc K) p) = algebraMap F[X] (RatFunc F) (p.map φ) :=
  IsLocalization.map_eq (mapRingHom_nonZeroDivisors_le φ) p

/-- Compatibility of `ratDeriv` with a field embedding `φ : K →+* F` via `ratFuncMap`. -/
lemma ratDeriv_map_eq {K F : Type*} [Field K] [Field F] (φ : K →+* F)
    (a b : K[X]) (hb : b ≠ 0) :
    ratFuncMap φ (ratDeriv K (algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b)) =
      ratDeriv F (algebraMap F[X] (RatFunc F) (a.map φ) / algebraMap F[X] (RatFunc F) (b.map φ)) := by
  have hbF : b.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hb
  rw [ratDeriv_div a b hb, ratDeriv_div (a.map φ) (b.map φ) hbF]
  rw [map_div₀, map_pow, ratFuncMap_algebraMap, ratFuncMap_algebraMap, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_mul, Polynomial.derivative_map, Polynomial.derivative_map]

lemma ratDeriv_iter_map_eq {K F : Type*} [Field K] [Field F] (φ : K →+* F) (k : ℕ) (u : RatFunc K) :
    ratFuncMap φ ((ratDeriv K)^[k] u) = (ratDeriv F)^[k] (ratFuncMap φ u) := by
  have hstep : ∀ v : RatFunc K, ratFuncMap φ (ratDeriv K v) = ratDeriv F (ratFuncMap φ v) := by
    intro v
    have hv : v = algebraMap K[X] (RatFunc K) v.num / algebraMap K[X] (RatFunc K) v.denom :=
      (RatFunc.num_div_denom v).symm
    have hmapv : ratFuncMap φ v = algebraMap F[X] (RatFunc F) (v.num.map φ) /
        algebraMap F[X] (RatFunc F) (v.denom.map φ) := by
      conv_lhs => rw [hv]
      rw [map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap]
    conv_lhs => rw [hv]
    rw [hmapv]
    exact ratDeriv_map_eq φ v.num v.denom (RatFunc.denom_ne_zero v)
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]

/-- **`prop:TFAEp` & `prop:Put` (`arXiv:2510.00892v4`)**: for `a, b ∈ ℤ[X]` with `1 ≤ deg b`,
`a = 0 ∨ deg a < deg b`, and prime `p ∤ Δ_b = polyDiscRes b`, the order-one `p`-curvature of
`y' = (a/b) y` mod `p` vanishes iff the Rothstein–Trager resultant `R(w) mod p` splits in `𝔽_p[w]`. -/
theorem pCurvatureOrderOne_eq_zero_iff_rothsteinTrager_splits
    (a b : ℤ[X]) (hdeg : 1 ≤ b.natDegree) (hdeg_lt : a = 0 ∨ a.natDegree < b.natDegree)
    {p : ℕ} [Fact p.Prime] (hndvd : ¬ p ∣ polyDiscRes b) :
    let φ := Int.castRingHom (ZMod p)
    let up : RatFunc (ZMod p) := algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (a.map φ) /
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (b.map φ)
    pCurvatureOrderOne p up = 0 ↔ ((rothsteinTrager a b).map φ).Splits := by
  classical
  intro φ up
  have hp : p.Prime := Fact.out
  set bp : (ZMod p)[X] := b.map φ
  set ap : (ZMod p)[X] := a.map φ
  have hlc_ndvd : ¬ ((p : ℤ) ∣ b.leadingCoeff) :=
    not_dvd_leadingCoeff_of_not_dvd_polyDiscRes hdeg hp hndvd
  have hlc_ne : φ b.leadingCoeff ≠ 0 := fun h0 =>
    hlc_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hbp_deg : bp.natDegree = b.natDegree :=
    natDegree_map_eq_of_lc_ne_zero φ hlc_ne
  have hbp_ne : bp ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hbp_deg; omega
  -- Pass to F = bp.SplittingField (char p field where bp splits)
  let F := bp.SplittingField
  let ι : ZMod p →+* F := algebraMap (ZMod p) F
  have : CharP F p := charP_of_injective_algebraMap ι.injective p
  set bF : F[X] := bp.map ι
  set aF : F[X] := ap.map ι
  have hbF_deg : bF.natDegree = b.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective, hbp_deg]
  have hbF_ne : bF ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hbp_ne
  have hbF_split : bF.Splits := Polynomial.SplittingField.splits bp
  have hderiv_deg : b.derivative.natDegree = b.natDegree - 1 := natDegree_derivative_int hdeg
  have hresF_ne : bF.resultant bF.derivative bF.natDegree (bF.natDegree - 1) ≠ 0 := by
    have hcomp : ι.comp φ = Int.castRingHom F := by ext; simp [ι, φ]
    have hbF_int : bF = b.map (Int.castRingHom F) := by rw [← hcomp, ← Polynomial.map_map]
    have hbF_der : bF.derivative = b.derivative.map (Int.castRingHom F) := by
      rw [hbF_int, Polynomial.derivative_map]
    rw [hbF_deg, hbF_der, ← hderiv_deg, hbF_int, Polynomial.resultant_map_map, ← hcomp]
    intro h0
    have h0p : φ (b.resultant b.derivative) = 0 := ι.injective (by simpa using h0)
    exact hndvd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0p))
  have hsimpleF : ∀ β ∈ bF.roots, bF.derivative.eval β ≠ 0 := by
    rw [resultant_eq_leadingCoeff_pow_mul_prod_eval hbF_ne hbF_split (Polynomial.natDegree_derivative_le bF)] at hresF_ne
    intro β hβ h0
    exact (mul_ne_zero_iff.mp hresF_ne).2 (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨β, hβ, h0⟩))
  have hnodupF : bF.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro β
    by_contra hgt; push Not at hgt
    have hrep : Multiset.replicate 2 β ≤ bF.roots := Multiset.le_count_iff_replicate_le.mp hgt
    obtain ⟨s, hs⟩ := Multiset.le_iff_exists_add.mp hrep
    have hdvd2 : (Polynomial.X - Polynomial.C β) ^ 2 ∣ bF := by
      rw [hbF_split.eq_prod_roots, hs, Multiset.map_add, Multiset.prod_add,
        Multiset.map_replicate, Multiset.prod_replicate]
      exact ⟨Polynomial.C bF.leadingCoeff * (s.map (fun a => Polynomial.X - Polynomial.C a)).prod, by ring⟩
    rcases hdvd2 with ⟨Q, hQ⟩
    have hder := congrArg Polynomial.derivative hQ
    rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one] at hder
    have hev := congrArg (Polynomial.eval β) hder
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] at hev
    norm_num at hev
    exact hsimpleF β (Multiset.count_pos.mp (by omega)) hev
  have hdeg_ltF : aF = 0 ∨ aF.natDegree < bF.natDegree := by
    rcases hdeg_lt with rfl | hlt
    · exact Or.inl (by simp [aF, ap])
    · right
      rw [hbF_deg, Polynomial.natDegree_map_eq_of_injective ι.injective]
      exact lt_of_le_of_lt Polynomial.natDegree_map_le hlt
  -- Relate pCurvatureOrderOne p up = 0 to pCurvatureOrderOne p (aF / bF) = 0 via ratFuncMap
  let mapRF : RatFunc (ZMod p) →+* RatFunc F := ratFuncMap ι
  have hmap_up : mapRF up = algebraMap F[X] (RatFunc F) aF / algebraMap F[X] (RatFunc F) bF := by
    simp only [up, map_div₀, mapRF, ratFuncMap_algebraMap, aF, bF, ap, bp]
  have hpcurv_iff : pCurvatureOrderOne p up = 0 ↔
      pCurvatureOrderOne p (algebraMap F[X] (RatFunc F) aF / algebraMap F[X] (RatFunc F) bF) = 0 := by
    rw [← map_eq_zero_iff mapRF mapRF.injective]
    unfold pCurvatureOrderOne
    rw [map_add, map_pow]
    change (ratFuncMap ι up) ^ p + ratFuncMap ι ((ratDeriv (ZMod p))^[p - 1] up) = 0 ↔ _
    rw [ratDeriv_iter_map_eq ι (p - 1) up, hmap_up]
  rw [hpcurv_iff, partial_fraction_simple_poles aF bF hbF_ne hbF_split hnodupF hdeg_ltF,
    pCurvatureOrderOne_sum_eq_zero_iff _ (fun β => aF.eval β / bF.derivative.eval β) (fun β => β)
      (fun _ _ _ _ h => h)]
  -- Express ((rothsteinTrager a b).map φ).map ι via thm:RTres!
  have hRT_F : ((rothsteinTrager a b).map φ).map ι =
      Polynomial.C ((-1 : F) ^ bF.natDegree * bF.resultant bF.derivative bF.natDegree (bF.natDegree - 1)) *
        (bF.roots.map (fun β => Polynomial.X - Polynomial.C (aF.eval β / bF.derivative.eval β))).prod := by
    have h1 : (rothsteinTrager a b).map φ = rothsteinTragerOver ap bp :=
      rothsteinTragerOver_map φ a b hbp_deg
    have h2 : (rothsteinTragerOver ap bp).map ι = rothsteinTragerOver aF bF :=
      rothsteinTragerOver_map ι ap bp (Polynomial.natDegree_map_eq_of_injective ι.injective bp)
    rw [h1, h2]
    exact rothsteinTragerOver_eq_prod_residues aF bF hbF_ne (by omega) hbF_split hsimpleF hdeg_ltF
  -- Key finite-field equivalence: x ∈ F satisfies x^p = x ↔ ∃ c : ZMod p, ι c = x!
  have hfermat : ∀ x : F, x ^ p = x ↔ ∃ c : ZMod p, ι c = x := by
    intro x
    constructor
    · intro hxp
      -- X^p - X = ∏_{c : ZMod p} (X - C (ι c)) in F[X] (both monic of degree p, distinct roots ι c)
      let P_f : F[X] := Polynomial.X ^ p - Polynomial.X
      let Q_f : F[X] := ∏ c : ZMod p, (Polynomial.X - Polynomial.C (ι c))
      have hQ_deg : Q_f.natDegree = p := by
        rw [Polynomial.natDegree_prod Finset.univ _ (fun c _ => Polynomial.X_sub_C_ne_zero _)]
        simp_rw [Polynomial.natDegree_X_sub_C]
        simp [ZMod.card]
      have hQ_monic : Q_f.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C _
      have hP_deg : P_f.natDegree = p := by
        have hlt : (Polynomial.X : F[X]).degree < (Polynomial.X ^ p : F[X]).degree := by
          rw [Polynomial.degree_X, Polynomial.degree_X_pow]
          exact_mod_cast hp.one_lt
        rw [show P_f = Polynomial.X ^ p + (-Polynomial.X) from sub_eq_add_neg _ _,
          Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using hlt), Polynomial.natDegree_X_pow]
      have hP_monic : P_f.Monic := by
        have hlt : (Polynomial.X : F[X]).degree < (Polynomial.X ^ p : F[X]).degree := by
          rw [Polynomial.degree_X, Polynomial.degree_X_pow]
          exact_mod_cast hp.one_lt
        exact (Polynomial.monic_X_pow p).sub_of_left hlt
      have hPQ : P_f = Q_f := by
        by_contra hne
        have hsub_ne : P_f - Q_f ≠ 0 := sub_ne_zero.mpr hne
        have hsub_deg : (P_f - Q_f).natDegree < p := by
          have hle : (P_f - Q_f).natDegree ≤ p := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hP_deg.le hQ_deg.le)
          refine lt_of_le_of_ne hle ?_
          intro heq
          have hc0 : (P_f - Q_f).coeff p = 0 := by
            rw [Polynomial.coeff_sub,
              show P_f.coeff p = 1 by rw [← hP_monic.leadingCoeff, Polynomial.leadingCoeff, hP_deg],
              show Q_f.coeff p = 1 by rw [← hQ_monic.leadingCoeff, Polynomial.leadingCoeff, hQ_deg],
              sub_self]
          have hlc := Polynomial.leadingCoeff_ne_zero.mpr hsub_ne
          rw [Polynomial.leadingCoeff, heq] at hlc
          exact hlc hc0
        have hroots : Finset.univ.image ι ⊆ (P_f - Q_f).roots.toFinset := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
          refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr ?_)
          rw [Polynomial.IsRoot.def]
          simp only [P_f, Q_f, eval_sub, eval_pow, eval_X, eval_prod, eval_C]
          have hcp : (ι c) ^ p = ι c := by rw [← map_pow, ZMod.pow_card]
          have hq0 : ∏ d : ZMod p, (ι c - ι d) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ c) (sub_self _)
          rw [hcp, sub_self, hq0, sub_self]
        have hcard : p ≤ (P_f - Q_f).natDegree := by
          calc p = (Finset.univ : Finset (ZMod p)).card := (ZMod.card p).symm
            _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ ι.injective).symm
            _ ≤ (P_f - Q_f).roots.toFinset.card := Finset.card_le_card hroots
            _ ≤ (P_f - Q_f).roots.card := Multiset.toFinset_card_le _
            _ ≤ (P_f - Q_f).natDegree := Polynomial.card_roots' _
        omega
      have hev : Q_f.eval x = 0 := by
        rw [← hPQ]; simp [P_f, hxp]
      simp only [Q_f, eval_prod, eval_sub, eval_X, eval_C] at hev
      rw [Finset.prod_eq_zero_iff] at hev
      rcases hev with ⟨c, _, hc⟩
      exact ⟨c, (sub_eq_zero.mp hc).symm⟩
    · rintro ⟨c, rfl⟩
      rw [← map_pow, ZMod.pow_card]
  -- Now finish the iff: (∀ β ∈ bF.roots.toFinset, residue^p = residue) ↔ ((rothsteinTrager a b).map φ).Splits!
  have hcF_ne : (-1 : F) ^ bF.natDegree * bF.resultant bF.derivative bF.natDegree (bF.natDegree - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hresF_ne
  constructor
  · intro hall
    -- Lift multiset of residues from F to ZMod p!
    have hlift : ∀ s : Multiset F, (∀ x ∈ s, ∃ c : ZMod p, ι c = x) →
        ∃ t : Multiset (ZMod p), t.map ι = s := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | @cons x s' ih =>
        intro hs
        obtain ⟨c, hc⟩ := hs x (Multiset.mem_cons_self x s')
        obtain ⟨t', ht'⟩ := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
        exact ⟨c ::ₘ t', by rw [Multiset.map_cons, ht', hc]⟩
    have hres_mem : ∀ x ∈ bF.roots.map (fun β => aF.eval β / bF.derivative.eval β),
        ∃ c : ZMod p, ι c = x := by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨β, hβ, rfl⟩
      exact (hfermat _).mp (hall β (Multiset.mem_toFinset.mpr hβ))
    obtain ⟨t, ht⟩ := hlift _ hres_mem
    have hlc_RT : ((rothsteinTrager a b).map φ).leadingCoeff ≠ 0 := by
      intro h0
      have hmap0 : (((rothsteinTrager a b).map φ).map ι).leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff_map_of_injective ι.injective, h0, map_zero]
      have hmon : (bF.roots.map (fun β => Polynomial.X - Polynomial.C (aF.eval β / bF.derivative.eval β))).prod.Monic :=
        Polynomial.monic_multiset_prod_of_monic bF.roots _ fun β _ => Polynomial.monic_X_sub_C _
      rw [hRT_F, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one] at hmap0
      exact hcF_ne hmap0
    have hlc_eq : ι ((rothsteinTrager a b).map φ).leadingCoeff =
        (-1 : F) ^ bF.natDegree * bF.resultant bF.derivative bF.natDegree (bF.natDegree - 1) := by
      have hmon : (bF.roots.map (fun β => Polynomial.X - Polynomial.C (aF.eval β / bF.derivative.eval β))).prod.Monic :=
        Polynomial.monic_multiset_prod_of_monic bF.roots _ fun β _ => Polynomial.monic_X_sub_C _
      rw [← Polynomial.leadingCoeff_map_of_injective ι.injective, hRT_F, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hmon.leadingCoeff, mul_one]
    have hmap_eq : ((rothsteinTrager a b).map φ).map ι =
        (Polynomial.C ((rothsteinTrager a b).map φ).leadingCoeff *
          (t.map (fun c : ZMod p => Polynomial.X - Polynomial.C c)).prod).map ι := by
      rw [hRT_F, Polynomial.map_mul, Polynomial.map_C, hlc_eq, Polynomial.map_multiset_prod,
        Multiset.map_map]
      congr 1
      have hR_eq : Multiset.map (Polynomial.map ι ∘ fun c : ZMod p => Polynomial.X - Polynomial.C c) t =
          (t.map ι).map (fun x : F => Polynomial.X - Polynomial.C x) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun c _ => by simp
      rw [hR_eq, ht, Multiset.map_map]
      rfl
    have hRTp_eq := Polynomial.map_injective ι ι.injective hmap_eq
    rw [hRTp_eq]
    refine Polynomial.Splits.mul (Polynomial.Splits.C _) (splits_multiset_prod fun f hf => ?_)
    rcases Multiset.mem_map.mp hf with ⟨c, _, rfl⟩
    exact Polynomial.Splits.X_sub_C c
  · intro hsplit_p β hβ_fin
    have hβ : β ∈ bF.roots := Multiset.mem_toFinset.mp hβ_fin
    apply (hfermat _).mpr
    have hev0 : (((rothsteinTrager a b).map φ).map ι).eval (aF.eval β / bF.derivative.eval β) = 0 := by
      rw [hRT_F, eval_mul, eval_C, Polynomial.eval_multiset_prod]
      have h0 : (Multiset.map (Polynomial.eval (aF.eval β / bF.derivative.eval β))
          (bF.roots.map (fun γ => Polynomial.X - Polynomial.C (aF.eval γ / bF.derivative.eval γ)))).prod = 0 := by
        refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨β, hβ, rfl⟩, by simp⟩)
      rw [h0, mul_zero]
    rw [hsplit_p.eq_prod_roots, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      eval_mul, eval_C, Polynomial.eval_multiset_prod] at hev0
    have hlc_ne_p : ι ((rothsteinTrager a b).map φ).leadingCoeff ≠ 0 := by
      have hmon : (bF.roots.map (fun γ => Polynomial.X - Polynomial.C (aF.eval γ / bF.derivative.eval γ))).prod.Monic :=
        Polynomial.monic_multiset_prod_of_monic bF.roots _ fun γ _ => Polynomial.monic_X_sub_C _
      rw [← Polynomial.leadingCoeff_map_of_injective ι.injective, hRT_F, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hmon.leadingCoeff, mul_one]
      exact hcF_ne
    have hprod0 := (mul_eq_zero.mp hev0).resolve_left hlc_ne_p
    rw [Multiset.prod_eq_zero_iff] at hprod0
    rcases Multiset.mem_map.mp hprod0 with ⟨q, hq, hq0⟩
    rcases Multiset.mem_map.mp hq with ⟨f, hf, rfl⟩
    rcases Multiset.mem_map.mp hf with ⟨c, _, rfl⟩
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
      sub_eq_zero] at hq0
    exact ⟨c, hq0.symm⟩

/-! ### Part 5: `prop:TFAE0` & Main Theorem 2 (`arXiv:2510.00892v4`) -/

lemma ratDeriv_div_self_mul {K : Type*} [Field K] {u v : RatFunc K} (hu : u ≠ 0) (hv : v ≠ 0) :
    ratDeriv K (u * v) / (u * v) = ratDeriv K u / u + ratDeriv K v / v := by
  rw [ratDeriv_mul]; field_simp [hu, hv]

lemma ratDeriv_div_self_inv {K : Type*} [Field K] {u : RatFunc K} (hu : u ≠ 0) :
    ratDeriv K u⁻¹ / u⁻¹ = -(ratDeriv K u / u) := by
  have h := ratDeriv_div_self_mul hu (inv_ne_zero hu)
  rw [mul_inv_cancel₀ hu, ratDeriv_one, zero_div] at h
  linear_combination -h

lemma ratDeriv_div_self_zpow {K : Type*} [Field K] {u : RatFunc K} (hu : u ≠ 0) (e : ℤ) :
    ratDeriv K (u ^ e) / (u ^ e) = (e : RatFunc K) * (ratDeriv K u / u) := by
  induction e using Int.induction_on with
  | zero => simp [ratDeriv_one]
  | succ n ih =>
    have hpow : u ^ ((n : ℤ) + 1) = u ^ (n : ℤ) * u := zpow_add_one₀ hu (n : ℤ)
    rw [hpow, ratDeriv_div_self_mul (zpow_ne_zero _ hu) hu, ih]
    push_cast; ring
  | pred n ih =>
    have hpow : u ^ (-(n : ℤ) - 1) = u ^ (-(n : ℤ)) * u⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hu, zpow_neg_one]
    rw [hpow, ratDeriv_div_self_mul (zpow_ne_zero _ hu) (inv_ne_zero hu), ih, ratDeriv_div_self_inv hu]
    push_cast; ring

lemma ratDeriv_div_self_prod {ι K : Type*} [Field K] (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    ratDeriv K (∏ i ∈ s, f i) / (∏ i ∈ s, f i) = ∑ i ∈ s, ratDeriv K (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratDeriv_one]
  | @insert a s' ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s')
    have hfs' : ∏ i ∈ s', f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ratDeriv_div_self_mul hfa hfs',
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma ratDeriv_div_self_X_sub_C {K : Type*} [Field K] (β : K) :
    ratDeriv K (RatFunc.X - RatFunc.C β) / (RatFunc.X - RatFunc.C β) =
      1 / (RatFunc.X - RatFunc.C β) := by
  have h1 : RatFunc.X - RatFunc.C β = algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C β) := by
    rw [map_sub]; rfl
  rw [h1, ratDeriv_algebraMap, derivative_sub, derivative_X, derivative_C, sub_zero, map_one]

/-- **`prop:TFAE0` (`arXiv:2510.00892v4`)**: for coprime `a, b ∈ ℤ[X]` with `b ≠ 0`, the ODE
`y' = (a/b) y` over `ℂ(x)` has a nonzero algebraic solution iff `a = 0 ∨ deg a < deg b`,
`b` is squarefree (`polyDiscRes b ≠ 0`), and `rothsteinTrager a b` splits over `ℚ`. -/
theorem hasAlgebraicSolution_iff_rothsteinTrager_splits
    (a b : ℤ[X]) (hb : b ≠ 0)
    (hcop : IsCoprime (a.map (Int.castRingHom ℚ)) (b.map (Int.castRingHom ℚ))) :
    let uC : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) (a.map (Int.castRingHom ℂ)) /
      algebraMap ℂ[X] (RatFunc ℂ) (b.map (Int.castRingHom ℂ))
    HasAlgebraicSolution uC ↔
      (a = 0 ∨ a.natDegree < b.natDegree) ∧ polyDiscRes b ≠ 0 ∧
        (b.natDegree = 0 ∨ ((rothsteinTrager a b).map (Int.castRingHom ℚ)).Splits) := by
  classical
  intro uC
  set aC : ℂ[X] := a.map (Int.castRingHom ℂ)
  set bC : ℂ[X] := b.map (Int.castRingHom ℂ)
  have hbC_ne : bC ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hb
  have hbC_deg : bC.natDegree = b.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) b
  have hcopC : IsCoprime aC bC := by
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext; simp
    have h1 := hcop.map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    simpa only [Polynomial.coe_mapRingHom, Polynomial.map_map, hcomp] using h1
  constructor
  · intro hsol
    obtain ⟨d, c₀, hd, hc₀_ne, hlog⟩ := exists_logDeriv_eq_mul_of_hasAlgebraicSolution hsol
    -- Expand c₀' / c₀ = ∑ (e_β) / (X - β) over the roots of c₀.num and c₀.denom in ℂ!
    set f₁ : ℂ[X] := c₀.num
    set f₂ : ℂ[X] := c₀.denom
    have hf₁_ne : f₁ ≠ 0 := by
      intro h0
      have := RatFunc.num_div_denom c₀
      rw [show c₀.num = 0 from h0, map_zero, zero_div] at this
      exact hc₀_ne this.symm
    have hf₂_ne : f₂ ≠ 0 := RatFunc.denom_ne_zero c₀
    have hf₁_sp : f₁.Splits := IsAlgClosed.splits f₁
    have hf₂_sp : f₂.Splits := IsAlgClosed.splits f₂
    set S₀ : Finset ℂ := f₁.roots.toFinset ∪ f₂.roots.toFinset
    let mult : ℂ → ℤ := fun β => (f₁.roots.count β : ℤ) - (f₂.roots.count β : ℤ)
    set S : Finset ℂ := S₀.filter (fun β => mult β ≠ 0)
    -- Compute ratDeriv ℂ c₀ / c₀ = ∑ β ∈ S, RatFunc.C (mult β : ℂ) / (RatFunc.X - RatFunc.C β)
    have hpoly_logderiv : ∀ f : ℂ[X], f ≠ 0 →
        ratDeriv ℂ (algebraMap ℂ[X] (RatFunc ℂ) f) / algebraMap ℂ[X] (RatFunc ℂ) f =
          ∑ β ∈ f.roots.toFinset,
            RatFunc.C ((f.roots.count β : ℕ) : ℂ) / (RatFunc.X - RatFunc.C β) := by
      intro f hf
      have hfac := (IsAlgClosed.splits f).eq_prod_roots
      have hlc_rf : RatFunc.C f.leadingCoeff ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr
          (Polynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf))
      have hprod_eq : (f.roots.map (fun β => Polynomial.X - Polynomial.C β)).prod =
          ∏ β ∈ f.roots.toFinset, (Polynomial.X - Polynomial.C β) ^ (f.roots.count β) := by
        have haux : ∀ s : Multiset ℂ,
            (s.map (fun β => Polynomial.X - Polynomial.C β)).prod =
              ∏ β ∈ s.toFinset, (Polynomial.X - Polynomial.C β) ^ (s.count β) := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | @cons a t ih =>
            rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]
            by_cases ha : a ∈ t
            · have hmem : a ∈ t.toFinset := Multiset.mem_toFinset.mpr ha
              rw [Finset.insert_eq_of_mem hmem]
              conv_lhs => rw [← Finset.mul_prod_erase t.toFinset (fun β => (Polynomial.X - Polynomial.C β : ℂ[X]) ^ t.count β) hmem]
              conv_rhs => rw [← Finset.mul_prod_erase t.toFinset (fun β => (Polynomial.X - Polynomial.C β : ℂ[X]) ^ (a ::ₘ t).count β) hmem]
              rw [Multiset.count_cons_self, pow_succ', mul_assoc]
              congr 1
              congr 1
              refine Finset.prod_congr rfl fun x hx => ?_
              rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
            · have hnot : a ∉ t.toFinset := by simpa using ha
              rw [Finset.prod_insert hnot, Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha,
                zero_add, pow_one]
              congr 1
              refine Finset.prod_congr rfl fun x hx => ?_
              have hxa : x ≠ a := fun h => hnot (h ▸ hx)
              rw [Multiset.count_cons_of_ne hxa]
        exact haux f.roots
      have hmap_f : algebraMap ℂ[X] (RatFunc ℂ) f =
          RatFunc.C f.leadingCoeff *
            ∏ β ∈ f.roots.toFinset, (RatFunc.X - RatFunc.C β) ^ (f.roots.count β) := by
        conv_lhs => rw [hfac, hprod_eq]
        simp only [map_mul, map_prod, map_pow, map_sub]; rfl
      have hXne : ∀ β : ℂ, RatFunc.X - RatFunc.C β ≠ 0 := fun β h0 =>
        Polynomial.X_sub_C_ne_zero β
          ((map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mp (by simpa [map_sub] using h0))
      have hprod_ne : ∏ β ∈ f.roots.toFinset, (RatFunc.X - RatFunc.C β) ^ (f.roots.count β) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun β _ => pow_ne_zero _ (hXne β)
      rw [hmap_f, ratDeriv_div_self_mul hlc_rf hprod_ne, ratDeriv_C, zero_div, zero_add,
        ratDeriv_div_self_prod _ _ (fun β _ => pow_ne_zero _ (hXne β))]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hz := ratDeriv_div_self_zpow (hXne β) (f.roots.count β : ℤ)
      rw [zpow_natCast] at hz
      rw [hz, ratDeriv_div_self_X_sub_C β]
      have hC : ((f.roots.count β : ℤ) : RatFunc ℂ) = RatFunc.C ((f.roots.count β : ℕ) : ℂ) := by
        simp [map_natCast]
      rw [hC, mul_one_div]
    have hc0_log : ratDeriv ℂ c₀ / c₀ =
        ∑ β ∈ S, RatFunc.C (mult β : ℂ) / (RatFunc.X - RatFunc.C β) := by
      have hf₁_rf : algebraMap ℂ[X] (RatFunc ℂ) f₁ ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hf₁_ne
      have hf₂_rf : algebraMap ℂ[X] (RatFunc ℂ) f₂ ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hf₂_ne
      have hc0_eq : c₀ = algebraMap ℂ[X] (RatFunc ℂ) f₁ * (algebraMap ℂ[X] (RatFunc ℂ) f₂)⁻¹ := by
        rw [← div_eq_mul_inv]; exact (RatFunc.num_div_denom c₀).symm
      rw [hc0_eq, ratDeriv_div_self_mul hf₁_rf (inv_ne_zero hf₂_rf), ratDeriv_div_self_inv hf₂_rf,
        hpoly_logderiv f₁ hf₁_ne, hpoly_logderiv f₂ hf₂_ne]
      have hs1 : ∑ β ∈ f₁.roots.toFinset, RatFunc.C ((f₁.roots.count β : ℕ) : ℂ) / (RatFunc.X - RatFunc.C β) =
          ∑ β ∈ S₀, RatFunc.C ((f₁.roots.count β : ℕ) : ℂ) / (RatFunc.X - RatFunc.C β) := by
        refine Finset.sum_subset Finset.subset_union_left fun β _ hβ => ?_
        have h0 : f₁.roots.count β = 0 := Multiset.count_eq_zero.mpr (by simpa using hβ)
        simp [h0]
      have hs2 : ∑ β ∈ f₂.roots.toFinset, RatFunc.C ((f₂.roots.count β : ℕ) : ℂ) / (RatFunc.X - RatFunc.C β) =
          ∑ β ∈ S₀, RatFunc.C ((f₂.roots.count β : ℕ) : ℂ) / (RatFunc.X - RatFunc.C β) := by
        refine Finset.sum_subset Finset.subset_union_right fun β _ hβ => ?_
        have h0 : f₂.roots.count β = 0 := Multiset.count_eq_zero.mpr (by simpa using hβ)
        simp [h0]
      rw [hs1, hs2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      have hfilt : ∑ β ∈ S, RatFunc.C (mult β : ℂ) / (RatFunc.X - RatFunc.C β) =
          ∑ β ∈ S₀, RatFunc.C (mult β : ℂ) / (RatFunc.X - RatFunc.C β) := by
        refine Finset.sum_subset (Finset.filter_subset _ S₀) fun β hβ hnot => ?_
        have hm0 : mult β = 0 := by simpa [S, hβ] using hnot
        simp [hm0]
      rw [hfilt]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [mult, Int.cast_sub, Int.cast_natCast, map_sub, sub_div]
    -- Hence uC = ∑ β ∈ S, (mult β / d) / (X - β) = P / Q where P, Q are coprime and Q = ∏_{β ∈ S} (X - β)!
    have huC_eq : uC = ∑ β ∈ S, RatFunc.C ((mult β : ℂ) / (d : ℂ)) / (RatFunc.X - RatFunc.C β) := by
      have hd_ne : (d : RatFunc ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (d : RatFunc ℂ) * uC = ratDeriv ℂ c₀ / c₀ := by
        rw [hlog, mul_div_cancel_right₀ _ hc₀_ne]
      have h2 : uC = (d : RatFunc ℂ)⁻¹ * (ratDeriv ℂ c₀ / c₀) := by
        rw [← h1, inv_mul_cancel_left₀ hd_ne]
      rw [h2, hc0_log, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hdC : (d : RatFunc ℂ) = RatFunc.C (d : ℂ) := by simp [map_natCast]
      rw [hdC, map_div₀]; ring
    set Q : ℂ[X] := ∏ β ∈ S, (Polynomial.X - Polynomial.C β)
    set P : ℂ[X] := ∑ β ∈ S, Polynomial.C ((mult β : ℂ) / (d : ℂ)) *
      ∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ)
    have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun β _ => Polynomial.monic_X_sub_C β
    have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
    have hQ_deg : Q.natDegree = S.card := by
      rw [Polynomial.natDegree_prod S _ (fun β _ => Polynomial.X_sub_C_ne_zero β)]
      simp_rw [Polynomial.natDegree_X_sub_C]; simp
    have hPQ_eq : uC = algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q := by
      have hQ_rf : algebraMap ℂ[X] (RatFunc ℂ) Q ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hQ_ne
      rw [eq_div_iff hQ_rf, huC_eq, Finset.sum_mul]
      simp only [P, map_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hQ_β : Q = (Polynomial.X - Polynomial.C β) * ∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ) :=
        (Finset.mul_prod_erase S (fun γ => Polynomial.X - Polynomial.C γ) hβ).symm
      have hXne : RatFunc.X - RatFunc.C β ≠ 0 := fun h0 =>
        Polynomial.X_sub_C_ne_zero β
          ((map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mp (by simpa [map_sub] using h0))
      conv_lhs => rw [hQ_β]
      simp only [map_mul, map_sub]
      change RatFunc.C ((mult β : ℂ) / (d : ℂ)) / (RatFunc.X - RatFunc.C β) *
          ((RatFunc.X - RatFunc.C β) * algebraMap ℂ[X] (RatFunc ℂ) (∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ))) =
        RatFunc.C ((mult β : ℂ) / (d : ℂ)) * algebraMap ℂ[X] (RatFunc ℂ) (∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ))
      field_simp [hXne]
    -- Show IsCoprime P Q (since at every root β ∈ S of Q, P.eval β ≠ 0!)
    have hcopPQ : IsCoprime P Q := by
      dsimp only [Q]
      refine IsCoprime.prod_right fun β hβ => ?_
      have hPev : P.eval β ≠ 0 := by
        simp only [P, Polynomial.eval_finsetSum]
        rw [Finset.sum_eq_single β]
        · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
          have hm_ne : mult β ≠ 0 := (Finset.mem_filter.mp hβ).2
          have hcoef_ne : (mult β : ℂ) / (d : ℂ) ≠ 0 :=
            div_ne_zero (Int.cast_ne_zero.mpr hm_ne) (Nat.cast_ne_zero.mpr (by omega))
          have hpr_ne : ∏ γ ∈ S.erase β, (β - γ) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun γ hγ => sub_ne_zero.mpr (Finset.mem_erase.mp hγ).1.symm
          exact mul_ne_zero hcoef_ne hpr_ne
        · intro γ hγ hγβ
          simp only [eval_mul, eval_C, eval_prod]
          have h0 : ∏ x ∈ S.erase γ, (Polynomial.X - Polynomial.C x).eval β = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hγβ.symm, hβ⟩) (by simp)
          rw [h0, mul_zero]
        · intro hn; exact absurd hβ hn
      exact (Polynomial.irreducible_X_sub_C β).coprime_iff_not_dvd.mpr
        (fun hdvd => hPev (Polynomial.dvd_iff_isRoot.mp hdvd)) |>.symm
    -- From aC / bC = P / Q with both coprime, bC = C c * Q and aC = C c * P for c ≠ 0!
    have hcross : aC * Q = P * bC := by
      have hbC_rf : algebraMap ℂ[X] (RatFunc ℂ) bC ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hbC_ne
      have hQ_rf : algebraMap ℂ[X] (RatFunc ℂ) Q ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hQ_ne
      have h := (div_eq_div_iff hbC_rf hQ_rf).mp hPQ_eq
      rw [← map_mul, ← map_mul] at h
      exact RatFunc.algebraMap_injective ℂ h
    have hbC_dvd_Q : bC ∣ Q := hcopC.symm.dvd_of_dvd_mul_left ⟨P, by rw [hcross, mul_comm]⟩
    have hQ_dvd_bC : Q ∣ bC := hcopPQ.symm.dvd_of_dvd_mul_left ⟨aC, by rw [← hcross, mul_comm]⟩
    rcases hQ_dvd_bC with ⟨c1, hc1⟩
    rcases hbC_dvd_Q with ⟨c2, hc2⟩
    have hc1_unit : IsUnit c1 := isUnit_iff_exists_inv.mpr ⟨c2, mul_left_cancel₀ hQ_ne (by
      calc Q * (c1 * c2) = (Q * c1) * c2 := (mul_assoc _ _ _).symm
        _ = bC * c2 := by rw [← hc1]
        _ = Q := hc2.symm
        _ = Q * 1 := (mul_one Q).symm)⟩
    obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hc1_unit
    have hc_ne : c ≠ 0 := hc_unit.ne_zero
    have hbC_eq : bC = Polynomial.C c * Q := by rw [hc1, ← hc_eq, mul_comm]
    have haC_eq : aC = Polynomial.C c * P := by
      apply mul_right_cancel₀ hQ_ne
      rw [hcross, hbC_eq]; ring
    -- Read off all 3 properties from bC = C c * Q and aC = C c * P!
    have hdeg_lt : a = 0 ∨ a.natDegree < b.natDegree := by
      by_cases ha0 : a = 0
      · exact Or.inl ha0
      · right
        have haC_ne : aC ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr ha0
        have hP_ne : P ≠ 0 := fun h0 => haC_ne (by rw [haC_eq, h0, mul_zero])
        have hS_pos : 0 < S.card := by
          by_contra h0; push Not at h0
          have hS_emp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
          exact hP_ne (by simp [P, hS_emp])
        have hP_deg : P.natDegree < S.card := by
          have hsum_lt : ∀ t : Finset ℂ,
              (∀ β ∈ t, (Polynomial.C ((mult β : ℂ) / (d : ℂ)) *
                ∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ)).natDegree < S.card) →
              (∑ β ∈ t, Polynomial.C ((mult β : ℂ) / (d : ℂ)) *
                ∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ)).natDegree < S.card := by
            intro t
            induction t using Finset.induction_on with
            | empty => intro _; simpa using hS_pos
            | @insert x u hx ih =>
              intro hlt
              rw [Finset.sum_insert hx]
              exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
                (max_lt (hlt x (Finset.mem_insert_self x u))
                  (ih fun β hβ => hlt β (Finset.mem_insert_of_mem hβ)))
          refine hsum_lt S fun β hβ => ?_
          refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, zero_add]
          refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
          simp_rw [Polynomial.natDegree_X_sub_C]
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hβ]
          exact Nat.sub_lt hS_pos one_pos
        rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) (Int.cast_injective (α := ℂ)) a,
          ← hbC_deg]
        change aC.natDegree < bC.natDegree
        rw [haC_eq, hbC_eq, Polynomial.natDegree_C_mul hc_ne,
          Polynomial.natDegree_C_mul hc_ne, hQ_deg]
        exact hP_deg
    have hQ_deriv_ne : ∀ β ∈ S, Q.derivative.eval β ≠ 0 := by
      intro β hβ
      have hQ_β : Q = (Polynomial.X - Polynomial.C β) * ∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ) :=
        (Finset.mul_prod_erase S (fun γ => Polynomial.X - Polynomial.C γ) hβ).symm
      have hder := congrArg Polynomial.derivative hQ_β
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hder
      have hev := congrArg (Polynomial.eval β) hder
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod] at hev
      rw [hev]
      exact Finset.prod_ne_zero_iff.mpr fun γ hγ => sub_ne_zero.mpr (Finset.mem_erase.mp hγ).1.symm
    have hQ_roots : Q.roots = S.val := by
      have h1 : Q = (S.val.map (fun β => Polynomial.X - Polynomial.C β)).prod := rfl
      rw [h1, Polynomial.roots_multiset_prod_X_sub_C]
    have hbC_roots : bC.roots = S.val := by
      rw [hbC_eq, Polynomial.roots_C_mul _ hc_ne, hQ_roots]
    have hbC_deriv_ne : ∀ β ∈ bC.roots, bC.derivative.eval β ≠ 0 := by
      intro β hβ
      rw [hbC_roots] at hβ
      rw [hbC_eq, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
      exact mul_ne_zero hc_ne (hQ_deriv_ne β hβ)
    have hΔ_ne : polyDiscRes b ≠ 0 := by
      by_cases hb0 : b.natDegree = 0
      · have hbC0 : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb0
        have hc0_ne : b.coeff 0 ≠ 0 := fun h0 => hb (by rw [hbC0, h0, map_zero])
        unfold polyDiscRes
        rw [hbC0, derivative_C, Polynomial.natDegree_C, Polynomial.natDegree_zero,
          Polynomial.resultant_zero_right]
        simp
      · have hb1 : 1 ≤ b.natDegree := Nat.pos_of_ne_zero hb0
        have hderiv_deg : b.derivative.natDegree = b.natDegree - 1 := natDegree_derivative_int hb1
        intro hΔ0
        have hres0 : b.resultant b.derivative = 0 := Int.natAbs_eq_zero.mp hΔ0
        have hresC0 : bC.resultant bC.derivative bC.natDegree (bC.natDegree - 1) = 0 := by
          rw [hbC_deg, show bC.derivative = b.derivative.map (Int.castRingHom ℂ) from Polynomial.derivative_map b _,
            ← hderiv_deg, Polynomial.resultant_map_map, hres0, map_zero]
        rw [resultant_eq_leadingCoeff_pow_mul_prod_eval hbC_ne (IsAlgClosed.splits bC)
          (Polynomial.natDegree_derivative_le bC)] at hresC0
        rcases mul_eq_zero.mp hresC0 with hlc0 | hprod0
        · exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hbC_ne) hlc0
        · rw [Multiset.prod_eq_zero_iff] at hprod0
          rcases Multiset.mem_map.mp hprod0 with ⟨β, hβ, h0⟩
          exact hbC_deriv_ne β hβ h0
    refine ⟨hdeg_lt, hΔ_ne, ?_⟩
    by_cases hb0 : b.natDegree = 0
    · exact Or.inl hb0
    · right
      have hb1 : 1 ≤ b.natDegree := Nat.pos_of_ne_zero hb0
      have hdeg_ltC : aC = 0 ∨ aC.natDegree < bC.natDegree := by
        rcases hdeg_lt with rfl | hlt
        · exact Or.inl (by simp [aC])
        · right; rw [hbC_deg, Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ))]; exact hlt
      have hRT_C := rothsteinTragerOver_eq_prod_residues aC bC hbC_ne (by omega)
        (IsAlgClosed.splits bC) hbC_deriv_ne hdeg_ltC
      have hmap_RT : (rothsteinTrager a b).map (Int.castRingHom ℂ) = rothsteinTragerOver aC bC :=
        rothsteinTragerOver_map (Int.castRingHom ℂ) a b hbC_deg
      -- Every residue aC(β) / bC'(β) = mult β / d ∈ ℚ!
      have hres_rat : ∀ β ∈ bC.roots, aC.eval β / bC.derivative.eval β = (((mult β : ℚ) / (d : ℚ) : ℚ) : ℂ) := by
        intro β hβ
        have hβS : β ∈ S := by rwa [hbC_roots] at hβ
        have hPev : P.eval β = ((mult β : ℂ) / (d : ℂ)) * Q.derivative.eval β := by
          have hQ_β : Q = (Polynomial.X - Polynomial.C β) * ∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ) :=
            (Finset.mul_prod_erase S (fun γ => Polynomial.X - Polynomial.C γ) hβS).symm
          have hder := congrArg Polynomial.derivative hQ_β
          rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hder
          have hQev := congrArg (Polynomial.eval β) hder
          simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod] at hQev
          simp only [P, Polynomial.eval_finsetSum]
          rw [Finset.sum_eq_single β]
          · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, hQev]
          · intro γ hγ hγβ
            simp only [eval_mul, eval_C, eval_prod]
            have h0 : ∏ x ∈ S.erase γ, (Polynomial.X - Polynomial.C x).eval β = 0 :=
              Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hγβ.symm, hβS⟩) (by simp)
            rw [h0, mul_zero]
          · intro hn; exact absurd hβS hn
        rw [haC_eq, hbC_eq, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_mul,
          eval_C, hPev, mul_div_mul_left _ _ hc_ne, mul_div_cancel_right₀ _ (hQ_deriv_ne β hβS)]
        push_cast; rfl
      -- Therefore ((rothsteinTrager a b).map ℚ) splits over ℚ!
      have hRT_rat_eq : ((rothsteinTrager a b).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
          (Polynomial.C ((rothsteinTrager a b).leadingCoeff : ℚ) *
            (bC.roots.map (fun β => Polynomial.X - Polynomial.C ((mult β : ℚ) / (d : ℚ)))).prod).map (algebraMap ℚ ℂ) := by
        have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext; simp
        rw [Polynomial.map_map, hcomp, hmap_RT, hRT_C, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_multiset_prod, Multiset.map_map]
        have hlc := (rothsteinTrager_leadingCoeff a b hb1 hΔ_ne hdeg_lt).1
        have hlc_C : (algebraMap ℚ ℂ) ((rothsteinTrager a b).leadingCoeff : ℚ) =
            (-1 : ℂ) ^ bC.natDegree * bC.resultant bC.derivative bC.natDegree (bC.natDegree - 1) := by
          have hderiv_deg : b.derivative.natDegree = b.natDegree - 1 := natDegree_derivative_int hb1
          rw [hlc, hbC_deg,
            show bC.derivative = b.derivative.map (Int.castRingHom ℂ) from Polynomial.derivative_map b _,
            ← hderiv_deg, Polynomial.resultant_map_map]
          push_cast; rfl
        rw [hlc_C]
        congr 2
        refine Multiset.map_congr rfl fun β hβ => ?_
        simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hres_rat β hβ]
        rfl
      have hRT_Q := Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective hRT_rat_eq
      rw [hRT_Q]
      refine Polynomial.Splits.mul (Polynomial.Splits.C _) (splits_multiset_prod fun f hf => ?_)
      rcases Multiset.mem_map.mp hf with ⟨β, _, rfl⟩
      exact Polynomial.Splits.X_sub_C _
  · rintro ⟨hdeg_lt, hΔ_ne, hb0_or_split⟩
    by_cases hb0 : b.natDegree = 0
    · have ha0 : a = 0 := by
        rcases hdeg_lt with rfl | hlt
        · rfl
        · omega
      have hu0 : uC = 0 := by simp [uC, ha0]
      rw [hu0]
      exact hasAlgebraicSolution_of_exists_logDeriv (d := 1) (c₀ := 1) le_rfl one_ne_zero
        (by simp [ratDeriv_one])
    · have hb1 : 1 ≤ b.natDegree := Nat.pos_of_ne_zero hb0
      have hRT_split : ((rothsteinTrager a b).map (Int.castRingHom ℚ)).Splits :=
        hb0_or_split.resolve_left hb0
      have hderiv_deg : b.derivative.natDegree = b.natDegree - 1 := natDegree_derivative_int hb1
      have hresC_ne : bC.resultant bC.derivative bC.natDegree (bC.natDegree - 1) ≠ 0 := by
        rw [hbC_deg, show bC.derivative = b.derivative.map (Int.castRingHom ℂ) from Polynomial.derivative_map b _,
          ← hderiv_deg, Polynomial.resultant_map_map]
        exact Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hΔ_ne)
      have hsimpleC : ∀ β ∈ bC.roots, bC.derivative.eval β ≠ 0 := by
        rw [resultant_eq_leadingCoeff_pow_mul_prod_eval hbC_ne (IsAlgClosed.splits bC)
          (Polynomial.natDegree_derivative_le bC)] at hresC_ne
        intro β hβ h0
        exact (mul_ne_zero_iff.mp hresC_ne).2 (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨β, hβ, h0⟩))
      have hnodupC : bC.roots.Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro β
        by_contra hgt; push Not at hgt
        have hrep : Multiset.replicate 2 β ≤ bC.roots := Multiset.le_count_iff_replicate_le.mp hgt
        obtain ⟨s, hs⟩ := Multiset.le_iff_exists_add.mp hrep
        have hdvd2 : (Polynomial.X - Polynomial.C β) ^ 2 ∣ bC := by
          rw [(IsAlgClosed.splits bC).eq_prod_roots, hs, Multiset.map_add, Multiset.prod_add,
            Multiset.map_replicate, Multiset.prod_replicate]
          exact ⟨Polynomial.C bC.leadingCoeff * (s.map (fun a => Polynomial.X - Polynomial.C a)).prod, by ring⟩
        rcases hdvd2 with ⟨Q, hQ⟩
        have hder := congrArg Polynomial.derivative hQ
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one] at hder
        have hev := congrArg (Polynomial.eval β) hder
        simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
          zero_pow (by norm_num : 2 ≠ 0), Nat.reduceSub, pow_one, mul_zero, zero_mul, add_zero] at hev
        exact hsimpleC β (Multiset.count_pos.mp (by omega)) hev
      have hdeg_ltC : aC = 0 ∨ aC.natDegree < bC.natDegree := by
        rcases hdeg_lt with rfl | hlt
        · exact Or.inl (by simp [aC])
        · right; rw [hbC_deg, Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ))]; exact hlt
      -- Every residue aC(β) / bC'(β) is a root of (rothsteinTrager a b), hence rational!
      have hRT_C := rothsteinTragerOver_eq_prod_residues aC bC hbC_ne (by omega)
        (IsAlgClosed.splits bC) hsimpleC hdeg_ltC
      have hmap_RT : (rothsteinTrager a b).map (Int.castRingHom ℂ) = rothsteinTragerOver aC bC :=
        rothsteinTragerOver_map (Int.castRingHom ℂ) a b hbC_deg
      have hrat_res : ∀ β ∈ bC.roots.toFinset, ∃ q : ℚ, (q : ℂ) = aC.eval β / bC.derivative.eval β := by
        intro β hβ_fin
        have hβ : β ∈ bC.roots := Multiset.mem_toFinset.mp hβ_fin
        have hev0 : (((rothsteinTrager a b).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).eval
            (aC.eval β / bC.derivative.eval β) = 0 := by
          have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext; simp
          rw [Polynomial.map_map, hcomp, hmap_RT, hRT_C, eval_mul, eval_C, Polynomial.eval_multiset_prod]
          have h0 : (Multiset.map (Polynomial.eval (aC.eval β / bC.derivative.eval β))
              (bC.roots.map (fun γ => Polynomial.X - Polynomial.C (aC.eval γ / bC.derivative.eval γ)))).prod = 0 :=
            Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨β, hβ, rfl⟩, by simp⟩)
          rw [h0, mul_zero]
        rw [hRT_split.eq_prod_roots, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
          eval_mul, eval_C, Polynomial.eval_multiset_prod] at hev0
        have hlc_ne : (algebraMap ℚ ℂ) ((rothsteinTrager a b).map (Int.castRingHom ℚ)).leadingCoeff ≠ 0 := by
          have hlc := (rothsteinTrager_leadingCoeff a b hb1 hΔ_ne hdeg_lt).1
          rw [Polynomial.leadingCoeff_map_of_injective (Int.cast_injective (α := ℚ))]
          have hne_Z : (rothsteinTrager a b).leadingCoeff ≠ 0 := by
            rw [hlc]
            exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Int.natAbs_ne_zero.mp hΔ_ne)
          exact (map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr (Int.cast_ne_zero.mpr hne_Z)
        have hprod0 := (mul_eq_zero.mp hev0).resolve_left hlc_ne
        rw [Multiset.prod_eq_zero_iff] at hprod0
        rcases Multiset.mem_map.mp hprod0 with ⟨p, hp, hp0⟩
        rcases Multiset.mem_map.mp hp with ⟨f, hf, rfl⟩
        rcases Multiset.mem_map.mp hf with ⟨q, _, rfl⟩
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
          sub_eq_zero] at hp0
        exact ⟨q, hp0.symm⟩
      -- Construct c₀ = ∏ (X - β)^(e_β) with c₀' / c₀ = d * uC and apply hasAlgebraicSolution_of_exists_logDeriv!
      let s : Finset ℂ := bC.roots.toFinset
      have hrat_s : ∀ β ∈ s, ∃ q : ℚ, (q : ℂ) = aC.eval β / bC.derivative.eval β := hrat_res
      choose qf hqf using hrat_s
      set d : ℕ := ∏ β ∈ s, (if h : β ∈ s then (qf β h).den else 1)
      have hd_pos : 1 ≤ d := by
        have : 0 < d := Finset.prod_pos fun β hβ => by simp only [hβ, ↓reduceDIte]; exact (qf β hβ).pos
        omega
      let expZ : ℂ → ℤ := fun β =>
        if h : β ∈ s then (qf β h).num * ((d / (qf β h).den : ℕ) : ℤ) else 0
      set c₀ : RatFunc ℂ := ∏ β ∈ s, (RatFunc.X - RatFunc.C β) ^ (expZ β)
      have hXne : ∀ β : ℂ, RatFunc.X - RatFunc.C β ≠ 0 := fun β h0 =>
        Polynomial.X_sub_C_ne_zero β
          ((map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mp (by simpa [map_sub] using h0))
      have hc₀_ne : c₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun β _ => zpow_ne_zero _ (hXne β)
      have hlog : ratDeriv ℂ c₀ = (d : RatFunc ℂ) * uC * c₀ := by
        rw [← div_eq_iff hc₀_ne, ratDeriv_div_self_prod s _ (fun β _ => zpow_ne_zero _ (hXne β))]
        change _ = (d : RatFunc ℂ) * (algebraMap ℂ[X] (RatFunc ℂ) aC / algebraMap ℂ[X] (RatFunc ℂ) bC)
        rw [partial_fraction_simple_poles aC bC hbC_ne (IsAlgClosed.splits bC) hnodupC hdeg_ltC,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun β hβ => ?_
        have hβs : β ∈ s := hβ
        rw [ratDeriv_div_self_zpow (hXne β) (expZ β), ratDeriv_div_self_X_sub_C β]
        have hden_dvd : (qf β hβs).den ∣ d := by
          have hmem : (if h : β ∈ s then (qf β h).den else 1) ∣ d := Finset.dvd_prod_of_mem _ hβs
          simpa only [hβs, ↓reduceDIte] using hmem
        have hexp_eq : (expZ β : ℂ) = (d : ℂ) * ((qf β hβs : ℚ) : ℂ) := by
          have hexp_val : expZ β = (qf β hβs).num * ((d / (qf β hβs).den : ℕ) : ℤ) := by
            simp only [expZ, hβs, ↓reduceDIte]
          rw [hexp_val, Int.cast_mul, Int.cast_natCast]
          have hqmul : ((qf β hβs).den : ℂ) * ((qf β hβs : ℚ) : ℂ) = ((qf β hβs).num : ℂ) := by
            exact_mod_cast Rat.den_mul_eq_num (qf β hβs)
          have hd_eq : (d : ℂ) = ((qf β hβs).den : ℂ) * ((d / (qf β hβs).den : ℕ) : ℂ) := by
            exact_mod_cast (Nat.mul_div_cancel' hden_dvd).symm
          rw [hd_eq]; linear_combination -((d / (qf β hβs).den : ℕ) : ℂ) * hqmul
        have hC_exp : (expZ β : RatFunc ℂ) = RatFunc.C (expZ β : ℂ) := by simp
        have hC_d : (d : RatFunc ℂ) = RatFunc.C (d : ℂ) := by simp [map_natCast]
        rw [hC_exp, hC_d, hexp_eq, hqf β hβ, map_mul]; ring
      exact hasAlgebraicSolution_of_exists_logDeriv hd_pos hc₀_ne hlog

/-- **Theorem 2 of `arXiv:2510.00892v4` (Effective Order-One `p`-Curvature Conjecture,
parametric in `C₀ ≥ 2.826`)**: for `a, b ∈ ℤ[X]` coprime over `ℚ` with `1 ≤ deg b`,
`a = 0 ∨ deg a < deg b`, `b` squarefree (`Δ_b = polyDiscRes b ≠ 0`), squarefree divisor `R₀`
of `R = rothsteinTrager a b` with the same complex roots, and root radius bound `B ≥ 1`:
`y' = (a/b) y` has a nonzero algebraic solution iff its `p`-curvature vanishes for all primes
`p ≤ σ(C₀, B, Δ_b, Δ_R)` not dividing `Δ_b`. -/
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
  intro uC
  have hb_ne : b ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hiff := hasAlgebraicSolution_iff_rothsteinTrager_splits a b hb_ne hcop
  dsimp only at hiff
  rw [hiff]
  simp only [hdeg_lt, hΔb, ne_eq, not_false_eq_true, show b.natDegree ≠ 0 by omega, false_or, true_and]
  -- Normalize sign of R = rothsteinTrager a b so R_pos.leadingCoeff > 0
  set R := rothsteinTrager a b
  have hR_lc_eq := (rothsteinTrager_leadingCoeff a b hdeg hΔb hdeg_lt).1
  have hR_lc_abs : R.leadingCoeff.natAbs = polyDiscRes b := by
    rw [hR_lc_eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
    rfl
  have hR_lc_ne : R.leadingCoeff ≠ 0 := by
    intro h0; rw [h0, Int.natAbs_zero] at hR_lc_abs; exact hΔb hR_lc_abs.symm
  let sgn : ℤ := if 0 < R.leadingCoeff then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  set Rpos : ℤ[X] := Polynomial.C sgn * R
  have hRpos_lc : Rpos.leadingCoeff = sgn * R.leadingCoeff := by
    have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  have hRpos_lc_pos : 0 < Rpos.leadingCoeff := by
    rw [hRpos_lc]; dsimp only [sgn]; split_ifs with h
    · linarith
    · omega
  have hRpos_lc_abs : Rpos.leadingCoeff.natAbs = polyDiscRes b := by
    rw [hRpos_lc, Int.natAbs_mul, show sgn.natAbs = 1 by dsimp only [sgn]; split_ifs <;> rfl,
      one_mul, hR_lc_abs]
  have hR0_dvd_pos : R₀ ∣ Rpos := dvd_mul_of_dvd_right hdvd _
  have hsame_pos : ∀ z : ℂ, Polynomial.aeval z Rpos = 0 ↔ Polynomial.aeval z R₀ = 0 := by
    intro z
    rw [← hsame_roots z]
    have hsgn_C : (sgn : ℂ) ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
    simp [Rpos, mul_eq_zero, hsgn_C]
  have hB_pos : ∀ z : ℂ, Polynomial.aeval z Rpos = 0 → ‖z‖ ≤ B := fun z hz =>
    hB_roots z ((hsame_roots z).mpr ((hsame_pos z).mp hz))
  have hsplit_Q_iff : (R.map (Int.castRingHom ℚ)).Splits ↔ (Rpos.map (Int.castRingHom ℚ)).Splits := by
    have h1 : Rpos.map (Int.castRingHom ℚ) = Polynomial.C (sgn : ℚ) * R.map (Int.castRingHom ℚ) := by
      simp [Rpos]
    have h2 : R.map (Int.castRingHom ℚ) = Polynomial.C (sgn : ℚ) * Rpos.map (Int.castRingHom ℚ) := by
      rw [h1, ← mul_assoc, ← map_mul, show (sgn : ℚ) * (sgn : ℚ) = 1 by exact_mod_cast hsgn_sq,
        map_one, one_mul]
    constructor
    · intro h; rw [h1]; exact Polynomial.Splits.mul (Polynomial.Splits.C _) h
    · intro h; rw [h2]; exact Polynomial.Splits.mul (Polynomial.Splits.C _) h
  rw [hsplit_Q_iff, effective_kronecker_of_lcm_bound Rpos R₀ hRpos_lc_pos hR0_dvd_pos hΔ₀
    hsame_pos hC₀ hB hlcm hB_pos, hRpos_lc_abs]
  have hmod_iff : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ polyDiscRes b →
      ((Rpos.map (Int.castRingHom (ZMod p))).Splits ↔
       pCurvatureOrderOne p
         (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (a.map (Int.castRingHom (ZMod p))) /
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (b.map (Int.castRingHom (ZMod p)))) = 0) := by
    intro p _ hndvd
    have hpc := pCurvatureOrderOne_eq_zero_iff_rothsteinTrager_splits a b hdeg hdeg_lt hndvd
    dsimp only at hpc
    rw [hpc]
    have h1 : Rpos.map (Int.castRingHom (ZMod p)) =
        Polynomial.C (sgn : ZMod p) * R.map (Int.castRingHom (ZMod p)) := by simp [Rpos]
    have h2 : R.map (Int.castRingHom (ZMod p)) =
        Polynomial.C (sgn : ZMod p) * Rpos.map (Int.castRingHom (ZMod p)) := by
      rw [h1, ← mul_assoc, ← map_mul,
        show (sgn : ZMod p) * (sgn : ZMod p) = 1 by rw [← Int.cast_mul, hsgn_sq, Int.cast_one],
        map_one, one_mul]
    constructor
    · intro h; rw [h2]; exact Polynomial.Splits.mul (Polynomial.Splits.C _) h
    · intro h; rw [h1]; exact Polynomial.Splits.mul (Polynomial.Splits.C _) h
  constructor
  · intro h p _ hp_le hndvd
    exact (hmod_iff p hndvd).mp (h p Fact.out hp_le hndvd)
  · intro h p hp hp_le hndvd
    have : Fact p.Prime := ⟨hp⟩
    exact (hmod_iff p hndvd).mpr (h p hp_le hndvd)

/-- **Unconditional Effective Order-One `p`-Curvature Conjecture (`C₀ = 18`)**:
zero external hypotheses, using pure Mathlib's Chebyshev bound `lcmUpto_le_eighteen_pow`. -/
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
           algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (b.map (Int.castRingHom (ZMod p)))) = 0 :=
  effective_p_curvature_order_one_of_lcm_bound a b R₀ hdeg hdeg_lt hΔb hcop hdvd hΔ₀
    hsame_roots (C₀ := 18) (by norm_num) hB lcmUpto_le_eighteen_pow hB_roots

/-- **"Otherwise" branch of Theorem 2 (`arXiv:2510.00892v4`)**: if `b` is not square-free or
`deg a ≥ deg b` (with `a, b` coprime over `ℚ` and `a ≠ 0`), then `y' = (a/b) y` has NO nonzero
algebraic solution. -/
theorem not_hasAlgebraicSolution_of_non_fuchsian
    (a b : ℤ[X]) (hb : b ≠ 0)
    (hcop : IsCoprime (a.map (Int.castRingHom ℚ)) (b.map (Int.castRingHom ℚ)))
    (hfail : (a ≠ 0 ∧ b.natDegree ≤ a.natDegree) ∨ polyDiscRes b = 0) :
    ¬ HasAlgebraicSolution
      (algebraMap ℂ[X] (RatFunc ℂ) (a.map (Int.castRingHom ℂ)) /
       algebraMap ℂ[X] (RatFunc ℂ) (b.map (Int.castRingHom ℂ))) := by
  have hiff := hasAlgebraicSolution_iff_rothsteinTrager_splits a b hb hcop
  dsimp only at hiff
  rw [hiff]
  rintro ⟨hdeg, hΔ, _⟩
  rcases hfail with ⟨ha, hle⟩ | hΔ0
  · rcases hdeg with rfl | hlt
    · exact ha rfl
    · omega
  · exact hΔ hΔ0

end EffectivePCurvature
end
