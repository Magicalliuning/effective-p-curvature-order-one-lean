module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import EffectivePCurvature.AnalyticBounds
public import EffectivePCurvature.LagrangePade
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Denominator Bounds (`arXiv:2510.00892v4` `lem:binomred` & `prop:DNMbound`)

Proves without p-adic completions:
1. Elementary Legendre bound `(p - 1) * padicValNat p t! ≤ t`.
2. Elementary integer Newton lifting + polynomial division mod `p^j` in `ℤ[X]`.
3. `lem:binomred`: denominator multiple of `genBinom (k α + s) t` under splitting mod `p ≤ t`.
4. `prop:DNMbound`: explicit denominator multiple of `Ω_{M,N}(α) * N!^(2M+1) / σ!`,
   combining `LagrangePade.lagrange_pade_sum`, `Omega_mul_lagrangeCoeff_eq`,
   `lem:binomred`, and `Chebyshev.choose_dvd_lcmUpto`.
-/

@[expose] public section

noncomputable section
namespace EffectivePCurvature

open Polynomial Finset

/-- Discriminant-resultant invariant `Δ_R = |res(R, R')|`. -/
def polyDiscRes (R : ℤ[X]) : ℕ :=
  (R.resultant (Polynomial.derivative R)).natAbs

/-- Radical-like factor `δ(Δ) = ∏_{p ∣ Δ} p^(1 / (p - 1))`. -/
def deltaRad (Δ : ℕ) : ℝ :=
  ∏ p ∈ Δ.primeFactors, (p : ℝ) ^ (1 / ((p : ℝ) - 1))

/-- The bad-prime part of `t!`: `∏_{p ∣ t!, p ∣ Δ} p^(v_p(t!))`. -/
def badFactPart (Δ t : ℕ) : ℕ :=
  ∏ p ∈ t.factorial.primeFactors.filter (· ∣ Δ), p ^ padicValNat p t.factorial

/-! ### Part 1: Elementary Legendre Bound & `deltaRad` Estimate -/

lemma padicValNat_pow_eq (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : a ≠ 0) (k : ℕ) :
    padicValNat p (a ^ k) = k * padicValNat p a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicValNat.mul (pow_ne_zero k ha) ha, ih]; ring

lemma padicValNat_factorial_rec (p : ℕ) [Fact p.Prime] (t : ℕ) :
    padicValNat p t.factorial = t / p + padicValNat p (t / p).factorial := by
  have hp : p.Prime := Fact.out
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n), ih]
    by_cases hdvd : p ∣ n + 1
    · rcases hdvd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        by_contra h0; push Not at h0
        have hq0 : q = 0 := Nat.eq_zero_of_le_zero h0
        subst hq0; simp at hq
      have hdiv1 : (n + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left _ hp.pos]
      have hdiv0 : n / p = q - 1 := by
        have hn_eq : n = p * (q - 1) + (p - 1) := by
          have h1 : p * (q - 1) + p = p * q := by
            calc p * (q - 1) + p = p * (q - 1 + 1) := by ring
              _ = p * q := by rw [Nat.sub_add_cancel hq_pos]
          have hp1 : 1 ≤ p := hp.one_lt.le
          omega
        rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (Nat.sub_lt hp.pos Nat.zero_lt_one),
          add_zero]
      have hv : padicValNat p (n + 1) = 1 + padicValNat p q := by
        rw [hq, padicValNat.mul hp.ne_zero hq_pos.ne', padicValNat.self hp.one_lt]
      have hqfac : padicValNat p q.factorial = padicValNat p q + padicValNat p (q - 1).factorial := by
        conv_lhs => rw [← Nat.sub_add_cancel hq_pos, Nat.factorial_succ]
        rw [padicValNat.mul (by omega) (Nat.factorial_ne_zero _), Nat.sub_add_cancel hq_pos]
      rw [hdiv1, hdiv0, hv, hqfac]
      omega
    · have hv : padicValNat p (n + 1) = 0 := padicValNat.eq_zero_of_not_dvd hdvd
      have hdiv : (n + 1) / p = n / p := by
        have hmod : (n + 1) % p ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
        have hlt : n % p + 1 < p := by
          have h1 : n % p < p := Nat.mod_lt n hp.pos
          by_contra hge
          push Not at hge
          have heq : n % p + 1 = p := by omega
          have : (n + 1) % p = 0 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt]
            simp [heq]
          exact hmod this
        have h1 := Nat.div_add_mod n p
        have h2 := Nat.div_add_mod (n + 1) p
        have h3 : (n + 1) % p = n % p + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt hlt]
        have : p * ((n + 1) / p) = p * (n / p) := by omega
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      rw [hv, hdiv, zero_add]

theorem mul_padicValNat_factorial_le (p : ℕ) [Fact p.Prime] (t : ℕ) :
    (p - 1) * padicValNat p t.factorial ≤ t := by
  have hp : p.Prime := Fact.out
  induction t using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [padicValNat_factorial_rec p n]
      have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
      have hih := ih (n / p) hlt
      have hmul : p * (n / p) ≤ n := Nat.mul_div_le n p
      have hstep : (p - 1) * (n / p + padicValNat p (n / p).factorial) =
          (p - 1) * (n / p) + (p - 1) * padicValNat p (n / p).factorial := by ring
      have hp1 : 1 ≤ p := hp.one_lt.le
      have hsum : (p - 1) * (n / p) + (n / p) = p * (n / p) := by
        calc (p - 1) * (n / p) + (n / p) = (p - 1 + 1) * (n / p) := by ring
          _ = p * (n / p) := by rw [Nat.sub_add_cancel hp1]
      omega

lemma one_le_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s')
    have h2 : 1 ≤ ∏ i ∈ s', f i := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith only [h1, h2]

lemma prod_le_prod_of_subset_real {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → ℝ) (hf_pos : ∀ i ∈ s, 0 ≤ f i) (hf_ge1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have hsplit : t = s ∪ (t \ s) := (Finset.union_sdiff_of_subset hst).symm
  have hdisj : Disjoint s (t \ s) := Finset.disjoint_sdiff
  conv_rhs => rw [hsplit, Finset.prod_union hdisj]
  have hs_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf_pos
  have hrest_ge1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    one_le_finset_prod_real (t \ s) f fun i hi =>
      hf_ge1 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  nlinarith only [hs_nn, hrest_ge1]

lemma one_le_deltaRad (Δ : ℕ) : 1 ≤ deltaRad Δ := by
  unfold deltaRad
  refine one_le_finset_prod_real _ _ fun p hp => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.one_lt.le
  have hexp : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.one_lt
    positivity
  exact Real.one_le_rpow hp1 hexp

lemma badFactPart_pos (Δ t : ℕ) : 0 < badFactPart Δ t := by
  unfold badFactPart
  refine Finset.prod_pos fun p hp => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact pow_pos hp'.pos _

lemma badFactPart_le_deltaRad_pow (Δ t : ℕ) (hΔ : Δ ≠ 0) :
    (badFactPart Δ t : ℝ) ≤ deltaRad Δ ^ t := by
  unfold badFactPart deltaRad
  rw [Nat.cast_prod, ← Finset.prod_pow]
  have hsub : t.factorial.primeFactors.filter (· ∣ Δ) ⊆ Δ.primeFactors := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp.1, hp.2, hΔ⟩
  calc (∏ p ∈ t.factorial.primeFactors.filter (· ∣ Δ), ((p ^ padicValNat p t.factorial : ℕ) : ℝ))
      ≤ ∏ p ∈ t.factorial.primeFactors.filter (· ∣ Δ), ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ t := by
        gcongr with p hp
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have : Fact p.Prime := ⟨hp'⟩
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.one_lt.le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.one_lt
          linarith
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_natCast _ t,
          ← Real.rpow_mul hp_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
        rw [one_div_mul_eq_div, le_div_iff₀ hpm1]
        have hleg := mul_padicValNat_factorial_le p t
        have hcast : ((p - 1 : ℕ) : ℝ) * (padicValNat p t.factorial : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast hleg
        have hsub1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp'.one_lt.le, Nat.cast_one]
        rw [hsub1] at hcast
        linarith
    _ ≤ ∏ p ∈ Δ.primeFactors, ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ t := by
        refine prod_le_prod_of_subset_real hsub _ (fun _ _ => by positivity) fun p hp _ => ?_
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.one_lt.le
        have hexp : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by
          have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.one_lt
          positivity
        exact one_le_pow₀ (Real.one_le_rpow hp1 hexp)

/-! ### Part 2: Integrality & Bezout Prime-Stripping -/

lemma isIntegral_int {L : Type*} [Field L] (z : ℤ) : IsIntegral ℤ (z : L) := by
  have h : (z : L) = algebraMap ℤ L z := (eq_intCast (algebraMap ℤ L) z).symm
  rw [h]
  exact isIntegral_algebraMap

lemma isIntegral_nat {L : Type*} [Field L] (n : ℕ) : IsIntegral ℤ (n : L) := by
  simpa using isIntegral_int (L := L) (n : ℤ)

lemma isIntegral_finset_sum {ι L : Type*} [Field L] (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, IsIntegral ℤ (f i)) : IsIntegral ℤ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isIntegral_zero]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isIntegral_finset_prod {ι L : Type*} [Field L] (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, IsIntegral ℤ (f i)) : IsIntegral ℤ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isIntegral_one]
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isIntegral_leadingCoeff_mul_root {L : Type*} [Field L]
    (R : ℤ[X]) (hdeg : 1 ≤ R.natDegree) {α : L} (hα : Polynomial.aeval α R = 0) :
    IsIntegral ℤ ((R.leadingCoeff : L) * α) := by
  set n : ℕ := R.natDegree
  set r : ℤ := R.leadingCoeff
  let Q : ℤ[X] := X ^ n + ∑ k ∈ range n, C (R.coeff k * r ^ (n - 1 - k)) * X ^ k
  refine ⟨Q, ?_, ?_⟩
  · -- Q is monic of degree n
    have hmon : (X ^ n : ℤ[X]).Monic := Polynomial.monic_X_pow n
    have hsum_deg : (∑ k ∈ range n, C (R.coeff k * r ^ (n - 1 - k)) * X ^ k).degree < (X ^ n : ℤ[X]).degree := by
      have hle : (∑ k ∈ range n, C (R.coeff k * r ^ (n - 1 - k)) * X ^ k).natDegree ≤ n - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
        have hk' : k < n := Finset.mem_range.mp hk
        calc (C (R.coeff k * r ^ (n - 1 - k)) * X ^ k).natDegree
            ≤ (C (R.coeff k * r ^ (n - 1 - k))).natDegree + (X ^ k).natDegree :=
              Polynomial.natDegree_mul_le
          _ = k := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
          _ ≤ n - 1 := by omega
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (by omega : _ < n))
    exact hmon.add_of_left hsum_deg
  · -- aeval (r * α) Q = r^(n - 1) * aeval α R = 0
    have heval : Polynomial.aeval ((r : L) * α) Q = (r : L) ^ (n - 1) * Polynomial.aeval α R := by
      have hR : Polynomial.aeval α R =
          ∑ k ∈ range (n + 1), (R.coeff k : L) * α ^ k := by
        rw [Polynomial.aeval_eq_sum_range]
        simp only [zsmul_eq_mul]
        rfl
      simp only [Q, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
      simp only [eq_intCast]
      rw [hR, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k < n := Finset.mem_range.mp hk
        rw [mul_pow]
        have hexp : (n - 1 - k) + k = n - 1 := by omega
        calc (R.coeff k : L) * (r : L) ^ (n - 1 - k) * ((r : L) ^ k * α ^ k)
            = (r : L) ^ ((n - 1 - k) + k) * ((R.coeff k : L) * α ^ k) := by rw [pow_add]; ring
          _ = (r : L) ^ (n - 1) * ((R.coeff k : L) * α ^ k) := by rw [hexp]
      · have hlc : R.coeff n = r := rfl
        rw [hlc, mul_pow]
        have hexp : (n - 1) + 1 = n := by omega
        calc (r : L) ^ n * α ^ n
            = (r : L) ^ ((n - 1) + 1) * α ^ n := by rw [hexp]
          _ = (r : L) ^ (n - 1) * ((r : L) * α ^ n) := by rw [pow_succ]; ring
    exact (Polynomial.aeval_def ((r : L) * α) Q).symm.trans (by rw [heval, hα, mul_zero])

lemma isIntegral_natAbs_leadingCoeff_mul_root {L : Type*} [Field L]
    (R : ℤ[X]) (hdeg : 1 ≤ R.natDegree) {α : L} (hα : Polynomial.aeval α R = 0) :
    IsIntegral ℤ ((R.leadingCoeff.natAbs : L) * α) := by
  have hbase := isIntegral_leadingCoeff_mul_root R hdeg hα
  rcases Int.natAbs_eq R.leadingCoeff with hpos | hneg
  · have hcast : (R.leadingCoeff.natAbs : L) = (R.leadingCoeff : L) := by
      have : ((R.leadingCoeff.natAbs : ℤ) : L) = (R.leadingCoeff : L) := by rw [← hpos]
      simpa using this
    rw [hcast]; exact hbase
  · have hcast : (R.leadingCoeff.natAbs : L) = -(R.leadingCoeff : L) := by
      have : ((R.leadingCoeff.natAbs : ℤ) : L) = -(R.leadingCoeff : L) := by
        rw [show (R.leadingCoeff.natAbs : ℤ) = -R.leadingCoeff by omega]; push_cast; rfl
      simpa using this
    rw [hcast, neg_mul]
    exact hbase.neg

lemma isIntegral_of_gcd_mul {L : Type*} [Field L] {a b : ℕ} {x : L}
    (ha : IsIntegral ℤ ((a : L) * x)) (hb : IsIntegral ℤ ((b : L) * x)) :
    IsIntegral ℤ (((Nat.gcd a b : ℕ) : L) * x) := by
  have hbez : ((Nat.gcd a b : ℕ) : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b :=
    Nat.gcd_eq_gcd_ab a b
  have hcast : ((Nat.gcd a b : ℕ) : L) * x =
      (Nat.gcdA a b : L) * ((a : L) * x) + (Nat.gcdB a b : L) * ((b : L) * x) := by
    have hL : (((Nat.gcd a b : ℕ) : ℤ) : L) =
        (((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b : ℤ) : L) := by rw [hbez]
    push_cast at hL
    rw [hL]; ring
  rw [hcast]
  exact ((isIntegral_int _).mul ha).add ((isIntegral_int _).mul hb)

lemma isIntegral_strip_prime {L : Type*} [Field L] {D m p : ℕ} {x : L}
    (hp : p.Prime) (_hD : D ≠ 0) (hm : ¬ p ∣ m)
    (hDx : IsIntegral ℤ ((D : L) * x)) (hmx : IsIntegral ℤ ((m : L) * x)) :
    IsIntegral ℤ (((D / p ^ padicValNat p D : ℕ) : L) * x) := by
  set k : ℕ := padicValNat p D
  set D' : ℕ := D / p ^ k
  have hdvd : p ^ k ∣ D := pow_padicValNat_dvd
  have hDeq : D = D' * p ^ k := (Nat.div_mul_cancel hdvd).symm
  have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hm).pow_left k
  have hgcd : Nat.gcd D (D' * m) = D' := by
    conv_lhs => rw [hDeq]
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  have hD'm : IsIntegral ℤ (((D' * m : ℕ) : L) * x) := by
    rw [Nat.cast_mul, mul_assoc]
    exact (isIntegral_nat _).mul hmx
  have := isIntegral_of_gcd_mul hDx hD'm
  rwa [hgcd] at this

lemma isIntegral_strip_finset {L : Type*} [Field L] {x : L}
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hgood : ∀ p ∈ S, ∃ m : ℕ, ¬ p ∣ m ∧ IsIntegral ℤ ((m : L) * x)) :
    ∀ D : ℕ, D ≠ 0 → IsIntegral ℤ ((D : L) * x) →
      IsIntegral ℤ (((D / ∏ p ∈ S, p ^ padicValNat p D : ℕ) : L) * x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro D _ hDx
    simpa using hDx
  | @insert p s hp_not_mem ih =>
    intro D hD hDx
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    obtain ⟨m, hm, hmx⟩ := hgood p (Finset.mem_insert_self p s)
    have hD'x := isIntegral_strip_prime hp hD hm hDx hmx
    set D' : ℕ := D / p ^ padicValNat p D
    have hD'_ne : D' ≠ 0 := by
      have hdvd : p ^ padicValNat p D ∣ D := pow_padicValNat_dvd
      intro h0
      have : D = 0 := by
        rw [← Nat.div_mul_cancel hdvd, show D / p ^ padicValNat p D = D' from rfl, h0, zero_mul]
      exact hD this
    have hih := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
      (fun q hq => hgood q (Finset.mem_insert_of_mem hq)) D' hD'_ne hD'x
    have hprod_eq : ∏ q ∈ s, q ^ padicValNat q D' = ∏ q ∈ s, q ^ padicValNat q D := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq_prime : q.Prime := hS q (Finset.mem_insert_of_mem hq)
      have hqp : q ≠ p := fun e => hp_not_mem (e ▸ hq)
      have : Fact q.Prime := ⟨hq_prime⟩
      have hdvd : p ^ padicValNat p D ∣ D := pow_padicValNat_dvd
      have hD_eq : D = D' * p ^ padicValNat p D := (Nat.div_mul_cancel hdvd).symm
      have hv_pk : padicValNat q (p ^ padicValNat p D) = 0 := by
        rw [padicValNat_pow_eq q hp.ne_zero]
        have hnot : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp h)
        rw [padicValNat.eq_zero_of_not_dvd hnot, mul_zero]
      have hv : padicValNat q D = padicValNat q D' := by
        conv_lhs => rw [hD_eq]
        rw [padicValNat.mul hD'_ne (pow_ne_zero _ hp.ne_zero), hv_pk, add_zero]
      rw [hv]
    rw [Finset.prod_insert hp_not_mem, ← Nat.div_div_eq_div_mul]
    rwa [hprod_eq] at hih

/-! ### Part 3: Elementary Newton Lifting & Polynomial Division Mod `p^j` -/

lemma eval_add_mul_dvd_sq (R : ℤ[X]) (a d : ℤ) :
    d ^ 2 ∣ R.eval (a + d) - (R.eval a + R.derivative.eval a * d) := by
  induction R using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [eval_add, derivative_add]
    have : (f.eval (a + d) + g.eval (a + d)) -
        ((f.eval a + g.eval a) + (f.derivative.eval a + g.derivative.eval a) * d) =
        (f.eval (a + d) - (f.eval a + f.derivative.eval a * d)) +
        (g.eval (a + d) - (g.eval a + g.derivative.eval a * d)) := by ring
    rw [this]
    exact dvd_add hf hg
  | monomial k c =>
    simp only [eval_monomial, derivative_monomial]
    have hpow : ∀ m : ℕ, d ^ 2 ∣ (a + d) ^ m - (a ^ m + (m : ℤ) * a ^ (m - 1) * d) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rcases ih with ⟨q, hq⟩
        have hstep : (a + d) ^ (m + 1) - (a ^ (m + 1) + ((m + 1 : ℕ) : ℤ) * a ^ m * d) =
            d ^ 2 * ((a + d) * q + (m : ℤ) * a ^ (m - 1)) := by
          cases m with
          | zero =>
            simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, sub_self] at hq
            have hq0 : d ^ 2 * q = 0 := hq.symm
            simp only [Nat.zero_add, pow_one, pow_zero, Nat.cast_one, one_mul, Nat.cast_zero,
              zero_mul, add_zero]
            linear_combination (a + d) * (-hq0)
          | succ m' =>
            have hq' : (a + d) ^ (m' + 1) = a ^ (m' + 1) + ((m' + 1 : ℕ) : ℤ) * a ^ m' * d + d ^ 2 * q := by
              have : m' + 1 - 1 = m' := rfl
              rw [this] at hq
              linear_combination hq
            rw [pow_succ, hq']
            push_cast
            ring
        exact ⟨(a + d) * q + (m : ℤ) * a ^ (m - 1), hstep⟩
    rcases hpow k with ⟨q, hq⟩
    refine ⟨c * q, ?_⟩
    have : c * (a + d) ^ k - (c * a ^ k + c * (k : ℤ) * a ^ (k - 1) * d) =
        c * ((a + d) ^ k - (a ^ k + (k : ℤ) * a ^ (k - 1) * d)) := by ring
    rw [this, hq]; ring

lemma eval_mod_dvd (R : ℤ[X]) {p a b : ℤ} (h : p ∣ (a - b)) :
    p ∣ (R.eval a - R.eval b) := by
  rcases h with ⟨k, hk⟩
  have hab : a = b + p * k := by linarith
  rw [hab]
  induction R using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [eval_add]
    rw [show f.eval (b + p * k) + g.eval (b + p * k) - (f.eval b + g.eval b) =
        (f.eval (b + p * k) - f.eval b) + (g.eval (b + p * k) - g.eval b) by ring]
    exact dvd_add hf hg
  | monomial m c =>
    simp only [eval_monomial]
    have hpow : p ∣ (b + p * k) ^ m - b ^ m := by
      have := sub_dvd_pow_sub_pow (b + p * k) b m
      rw [show (b + p * k) - b = p * k by ring] at this
      exact dvd_trans (dvd_mul_right p k) this
    rw [show c * (b + p * k) ^ m - c * b ^ m = c * ((b + p * k) ^ m - b ^ m) by ring]
    exact dvd_mul_of_dvd_right hpow c

/-- Elementary integer Newton lifting: a simple root of `R mod p` lifts to `ℤ / p^j ℤ` for all `j`. -/
theorem newton_lift_root (R : ℤ[X]) {p : ℕ} (hp : p.Prime) (a₀ : ℤ)
    (hroot : (p : ℤ) ∣ R.eval a₀) (hsimple : ¬ ((p : ℤ) ∣ R.derivative.eval a₀)) :
    ∀ j : ℕ, ∃ a : ℤ, (p : ℤ) ∣ (a - a₀) ∧ (p : ℤ) ^ j ∣ R.eval a := by
  intro j
  induction j with
  | zero => exact ⟨a₀, by simp, by simp⟩
  | succ j ih =>
    rcases eq_or_ne j 0 with rfl | hj
    · exact ⟨a₀, by simp, by simpa using hroot⟩
    · rcases ih with ⟨a, hcong, hdvd⟩
      rcases hdvd with ⟨q, hq⟩
      have hsimple_a : ¬ ((p : ℤ) ∣ R.derivative.eval a) := by
        intro hdiv
        have hdiff := eval_mod_dvd R.derivative hcong
        have : (p : ℤ) ∣ R.derivative.eval a₀ := by
          have := dvd_sub hdiv hdiff
          rwa [sub_sub_cancel] at this
        exact hsimple this
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hcop : IsCoprime (R.derivative.eval a) (p : ℤ) :=
        (hp_int.coprime_iff_not_dvd.mpr hsimple_a).symm
      rcases hcop with ⟨u, v, huv⟩
      set t : ℤ := -q * u
      set a' : ℤ := a + t * (p : ℤ) ^ j
      refine ⟨a', ?_, ?_⟩
      · have hpj : (p : ℤ) ∣ (p : ℤ) ^ j := dvd_pow_self _ hj
        have : a' - a₀ = (a - a₀) + t * (p : ℤ) ^ j := by dsimp [a']; ring
        rw [this]
        exact dvd_add hcong (dvd_mul_of_dvd_right hpj t)
      · have htay := eval_add_mul_dvd_sq R a (t * (p : ℤ) ^ j)
        have hsq_dvd : (p : ℤ) ^ (j + 1) ∣ (t * (p : ℤ) ^ j) ^ 2 := by
          rw [mul_pow, ← pow_mul]
          refine dvd_mul_of_dvd_right ?_ _
          exact pow_dvd_pow (p : ℤ) (by omega)
        have hrem_dvd : (p : ℤ) ^ (j + 1) ∣
            R.eval a' - (R.eval a + R.derivative.eval a * (t * (p : ℤ) ^ j)) :=
          dvd_trans hsq_dvd htay
        have hlin : R.eval a + R.derivative.eval a * (t * (p : ℤ) ^ j) =
            (p : ℤ) ^ (j + 1) * (q * v) := by
          rw [hq, pow_succ]
          dsimp [t]
          linear_combination -(p : ℤ) ^ j * q * huv
        have hlin_dvd : (p : ℤ) ^ (j + 1) ∣ R.eval a + R.derivative.eval a * (t * (p : ℤ) ^ j) :=
          ⟨q * v, hlin⟩
        have hadd := dvd_add hrem_dvd hlin_dvd
        rwa [sub_add_cancel] at hadd

/-- If `U ∈ ℤ[X]` vanishes mod `p^j` on `s` pairwise mod-`p`-distinct integers and `deg U < |s|`,
then `p^j` divides every coefficient of `U`. -/
lemma poly_dvd_pow_of_eval_dvd_distinct {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ∀ (s : Finset ℤ) (U : ℤ[X]),
      (U = 0 ∨ U.natDegree < s.card) →
      (∀ a ∈ s, (p : ℤ) ^ j ∣ U.eval a) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ ((p : ℤ) ∣ (a - b))) →
      ∃ H : ℤ[X], U = C ((p : ℤ) ^ j) * H := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro U hdeg _ _
    rcases hdeg with rfl | hlt
    · exact ⟨0, by simp⟩
    · simp at hlt
  | @insert a s' ha_not_mem ih =>
    intro U hdeg heval hdist
    by_cases hU : U = 0
    · exact ⟨0, by simp [hU]⟩
    have hdeg_lt : U.natDegree < s'.card + 1 := by
      rcases hdeg with h0 | hlt
      · exact absurd h0 hU
      · rwa [Finset.card_insert_of_notMem ha_not_mem] at hlt
    set Q : ℤ[X] := U /ₘ (X - C a)
    have hmon : (X - C a : ℤ[X]).Monic := Polynomial.monic_X_sub_C a
    have hdiv : U = (X - C a) * Q + C (U.eval a) := by
      have h1 := (Polynomial.modByMonic_add_div U (X - C a)).symm
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, add_comm] at h1
      simpa [Q] using h1
    have hUa : (p : ℤ) ^ j ∣ U.eval a := heval a (Finset.mem_insert_self a s')
    rcases hUa with ⟨c, hc⟩
    have hQ_deg : Q = 0 ∨ Q.natDegree < s'.card := by
      by_cases hQ0 : Q = 0
      · exact Or.inl hQ0
      · right
        have hmul_deg : ((X - C a) * Q).natDegree = Q.natDegree + 1 := by
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hQ0,
            Polynomial.natDegree_X_sub_C, add_comm]
        have hU_deg : U.natDegree = Q.natDegree + 1 := by
          rw [hdiv]
          have hC_lt : (C (U.eval a)).degree < ((X - C a) * Q).degree := by
            rw [Polynomial.degree_eq_natDegree (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) hQ0), hmul_deg]
            exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.succ_pos Q.natDegree)
          rw [Polynomial.natDegree_add_eq_left_of_degree_lt hC_lt, hmul_deg]
        omega
    have hQ_eval : ∀ b ∈ s', (p : ℤ) ^ j ∣ Q.eval b := by
      intro b hb
      have hUb : (p : ℤ) ^ j ∣ U.eval b := heval b (Finset.mem_insert_of_mem hb)
      have hdiff : (b - a) * Q.eval b = U.eval b - U.eval a := by
        have := congrArg (Polynomial.eval b) hdiv
        simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at this
        linarith
      have hprod_dvd : (p : ℤ) ^ j ∣ (b - a) * Q.eval b := by
        rw [hdiff]; exact dvd_sub hUb ⟨c, hc⟩
      have hne : b ≠ a := fun e => ha_not_mem (e ▸ hb)
      have hndvd : ¬ ((p : ℤ) ∣ (b - a)) :=
        hdist b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self a s') hne
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hcop : IsCoprime ((p : ℤ) ^ j) (b - a) :=
        (hp_int.coprime_iff_not_dvd.mpr hndvd).pow_left
      exact hcop.dvd_of_dvd_mul_left hprod_dvd
    have hQ_dist : ∀ x ∈ s', ∀ y ∈ s', x ≠ y → ¬ ((p : ℤ) ∣ (x - y)) :=
      fun x hx y hy hxy => hdist x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    obtain ⟨Q', hQ'⟩ := ih Q hQ_deg hQ_eval hQ_dist
    refine ⟨(X - C a) * Q' + C c, ?_⟩
    rw [hdiv, hQ', hc, map_mul]
    ring

lemma prod_consecutive_dvd_factorial (z : ℤ) (t : ℕ) :
    (t.factorial : ℤ) ∣ ∏ r ∈ range t, (z - (r : ℤ)) := by
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    by_cases htz : t ≤ z
    · have hprod : ∏ r ∈ range t, ((z : ℤ) - (r : ℤ)) = (z.descFactorial t : ℤ) := by
        clear htz
        induction t with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul, ih]
          by_cases hm : m ≤ z
          · rw [Nat.cast_sub hm]; ring
          · push Not at hm
            have h0 : z.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hm
            have h0' : (z - m : ℕ) = 0 := Nat.sub_eq_zero_of_le hm.le
            simp [h0, h0']
      rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      exact dvd_mul_right _ _
    · push Not at htz
      have h0 : ∏ r ∈ range t, ((z : ℤ) - (r : ℤ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr htz) (by simp)
      rw [h0]; exact dvd_zero _
  · push Not at hz
    have hneg : 0 ≤ -z - 1 := by omega
    lift (-z - 1) to ℕ using hneg with m hm
    have hz_eq : z = -((m : ℤ) + 1) := by omega
    have hprod : ∏ r ∈ range t, (z - (r : ℤ)) =
        (-1 : ℤ) ^ t * ((m + t).descFactorial t : ℤ) := by
      have h1 : ∏ r ∈ range t, (z - (r : ℤ)) = (-1 : ℤ) ^ t * ∏ r ∈ range t, ((m + 1 + r : ℕ) : ℤ) := by
        have hconst : (-1 : ℤ) ^ t = ∏ _r ∈ range t, (-1 : ℤ) := by rw [Finset.prod_const, Finset.card_range]
        rw [hconst, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [hz_eq]; push_cast; ring
      rw [h1]
      congr 1
      have hdesc : ∏ r ∈ range t, ((m + 1 + r : ℕ) : ℤ) = ((m + t).descFactorial t : ℤ) := by
        clear h1
        induction t with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, ih]
          have hstep : (m + (k + 1)).descFactorial (k + 1) = (m + k + 1) * (m + k).descFactorial k := by
            rw [show m + (k + 1) = (m + k) + 1 by omega, Nat.succ_descFactorial_succ]
          rw [hstep, Nat.cast_mul]; push_cast; ring
      exact hdesc
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Core prime-coprime integrality lemma: if `R mod p` has `n = R.natDegree` simple roots in `ℤ/pℤ`
and `p ∤ R.leadingCoeff`, then there exists `m : ℕ` with `¬ p ∣ m` such that
`(m : L) * genBinom (k * α + s) t` is integral over `ℤ`. -/
theorem exists_coprime_mul_genBinom_isIntegral {L : Type*} [Field L] [CharZero L]
    (R : ℤ[X]) (hdeg : 1 ≤ R.natDegree) {α : L} (hα : Polynomial.aeval α R = 0)
    {p : ℕ} (hp : p.Prime) (hlc : ¬ ((p : ℤ) ∣ R.leadingCoeff))
    (roots0 : Fin R.natDegree → ℤ)
    (hroots0_eval : ∀ m, (p : ℤ) ∣ R.eval (roots0 m))
    (hroots0_simple : ∀ m, ¬ ((p : ℤ) ∣ R.derivative.eval (roots0 m)))
    (hroots0_dist : ∀ m₁ m₂, m₁ ≠ m₂ → ¬ ((p : ℤ) ∣ (roots0 m₁ - roots0 m₂)))
    (k s : ℤ) (t : ℕ) :
    ∃ m : ℕ, ¬ p ∣ m ∧ IsIntegral ℤ ((m : L) * genBinom ((k : L) * α + (s : L)) t) := by
  classical
  let n : ℕ := R.natDegree
  set j : ℕ := padicValNat p t.factorial
  -- Step 1: Newton-lift all n roots to mod p^j
  have hlift : ∀ m : Fin n, ∃ a : ℤ, (p : ℤ) ∣ (a - roots0 m) ∧ (p : ℤ) ^ j ∣ R.eval a :=
    fun m => newton_lift_root R hp (roots0 m) (hroots0_eval m) (hroots0_simple m) j
  choose a ha_cong ha_eval using hlift
  have ha_dist : ∀ m₁ m₂ : Fin n, m₁ ≠ m₂ → ¬ ((p : ℤ) ∣ (a m₁ - a m₂)) := by
    intro m₁ m₂ hne hdvd
    have hdiff : roots0 m₁ - roots0 m₂ = (a m₁ - a m₂) - (a m₁ - roots0 m₁) + (a m₂ - roots0 m₂) := by
      ring
    apply hroots0_dist m₁ m₂ hne
    rw [hdiff]
    exact dvd_add (dvd_sub hdvd (ha_cong m₁)) (ha_cong m₂)
  have ha_inj : Function.Injective a := by
    intro m₁ m₂ heq
    by_contra hne
    exact ha_dist m₁ m₂ hne (by rw [heq, sub_self]; exact dvd_zero _)
  set S : Finset ℤ := Finset.univ.image a
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
  have hS_dist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ ((p : ℤ) ∣ (x - y)) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨m₂, _, rfl⟩
    exact ha_dist m₁ m₂ (fun e => hxy (congrArg a e))
  -- Step 2: P(X) = ∏ (X - a_m) is monic of degree n, and R = C r_n * P + C (p^j) * H
  set P : ℤ[X] := ∏ m : Fin n, (X - C (a m))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C (a m)
  have hP_deg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod Finset.univ (fun m => X - C (a m))
      (fun m _ => Polynomial.X_sub_C_ne_zero (a m))]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hP_eval : ∀ m : Fin n, P.eval (a m) = 0 := fun m => by
    simp only [P, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
  set D : ℤ[X] := R - C R.leadingCoeff * P
  have hD_deg : D = 0 ∨ D.natDegree < S.card := by
    rw [hS_card]
    by_cases hD0 : D = 0
    · exact Or.inl hD0
    · right
      have hRP_deg : (C R.leadingCoeff * P).natDegree = n := by
        have hr_ne : R.leadingCoeff ≠ 0 := fun h0 => hlc (by rw [h0]; exact dvd_zero _)
        rw [Polynomial.natDegree_C_mul hr_ne, hP_deg]
      have hD_le : D.natDegree ≤ n := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        rw [hRP_deg]; simp [n]
      refine lt_of_le_of_ne hD_le ?_
      intro heq
      have hcoeff_n : D.coeff n = 0 := by
        simp only [D, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hP_lc : P.coeff n = 1 := by rw [← hP_monic.leadingCoeff, Polynomial.leadingCoeff, hP_deg]
        rw [hP_lc, mul_one]
        change R.coeff R.natDegree - R.leadingCoeff = 0
        rw [Polynomial.leadingCoeff, sub_self]
      have hD_lc : D.coeff D.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD0
      rw [heq] at hD_lc
      exact hD_lc hcoeff_n
  have hD_eval : ∀ x ∈ S, (p : ℤ) ^ j ∣ D.eval x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    simp only [D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hP_eval m, mul_zero,
      sub_zero]
    exact ha_eval m
  obtain ⟨H, hH⟩ := poly_dvd_pow_of_eval_dvd_distinct hp j S D hD_deg hD_eval hS_dist
  have hR_eq : C R.leadingCoeff * P = R - C ((p : ℤ) ^ j) * H := by
    have : R - C R.leadingCoeff * P = C ((p : ℤ) ^ j) * H := hH
    linear_combination -this
  -- Step 3: Divide F(X) = ∏_{r < t} (k X + s - r) by monic P in ℤ[X]
  set F : ℤ[X] := ∏ r ∈ range t, (C k * X + C (s - (r : ℤ)))
  set Q : ℤ[X] := F /ₘ P
  set U : ℤ[X] := F %ₘ P
  have hF_div : F = Q * P + U := by
    have := (Polynomial.modByMonic_add_div F P).symm
    rw [add_comm] at this
    simpa [Q, U, mul_comm] using this
  have hU_deg : U = 0 ∨ U.natDegree < S.card := by
    rw [hS_card]
    by_cases hU0 : U = 0
    · exact Or.inl hU0
    · right
      have hlt := Polynomial.degree_modByMonic_lt F hP_monic
      rw [Polynomial.degree_eq_natDegree hU0, Polynomial.degree_eq_natDegree hP_monic.ne_zero,
        hP_deg] at hlt
      exact_mod_cast hlt
  have hU_eval : ∀ x ∈ S, (p : ℤ) ^ j ∣ U.eval x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    have hFU : U.eval (a m) = F.eval (a m) := by
      have := congrArg (Polynomial.eval (a m)) hF_div
      simp only [eval_add, eval_mul, hP_eval m, mul_zero, zero_add] at this
      exact this.symm
    rw [hFU]
    have hFeval : F.eval (a m) = ∏ r ∈ range t, ((k * a m + s) - (r : ℤ)) := by
      simp only [F, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      refine Finset.prod_congr rfl fun r _ => by ring
    rw [hFeval]
    have hpj_fac : (p : ℤ) ^ j ∣ (t.factorial : ℤ) := by exact_mod_cast (pow_padicValNat_dvd (p := p) (n := t.factorial))
    exact dvd_trans hpj_fac (prod_consecutive_dvd_factorial (k * a m + s) t)
  obtain ⟨U', hU'⟩ := poly_dvd_pow_of_eval_dvd_distinct hp j S U hU_deg hU_eval hS_dist
  -- Step 4: Multiply F = Q * P + C(p^j) * U' by C r_n and substitute C r_n * P = R - C(p^j) * H
  set G : ℤ[X] := C R.leadingCoeff * U' - Q * H
  have hiden : C R.leadingCoeff * F = Q * R + C ((p : ℤ) ^ j) * G := by
    calc C R.leadingCoeff * F
        = Q * (C R.leadingCoeff * P) + C R.leadingCoeff * U := by rw [hF_div]; ring
      _ = Q * (R - C ((p : ℤ) ^ j) * H) + C R.leadingCoeff * (C ((p : ℤ) ^ j) * U') := by
          rw [hR_eq, hU']
      _ = Q * R + C ((p : ℤ) ^ j) * G := by dsimp [G]; ring
  -- Step 5: Evaluate at α (where R(α) = 0), divide by p^j, clear denominators with r_n.natAbs^d
  set m0 : ℕ := t.factorial / p ^ j
  have hm0_ndvd : ¬ p ∣ m0 := by
    have hfac_ne : t.factorial ≠ 0 := Nat.factorial_ne_zero t
    have : Fact p.Prime := ⟨hp⟩
    have hdvd : p ^ j ∣ t.factorial := pow_padicValNat_dvd
    intro hd
    have : p ^ (j + 1) ∣ t.factorial := by
      rw [pow_succ, ← Nat.mul_div_cancel' hdvd]
      exact mul_dvd_mul_left _ hd
    have hle := (padicValNat_dvd_iff_le hfac_ne).mp this
    omega
  have hfac_eq : (t.factorial : L) = ((p : L) ^ j) * (m0 : L) := by
    have : t.factorial = p ^ j * m0 := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
    have hc := congrArg (Nat.cast : ℕ → L) this
    push_cast at hc; exact hc
  have hFeval_α : Polynomial.aeval α F = (t.factorial : L) * genBinom ((k : L) * α + (s : L)) t := by
    unfold genBinom
    have hfac_ne : (t.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    rw [mul_div_cancel₀ _ hfac_ne]
    simp only [F, map_prod, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    simp only [eq_intCast, Int.cast_sub, Int.cast_natCast]
    refine Finset.prod_congr rfl fun r _ => by ring
  have hG_eq : (R.leadingCoeff : L) * (m0 : L) * genBinom ((k : L) * α + (s : L)) t =
      Polynomial.aeval α G := by
    have hev := congrArg (Polynomial.aeval α) hiden
    simp only [map_mul, map_add, Polynomial.aeval_C, hα, mul_zero, zero_add, hFeval_α] at hev
    simp only [eq_intCast, Int.cast_pow, Int.cast_natCast] at hev
    rw [hfac_eq] at hev
    have hpj_ne : ((p : L) ^ j) ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.mpr hp.ne_zero)
    apply mul_left_cancel₀ hpj_ne
    linear_combination hev
  -- Multiply by r_n.natAbs ^ G.natDegree so aeval α G becomes IsIntegral ℤ!
  set d : ℕ := G.natDegree
  set rabs : ℕ := R.leadingCoeff.natAbs
  have hrabs_ndvd : ¬ p ∣ rabs := by
    intro h
    apply hlc
    exact Int.natCast_dvd.mpr h
  have hG_int : IsIntegral ℤ ((rabs : L) ^ d * Polynomial.aeval α G) := by
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    have hα_int : IsIntegral ℤ ((rabs : L) * α) :=
      isIntegral_natAbs_leadingCoeff_mul_root R hdeg hα
    refine isIntegral_finset_sum (range (d + 1)) _ fun l hl => ?_
    have hl_le : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [zsmul_eq_mul]
    have hterm : (rabs : L) ^ d * ((G.coeff l : L) * α ^ l) =
        (G.coeff l : L) * (rabs : L) ^ (d - l) * ((rabs : L) * α) ^ l := by
      rw [mul_pow]
      have hexp : (d - l) + l = d := Nat.sub_add_cancel hl_le
      calc (rabs : L) ^ d * ((G.coeff l : L) * α ^ l)
          = (G.coeff l : L) * (rabs : L) ^ ((d - l) + l) * α ^ l := by rw [hexp]; ring
        _ = (G.coeff l : L) * (rabs : L) ^ (d - l) * ((rabs : L) ^ l * α ^ l) := by rw [pow_add]; ring
    rw [hterm]
    exact ((isIntegral_int _).mul ((isIntegral_nat _).pow _)).mul (hα_int.pow l)
  refine ⟨rabs ^ (d + 1) * m0, ?_, ?_⟩
  · intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hrabs_ndvd (hp.dvd_of_dvd_pow h1)
    · exact hm0_ndvd h2
  · have hsign : (rabs : L) = (R.leadingCoeff : L) ∨ (rabs : L) = -(R.leadingCoeff : L) := by
      rcases Int.natAbs_eq R.leadingCoeff with hpos | hneg
      · left
        have : ((rabs : ℤ) : L) = (R.leadingCoeff : L) := by dsimp [rabs]; rw [← hpos]
        simpa using this
      · right
        have : ((rabs : ℤ) : L) = -(R.leadingCoeff : L) := by
          dsimp [rabs]; rw [show (R.leadingCoeff.natAbs : ℤ) = -R.leadingCoeff by omega]; push_cast; rfl
        simpa using this
    rcases hsign with hpos | hneg
    · have heq : ((rabs ^ (d + 1) * m0 : ℕ) : L) * genBinom ((k : L) * α + (s : L)) t =
          (rabs : L) ^ d * Polynomial.aeval α G := by
        rw [← hG_eq, Nat.cast_mul, Nat.cast_pow, pow_succ, hpos]; ring
      rw [heq]; exact hG_int
    · have heq : ((rabs ^ (d + 1) * m0 : ℕ) : L) * genBinom ((k : L) * α + (s : L)) t =
          -((rabs : L) ^ d * Polynomial.aeval α G) := by
        rw [← hG_eq, Nat.cast_mul, Nat.cast_pow, pow_succ, hneg]; ring
      rw [heq]; exact hG_int.neg

/-! ### Part 4: Resultant Bridge, `lem:binomred`, Kummer's `choose_dvd_lcmUpto`, and `prop:DNMbound` -/

/-- If `f.coeff m = 0` and `g.coeff n = 0` with `1 ≤ m`, then the last row of the Sylvester
matrix is identically zero, so `f.resultant g m n = 0`. -/
theorem resultant_eq_zero_of_coeff_eq_zero {R : Type*} [CommRing R]
    (f g : R[X]) {m n : ℕ} (hm : 1 ≤ m) (hfm : f.coeff m = 0) (hgn : g.coeff n = 0) :
    f.resultant g m n = 0 := by
  unfold Polynomial.resultant
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨m + n - 1, by omega⟩ fun j => ?_
  simp only [Polynomial.sylvester, Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Fin.addCases_left, Set.mem_Icc]
    split_ifs with h
    · have hj : j₁.val = m - 1 := by omega
      have hsub : m + n - 1 - j₁.val = n := by omega
      rw [hsub, hgn]
    · rfl
  · simp only [Fin.addCases_right, Set.mem_Icc]
    split_ifs with h
    · have hj : j₁.val = n - 1 := by omega
      have hsub : m + n - 1 - j₁.val = m := by omega
      rw [hsub, hfm]
    · rfl

/-- Over any field, if `f ≠ 0` splits and `g.natDegree ≤ n`, then
`f.resultant g f.natDegree n = f.leadingCoeff ^ n * ∏_{r ∈ f.roots} g(r)`. -/
theorem resultant_eq_leadingCoeff_pow_mul_prod_eval {K : Type*} [Field K]
    {f g : K[X]} (_hf : f ≠ 0) (hsplit : f.Splits) {n : ℕ} (hg : g.natDegree ≤ n) :
    f.resultant g f.natDegree n =
      f.leadingCoeff ^ n * (f.roots.map (fun r => g.eval r)).prod := by
  have hprod_aux : ∀ s : Multiset K,
      ((s.map (fun r => X - C r)).prod).natDegree = s.card ∧
      ((s.map (fun r => X - C r)).prod).resultant g s.card n = (s.map (fun r => g.eval r)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨by simp, ?_⟩
      have h1 := Polynomial.resultant_C_left g 0 n (1 : K)
      simp at h1 ⊢
    | @cons r t ih =>
      have hmon : ((t.map (fun a => X - C a)).prod).Monic :=
        Polynomial.monic_multiset_prod_of_monic t (fun a => X - C a) fun a _ =>
          Polynomial.monic_X_sub_C a
      have hdeg_cons : ((X - C r) * (t.map (fun a => X - C a)).prod).natDegree = t.card + 1 := by
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hmon.ne_zero,
          Polynomial.natDegree_X_sub_C, ih.1, add_comm]
      refine ⟨by simpa [Multiset.map_cons, Multiset.prod_cons] using hdeg_cons, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.map_cons,
        Multiset.prod_cons]
      have hmul := Polynomial.resultant_mul_left (X - C r) ((t.map (fun a => X - C a)).prod) g n hg
      rw [Polynomial.natDegree_X_sub_C, ih.1, add_comm 1 t.card] at hmul
      rw [hmul, Polynomial.resultant_X_sub_C_left g n r hg, ih.2]
  have hfac := hsplit.eq_prod_roots
  set P : K[X] := (f.roots.map (fun r => X - C r)).prod
  have hP_deg : P.natDegree = f.roots.card := (hprod_aux f.roots).1
  have hP_res : P.resultant g f.roots.card n = (f.roots.map (fun r => g.eval r)).prod :=
    (hprod_aux f.roots).2
  have hcard : f.roots.card = f.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hmul := Polynomial.resultant_mul_left (C f.leadingCoeff) P g n hg
  rw [Polynomial.natDegree_C, zero_add, hP_deg, hcard] at hmul
  have h1 : f.resultant g f.natDegree n = (C f.leadingCoeff * P).resultant g f.natDegree n := by
    rw [← hfac]
  rw [h1, hmul]
  have hC : (C f.leadingCoeff).resultant g 0 n = f.leadingCoeff ^ n := by
    rw [Polynomial.resultant_C_left]; simp
  rw [hC, ← hcard, hP_res]

lemma natDegree_map_eq_of_lc_ne_zero {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) {p : R[X]} (hlc : φ p.leadingCoeff ≠ 0) :
    (p.map φ).natDegree = p.natDegree :=
  le_antisymm Polynomial.natDegree_map_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hlc))

lemma natDegree_derivative_int {R : ℤ[X]} (hdeg : 1 ≤ R.natDegree) :
    R.derivative.natDegree = R.natDegree - 1 := by
  have hR_ne : R ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hlc_ne : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR_ne
  have hdeg_ne : ((R.natDegree - 1 : ℕ) : ℤ) + 1 ≠ 0 := by omega
  have hcoeff : R.derivative.coeff (R.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg]
    exact mul_ne_zero hlc_ne hdeg_ne
  exact le_antisymm (Polynomial.natDegree_derivative_le R) (Polynomial.le_natDegree_of_ne_zero hcoeff)

lemma not_dvd_leadingCoeff_of_not_dvd_polyDiscRes {R : ℤ[X]} (hdeg : 1 ≤ R.natDegree)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ polyDiscRes R) :
    ¬ ((p : ℤ) ∣ R.leadingCoeff) := by
  intro hdvd
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have : Fact p.Prime := ⟨hp⟩
  have hderiv_deg : R.derivative.natDegree = R.natDegree - 1 := natDegree_derivative_int hdeg
  have hfm : (R.map φ).coeff R.natDegree = 0 := by
    rw [Polynomial.coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  have hgn : (R.derivative.map φ).coeff (R.natDegree - 1) = 0 := by
    rw [Polynomial.coeff_map, Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (dvd_mul_of_dvd_left hdvd _)
  have hres0 : (R.map φ).resultant (R.derivative.map φ) R.natDegree (R.natDegree - 1) = 0 :=
    resultant_eq_zero_of_coeff_eq_zero _ _ hdeg hfm hgn
  have hmap := Polynomial.resultant_map_map R R.derivative R.natDegree R.derivative.natDegree φ
  conv_lhs at hmap => rw [hderiv_deg]
  rw [hres0] at hmap
  have hp_dvd : (p : ℤ) ∣ R.resultant R.derivative :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmap.symm
  exact hndvd (Int.natCast_dvd.mp hp_dvd)

lemma exists_simple_roots_mod_p (R : ℤ[X]) (hdeg : 1 ≤ R.natDegree)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ polyDiscRes R)
    (hsplit : (R.map (Int.castRingHom (ZMod p))).Splits) :
    ∃ roots0 : Fin R.natDegree → ℤ,
      (∀ m, (p : ℤ) ∣ R.eval (roots0 m)) ∧
      (∀ m, ¬ ((p : ℤ) ∣ R.derivative.eval (roots0 m))) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ¬ ((p : ℤ) ∣ (roots0 m₁ - roots0 m₂))) := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  set Rp : (ZMod p)[X] := R.map φ
  have hlc_ndvd : ¬ ((p : ℤ) ∣ R.leadingCoeff) :=
    not_dvd_leadingCoeff_of_not_dvd_polyDiscRes hdeg hp hndvd
  have hlc_ne : φ R.leadingCoeff ≠ 0 := by
    intro h0; exact hlc_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hRp_deg : Rp.natDegree = R.natDegree := natDegree_map_eq_of_lc_ne_zero φ hlc_ne
  have hRp_ne : Rp ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hRp_deg; omega
  have hRp_deriv : Rp.derivative = R.derivative.map φ := Polynomial.derivative_map R φ
  have hderiv_deg : R.derivative.natDegree = R.natDegree - 1 := natDegree_derivative_int hdeg
  have hRp_deriv_le : Rp.derivative.natDegree ≤ R.natDegree - 1 := by
    rw [← hRp_deg]; exact Polynomial.natDegree_derivative_le Rp
  have hres_ne : Rp.resultant Rp.derivative Rp.natDegree (R.natDegree - 1) ≠ 0 := by
    rw [hRp_deg, hRp_deriv, ← hderiv_deg, Polynomial.resultant_map_map]
    intro h0
    have hdvd : (p : ℤ) ∣ R.resultant R.derivative :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
    exact hndvd (Int.natCast_dvd.mp hdvd)
  rw [resultant_eq_leadingCoeff_pow_mul_prod_eval hRp_ne hsplit hRp_deriv_le] at hres_ne
  have hprod_ne : (Rp.roots.map (fun r => Rp.derivative.eval r)).prod ≠ 0 :=
    (mul_ne_zero_iff.mp hres_ne).2
  have hsimple : ∀ r ∈ Rp.roots, Rp.derivative.eval r ≠ 0 := by
    intro r hr h0
    apply hprod_ne
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, h0⟩)
  have hnodup : Rp.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ Rp.roots.count r := hgt
    have hrep : Multiset.replicate 2 r ≤ Rp.roots := Multiset.le_count_iff_replicate_le.mp h2
    obtain ⟨s, hs⟩ := Multiset.le_iff_exists_add.mp hrep
    have hdvd2 : (X - C r) ^ 2 ∣ Rp := by
      rw [hsplit.eq_prod_roots, hs, Multiset.map_add, Multiset.prod_add,
        Multiset.map_replicate, Multiset.prod_replicate]
      exact ⟨C Rp.leadingCoeff * (s.map (fun a => X - C a)).prod, by ring⟩
    rcases hdvd2 with ⟨Q, hQ⟩
    have hder := congrArg Polynomial.derivative hQ
    rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
      mul_one] at hder
    have hev := congrArg (Polynomial.eval r) hder
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] at hev
    norm_num at hev
    exact hsimple r (Multiset.count_pos.mp (by omega)) hev
  have hcard : Rp.roots.card = R.natDegree := by
    rw [← hRp_deg]; exact hsplit.natDegree_eq_card_roots.symm
  -- Convert Nodup multiset of card R.natDegree to Fin R.natDegree → ZMod p
  obtain ⟨l, hl⟩ := Quotient.exists_rep Rp.roots
  have hl' : (l : Multiset (ZMod p)) = Rp.roots := hl
  have hl_nodup : l.Nodup := by rwa [← hl'] at hnodup
  have hl_len : l.length = R.natDegree := by
    have : (l : Multiset (ZMod p)).card = R.natDegree := by rw [hl']; exact hcard
    simpa using this
  let rfin : Fin R.natDegree → ZMod p := fun m => l.get (m.cast hl_len.symm)
  let roots0 : Fin R.natDegree → ℤ := fun m => ((rfin m).val : ℤ)
  have hcast_rfin : ∀ m, φ (roots0 m) = rfin m := fun m => by
    simp [φ, roots0]
  refine ⟨roots0, ?_, ?_, ?_⟩
  · intro m
    have hmem : rfin m ∈ Rp.roots := by
      rw [← hl']; exact Multiset.mem_coe.mpr (List.get_mem l _)
    have hisroot : Rp.eval (rfin m) = 0 := (Polynomial.mem_roots hRp_ne).mp hmem
    have hev : φ (R.eval (roots0 m)) = 0 := by
      rw [← Polynomial.eval_map_apply, hcast_rfin m]
      exact hisroot
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hev
  · intro m hdvd
    have hmem : rfin m ∈ Rp.roots := by
      rw [← hl']; exact Multiset.mem_coe.mpr (List.get_mem l _)
    have h0 : φ (R.derivative.eval (roots0 m)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    rw [← Polynomial.eval_map_apply, ← hRp_deriv, hcast_rfin m] at h0
    exact hsimple (rfin m) hmem h0
  · intro m₁ m₂ hne hdvd
    have h0 : φ (roots0 m₁ - roots0 m₂) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    rw [map_sub, hcast_rfin m₁, hcast_rfin m₂, sub_eq_zero] at h0
    have heq_idx : m₁.cast hl_len.symm = m₂.cast hl_len.symm :=
      (List.nodup_iff_injective_get.mp hl_nodup) h0
    exact hne (Fin.ext (congrArg (fun x : Fin l.length => x.val) heq_idx))

lemma le_of_prime_dvd_factorial {p t : ℕ} (hp : p.Prime) (h : p ∣ t.factorial) : p ≤ t := by
  induction t with
  | zero =>
    have := Nat.le_of_dvd Nat.zero_lt_one h
    have := hp.two_le
    omega
  | succ k ih =>
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos k) h1
    · exact le_trans (ih h2) (Nat.le_succ k)

/-- **`lem:binomred(4)` (`arXiv:2510.00892v4`)**: if `R mod p` splits for all primes `p ≤ t`
not dividing `Δ_R = |res(R, R')|`, then `(r_n^t * badFactPart Δ_R t) * C(k α + s, t)` is integral over `ℤ`. -/
theorem denMultiple_genBinom {L : Type*} [Field L] [CharZero L]
    (R : ℤ[X]) (hdeg : 1 ≤ R.natDegree) (_hΔ : polyDiscRes R ≠ 0)
    {α : L} (hα : Polynomial.aeval α R = 0)
    (k s : ℤ) (t : ℕ)
    (hsplit : ∀ p : ℕ, p.Prime → p ≤ t → ¬ p ∣ polyDiscRes R →
      (R.map (Int.castRingHom (ZMod p))).Splits) :
    IsIntegral ℤ
      (((R.leadingCoeff.natAbs ^ t * badFactPart (polyDiscRes R) t : ℕ) : L) *
        genBinom ((k : L) * α + (s : L)) t) := by
  classical
  set rabs : ℕ := R.leadingCoeff.natAbs
  have hR_ne : R ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hrabs_pos : 0 < rabs := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hR_ne)
  -- Trivial denominator multiple D₀ = rabs^t * t!
  set D₀ : ℕ := rabs ^ t * t.factorial
  have hD0_ne : D₀ ≠ 0 := mul_ne_zero (pow_ne_zero t hrabs_pos.ne') (Nat.factorial_ne_zero t)
  have hD0_int : IsIntegral ℤ ((D₀ : L) * genBinom ((k : L) * α + (s : L)) t) := by
    have hfac_ne : (t.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have hα_int : IsIntegral ℤ ((rabs : L) * α) := isIntegral_natAbs_leadingCoeff_mul_root R hdeg hα
    have heq : (D₀ : L) * genBinom ((k : L) * α + (s : L)) t =
        ∏ r ∈ range t, ((k : L) * ((rabs : L) * α) + (rabs : L) * ((s : L) - (r : L))) := by
      unfold genBinom
      rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_div_cancel₀ _ hfac_ne]
      have hpow : (rabs : L) ^ t = ∏ _r ∈ range t, (rabs : L) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => by ring
    rw [heq]
    refine isIntegral_finset_prod (range t) _ fun r _ => ?_
    exact ((isIntegral_int _).mul hα_int).add
      ((isIntegral_nat _).mul ((isIntegral_int _).sub (isIntegral_nat _)))
  -- Strip every good prime p ∈ t!.primeFactors with ¬ (p ∣ polyDiscRes R)
  set S : Finset ℕ := t.factorial.primeFactors.filter (fun p => ¬ p ∣ polyDiscRes R)
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hS_good : ∀ p ∈ S, ∃ m : ℕ, ¬ p ∣ m ∧
      IsIntegral ℤ ((m : L) * genBinom ((k : L) * α + (s : L)) t) := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.1
    have hp_dvd_fac : p ∣ t.factorial := Nat.dvd_of_mem_primeFactors hp_mem.1
    have hp_le : p ≤ t := le_of_prime_dvd_factorial hp_prime hp_dvd_fac
    have hp_ndvd : ¬ p ∣ polyDiscRes R := hp_mem.2
    have hlc_ndvd : ¬ ((p : ℤ) ∣ R.leadingCoeff) :=
      not_dvd_leadingCoeff_of_not_dvd_polyDiscRes hdeg hp_prime hp_ndvd
    obtain ⟨roots0, hev, hsim, hdist⟩ :=
      exists_simple_roots_mod_p R hdeg hp_prime hp_ndvd (hsplit p hp_prime hp_le hp_ndvd)
    exact exists_coprime_mul_genBinom_isIntegral R hdeg hα hp_prime hlc_ndvd roots0 hev hsim hdist k s t
  have hstripped := isIntegral_strip_finset S hS_prime hS_good D₀ hD0_ne hD0_int
  -- Identify D₀ / ∏_{p ∈ S} p^{v_p(D₀)} = rabs^t * badFactPart (polyDiscRes R) t!
  have hprod_eq : ∏ p ∈ S, p ^ padicValNat p D₀ = ∏ p ∈ S, p ^ padicValNat p t.factorial := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.1
    have : Fact p.Prime := ⟨hp_prime⟩
    have hlc_ndvd : ¬ p ∣ rabs := by
      intro hd
      exact not_dvd_leadingCoeff_of_not_dvd_polyDiscRes hdeg hp_prime hp_mem.2 (Int.natCast_dvd.mpr hd)
    have hv_rabs : padicValNat p (rabs ^ t) = 0 := by
      rw [padicValNat_pow_eq p hrabs_pos.ne', padicValNat.eq_zero_of_not_dvd hlc_ndvd, mul_zero]
    rw [show D₀ = rabs ^ t * t.factorial from rfl,
      padicValNat.mul (pow_ne_zero t hrabs_pos.ne') (Nat.factorial_ne_zero t), hv_rabs, zero_add]
  have hfac_split : t.factorial = badFactPart (polyDiscRes R) t * ∏ p ∈ S, p ^ padicValNat p t.factorial := by
    have hfull : t.factorial = ∏ p ∈ t.factorial.primeFactors, p ^ padicValNat p t.factorial :=
      (prod_primeFactors_pow_padicValNat t.factorial (Nat.factorial_ne_zero t)).symm
    conv_lhs => rw [hfull]
    exact (Finset.prod_filter_mul_prod_filter_not t.factorial.primeFactors (· ∣ polyDiscRes R)
      (fun p => p ^ padicValNat p t.factorial)).symm
  have hdiv_eq : D₀ / ∏ p ∈ S, p ^ padicValNat p D₀ = rabs ^ t * badFactPart (polyDiscRes R) t := by
    rw [hprod_eq]
    have hpos : 0 < ∏ p ∈ S, p ^ padicValNat p t.factorial :=
      Finset.prod_pos fun p hp => pow_pos (hS_prime p hp).pos _
    have hmul : D₀ = (rabs ^ t * badFactPart (polyDiscRes R) t) * ∏ p ∈ S, p ^ padicValNat p t.factorial := by
      conv_lhs => dsimp only [D₀]; rw [hfac_split]
      ring
    rw [hmul, Nat.mul_div_cancel _ hpos]
  rwa [hdiv_eq] at hstripped

/-- Extended `lem:binomred(4)` for a possibly non-squarefree / non-primitive multiple `R` of a
squarefree divisor `R₀`: only requires `R mod p` to split for primes `p ≤ t` not dividing `R.leadingCoeff`! -/
theorem denMultiple_genBinom_of_dvd {L : Type*} [Field L] [CharZero L]
    (R R₀ : ℤ[X]) (hdvd : R₀ ∣ R) (hdeg₀ : 1 ≤ R₀.natDegree) (_hΔ₀ : polyDiscRes R₀ ≠ 0)
    (hR_ne : R ≠ 0)
    {α : L} (hα : Polynomial.aeval α R₀ = 0)
    (k s : ℤ) (t : ℕ)
    (hsplit : ∀ p : ℕ, p.Prime → p ≤ t → ¬ p ∣ R.leadingCoeff.natAbs →
      (R.map (Int.castRingHom (ZMod p))).Splits) :
    IsIntegral ℤ
      (((R.leadingCoeff.natAbs ^ t * badFactPart (polyDiscRes R₀) t : ℕ) : L) *
        genBinom ((k : L) * α + (s : L)) t) := by
  classical
  set rabs : ℕ := R.leadingCoeff.natAbs
  set r0abs : ℕ := R₀.leadingCoeff.natAbs
  have hR0_ne : R₀ ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg₀; omega
  have hr0_dvd_r : r0abs ∣ rabs := by
    rcases hdvd with ⟨Q, hQ⟩
    have hlc : R.leadingCoeff = R₀.leadingCoeff * Q.leadingCoeff := by
      rw [hQ, Polynomial.leadingCoeff_mul]
    exact ⟨Q.leadingCoeff.natAbs, by dsimp only [rabs, r0abs]; rw [hlc, Int.natAbs_mul]⟩
  rcases hr0_dvd_r with ⟨c, hc⟩
  have hrabs_pos : 0 < rabs := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hR_ne)
  have hr0_pos : 0 < r0abs := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hR0_ne)
  have hc_pos : 0 < c := by
    by_contra h0; push Not at h0; have : c = 0 := Nat.eq_zero_of_le_zero h0
    rw [this, mul_zero] at hc; omega
  -- Trivial denominator multiple D₀ = r0abs^t * t!
  set D₀ : ℕ := r0abs ^ t * t.factorial
  have hD0_ne : D₀ ≠ 0 := mul_ne_zero (pow_ne_zero t hr0_pos.ne') (Nat.factorial_ne_zero t)
  have hD0_int : IsIntegral ℤ ((D₀ : L) * genBinom ((k : L) * α + (s : L)) t) := by
    have hfac_ne : (t.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have hα_int : IsIntegral ℤ ((r0abs : L) * α) := isIntegral_natAbs_leadingCoeff_mul_root R₀ hdeg₀ hα
    have heq : (D₀ : L) * genBinom ((k : L) * α + (s : L)) t =
        ∏ r ∈ range t, ((k : L) * ((r0abs : L) * α) + (r0abs : L) * ((s : L) - (r : L))) := by
      unfold genBinom
      rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_div_cancel₀ _ hfac_ne]
      have hpow : (r0abs : L) ^ t = ∏ _r ∈ range t, (r0abs : L) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => by ring
    rw [heq]
    refine isIntegral_finset_prod (range t) _ fun r _ => ?_
    exact ((isIntegral_int _).mul hα_int).add
      ((isIntegral_nat _).mul ((isIntegral_int _).sub (isIntegral_nat _)))
  -- Strip every prime p ∈ t!.primeFactors with ¬ (p ∣ polyDiscRes R₀) AND ¬ (p ∣ rabs)
  set S : Finset ℕ := t.factorial.primeFactors.filter (fun p => ¬ p ∣ polyDiscRes R₀ ∧ ¬ p ∣ rabs)
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hS_good : ∀ p ∈ S, ∃ m : ℕ, ¬ p ∣ m ∧
      IsIntegral ℤ ((m : L) * genBinom ((k : L) * α + (s : L)) t) := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.1
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_le : p ≤ t := le_of_prime_dvd_factorial hp_prime (Nat.dvd_of_mem_primeFactors hp_mem.1)
    have hR_split : (R.map (Int.castRingHom (ZMod p))).Splits := hsplit p hp_prime hp_le hp_mem.2.2
    have hR_map_ne : R.map (Int.castRingHom (ZMod p)) ≠ 0 := by
      intro h0
      have hlc0 : (R.map (Int.castRingHom (ZMod p))).coeff R.natDegree = 0 := by rw [h0]; simp
      rw [Polynomial.coeff_map] at hlc0
      exact hp_mem.2.2 (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hlc0))
    have hR0_split : (R₀.map (Int.castRingHom (ZMod p))).Splits :=
      hR_split.of_dvd hR_map_ne (Polynomial.map_dvd (Int.castRingHom (ZMod p)) hdvd)
    have hlc0_ndvd : ¬ ((p : ℤ) ∣ R₀.leadingCoeff) :=
      not_dvd_leadingCoeff_of_not_dvd_polyDiscRes hdeg₀ hp_prime hp_mem.2.1
    obtain ⟨roots0, hev, hsim, hdist⟩ :=
      exists_simple_roots_mod_p R₀ hdeg₀ hp_prime hp_mem.2.1 hR0_split
    exact exists_coprime_mul_genBinom_isIntegral R₀ hdeg₀ hα hp_prime hlc0_ndvd roots0 hev hsim hdist k s t
  have hstripped := isIntegral_strip_finset S hS_prime hS_good D₀ hD0_ne hD0_int
  -- Show (D₀ / ∏_{p ∈ S} p^{v_p(D₀)}) ∣ (rabs^t * badFactPart (polyDiscRes R₀) t)!
  have hprod_pow_dvd : ∀ (T : Finset ℕ), (∀ q ∈ T, q.Prime) →
      (∏ q ∈ T, q ^ padicValNat q D₀) ∣ D₀ := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert q T' hq ih =>
      intro hT
      have hq' : q.Prime := hT q (Finset.mem_insert_self q T')
      have hT' : ∀ r ∈ T', r.Prime := fun r hr => hT r (Finset.mem_insert_of_mem hr)
      rw [Finset.prod_insert hq]
      have hcop : Nat.Coprime (q ^ padicValNat q D₀) (∏ r ∈ T', r ^ padicValNat r D₀) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hqr : q ≠ r := fun e => hq (e ▸ hr)
        exact ((Nat.coprime_primes hq' (hT' r hr)).mpr hqr).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd (ih hT')
  set D₁ : ℕ := D₀ / ∏ p ∈ S, p ^ padicValNat p D₀
  have hD1_dvd : D₁ ∣ rabs ^ t * badFactPart (polyDiscRes R₀) t := by
    have hdvd_D0 : (∏ p ∈ S, p ^ padicValNat p D₀) ∣ D₀ := hprod_pow_dvd S hS_prime
    have hD1_ne : D₁ ≠ 0 := by
      intro h0
      have : D₀ = 0 := by
        rw [← Nat.div_mul_cancel hdvd_D0, show D₀ / ∏ p ∈ S, p ^ padicValNat p D₀ = D₁ from rfl,
          h0, zero_mul]
      exact hD0_ne this
    have hrhs_ne : rabs ^ t * badFactPart (polyDiscRes R₀) t ≠ 0 :=
      mul_ne_zero (pow_ne_zero t hrabs_pos.ne') (badFactPart_pos _ _).ne'
    rw [← Nat.factorization_le_iff_dvd hD1_ne hrhs_ne]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      simp only [Nat.factorization_def _ hp]
      -- Compute padicValNat p D₁ ≤ padicValNat p (rabs^t * badFactPart)
      have hdvd_S : (∏ q ∈ S, q ^ padicValNat q D₀) ∣ D₀ := hdvd_D0
      have hS_ne : (∏ q ∈ S, q ^ padicValNat q D₀) ≠ 0 :=
        (Finset.prod_pos fun q hq => pow_pos (hS_prime q hq).pos _).ne'
      have hv_D1 : padicValNat p D₁ + padicValNat p (∏ q ∈ S, q ^ padicValNat q D₀) = padicValNat p D₀ := by
        rw [← padicValNat.mul hD1_ne hS_ne, Nat.div_mul_cancel hdvd_S]
      by_cases hp_in_S : p ∈ S
      · -- p was completely stripped!
        have hv_S : padicValNat p (∏ q ∈ S, q ^ padicValNat q D₀) ≥ padicValNat p D₀ := by
          have : p ^ padicValNat p D₀ ∣ ∏ q ∈ S, q ^ padicValNat q D₀ :=
            Finset.dvd_prod_of_mem _ hp_in_S
          exact (padicValNat_dvd_iff_le hS_ne).mp this
        omega
      · -- p ∉ S: either ¬ p ∣ t!, or p ∣ polyDiscRes R₀, or p ∣ rabs!
        have hv_D0 : padicValNat p D₀ = t * padicValNat p r0abs + padicValNat p t.factorial := by
          dsimp only [D₀]
          rw [padicValNat.mul (pow_ne_zero t hr0_pos.ne') (Nat.factorial_ne_zero t),
            padicValNat_pow_eq p hr0_pos.ne']
        have hv_rhs : padicValNat p (rabs ^ t * badFactPart (polyDiscRes R₀) t) =
            t * padicValNat p r0abs + t * padicValNat p c + padicValNat p (badFactPart (polyDiscRes R₀) t) := by
          rw [padicValNat.mul (pow_ne_zero t hrabs_pos.ne') (badFactPart_pos _ _).ne',
            padicValNat_pow_eq p hrabs_pos.ne', hc, padicValNat.mul hr0_pos.ne' hc_pos.ne', mul_add]
        rw [hv_rhs]
        by_cases hpfac : p ∣ t.factorial
        · have hp_mem_fac : p ∈ t.factorial.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, hpfac, Nat.factorial_ne_zero t⟩
          by_cases hp_Δ : p ∣ polyDiscRes R₀
          · have hp_bad : p ∈ t.factorial.primeFactors.filter (· ∣ polyDiscRes R₀) :=
              Finset.mem_filter.mpr ⟨hp_mem_fac, hp_Δ⟩
            have hv_bad : padicValNat p t.factorial ≤ padicValNat p (badFactPart (polyDiscRes R₀) t) := by
              exact (padicValNat_dvd_iff_le (badFactPart_pos _ _).ne').mp
                (Finset.dvd_prod_of_mem _ hp_bad)
            omega
          · -- ¬ p ∣ polyDiscRes R₀ and p ∉ S, so p ∣ rabs; since ¬ p ∣ r0abs, p ∣ c!
            have hp_rabs : p ∣ rabs := by
              by_contra hnr
              exact hp_in_S (Finset.mem_filter.mpr ⟨hp_mem_fac, hp_Δ, hnr⟩)
            have hp_nr0 : ¬ p ∣ r0abs := fun hd =>
              not_dvd_leadingCoeff_of_not_dvd_polyDiscRes hdeg₀ hp hp_Δ (Int.natCast_dvd.mpr hd)
            have hp_c : p ∣ c := by
              rw [hc] at hp_rabs
              exact (hp.dvd_mul.mp hp_rabs).resolve_left hp_nr0
            have hvc : 1 ≤ padicValNat p c := one_le_padicValNat_of_dvd hc_pos.ne' hp_c
            have hleg : padicValNat p t.factorial ≤ t := by
              have h := mul_padicValNat_factorial_le p t
              have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
              nlinarith only [h, hp1]
            have htc : t ≤ t * padicValNat p c := Nat.le_mul_of_pos_right t hvc
            omega
        · have hv0 : padicValNat p t.factorial = 0 := padicValNat.eq_zero_of_not_dvd hpfac
          omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rcases hD1_dvd with ⟨q, hq⟩
  rw [hq, Nat.cast_mul, mul_comm (D₁ : L), mul_assoc]
  exact (isIntegral_nat q).mul hstripped

/-! ### Kummer's `choose_dvd_lcmUpto` & `prop:DNMbound` -/

lemma padicValNat_factorial_eq_sum (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∀ m : ℕ, padicValNat p n.factorial =
      (∑ k ∈ Finset.Icc 1 m, n / p ^ k) + padicValNat p (n / p ^ m).factorial := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih, padicValNat_factorial_rec p (n / p ^ m),
      Nat.div_div_eq_div_mul, ← pow_succ]
    simp only [Nat.succ_eq_add_one, zero_add]
    omega

lemma choose_dvd_lcmUpto {N h : ℕ} (hh : h ≤ N) : N.choose h ∣ lcmUpto N := by
  rcases eq_or_ne N 0 with rfl | hN
  · have : h = 0 := by omega
    subst this; simp [lcmUpto_zero]
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
  have hch_ne : N.choose h ≠ 0 := (Nat.choose_pos hh).ne'
  have hlcm_ne : lcmUpto N ≠ 0 := (lcmUpto_pos N).ne'
  rw [← Nat.factorization_le_iff_dvd hch_ne hlcm_ne]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    simp only [Nat.factorization_def _ hp]
    -- Show padicValNat p (N.choose h) ≤ Nat.log p N, hence p^(v_p(C(N, h))) ≤ N
    set L : ℕ := Nat.log p N
    have hN_lt : N < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp.one_lt N
    have hdiv0 : ∀ x : ℕ, x ≤ N → x / p ^ (L + 1) = 0 := fun x hx =>
      Nat.div_eq_of_lt (lt_of_le_of_lt hx hN_lt)
    have hv_eq : ∀ x : ℕ, x ≤ N → padicValNat p x.factorial = ∑ k ∈ Finset.Icc 1 L, x / p ^ k := by
      intro x hx
      have h1 := padicValNat_factorial_eq_sum p x (L + 1)
      rw [hdiv0 x hx, Nat.factorial_zero, Finset.sum_Icc_succ_top (Nat.succ_pos L),
        hdiv0 x hx] at h1
      simpa using h1
    have hch_fac := Nat.choose_mul_factorial_mul_factorial hh
    have hv_ch : padicValNat p (N.choose h) + padicValNat p h.factorial + padicValNat p (N - h).factorial =
        padicValNat p N.factorial := by
      have := congrArg (padicValNat p) hch_fac
      rw [padicValNat.mul (mul_ne_zero hch_ne (Nat.factorial_ne_zero h)) (Nat.factorial_ne_zero (N - h)),
        padicValNat.mul hch_ne (Nat.factorial_ne_zero h)] at this
      exact this
    have hv_le_L : padicValNat p (N.choose h) ≤ L := by
      have hsum_diff : ∑ k ∈ Finset.Icc 1 L, (h / p ^ k + (N - h) / p ^ k) + padicValNat p (N.choose h) =
          ∑ k ∈ Finset.Icc 1 L, N / p ^ k := by
        rw [Finset.sum_add_distrib, ← hv_eq h hh, ← hv_eq (N - h) (Nat.sub_le N h), ← hv_eq N le_rfl]
        omega
      have hterm : ∀ k ∈ Finset.Icc 1 L, N / p ^ k ≤ h / p ^ k + (N - h) / p ^ k + 1 := by
        intro k _
        have hpk : 0 < p ^ k := pow_pos hp.pos k
        have h1 := Nat.div_add_mod h (p ^ k)
        have h2 := Nat.div_add_mod (N - h) (p ^ k)
        have hm1 : h % p ^ k < p ^ k := Nat.mod_lt h hpk
        have hm2 : (N - h) % p ^ k < p ^ k := Nat.mod_lt (N - h) hpk
        have hN_sum : h + (N - h) = N := Nat.add_sub_of_le hh
        have hlt : N < p ^ k * (h / p ^ k + (N - h) / p ^ k + 2) := by
          have : p ^ k * (h / p ^ k + (N - h) / p ^ k + 2) =
              p ^ k * (h / p ^ k) + p ^ k * ((N - h) / p ^ k) + p ^ k + p ^ k := by ring
          omega
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpk).mpr (by simpa [mul_comm] using hlt))
      have hsum_le := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul,
        mul_one] at hsum_le
      omega
    have hpow_le : p ^ padicValNat p (N.choose h) ≤ N :=
      le_trans (Nat.pow_le_pow_right hp.pos hv_le_L) (Nat.pow_log_le_self p hN)
    have hpow_dvd : p ^ padicValNat p (N.choose h) ∣ lcmUpto N :=
      dvd_lcmUpto (pow_pos hp.pos _) hpow_le
    exact (padicValNat_dvd_iff_le hlcm_ne).mp hpow_dvd
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma badFactPart_mul_dvd (Δ : ℕ) {N h : ℕ} (hh : h ≤ N) :
    badFactPart Δ (N - h) * badFactPart Δ h ∣ badFactPart Δ N := by
  have h1_ne : badFactPart Δ (N - h) * badFactPart Δ h ≠ 0 :=
    mul_ne_zero (badFactPart_pos _ _).ne' (badFactPart_pos _ _).ne'
  have h2_ne : badFactPart Δ N ≠ 0 := (badFactPart_pos _ _).ne'
  rw [← Nat.factorization_le_iff_dvd h1_ne h2_ne]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    simp only [Nat.factorization_def _ hp]
    rw [padicValNat.mul (badFactPart_pos _ _).ne' (badFactPart_pos _ _).ne']
    have hv_bad : ∀ t : ℕ, padicValNat p (badFactPart Δ t) =
        if p ∣ Δ then padicValNat p t.factorial else 0 := by
      intro t
      unfold badFactPart
      have hprod_ne : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
          (∏ q ∈ s, q ^ padicValNat q t.factorial) ≠ 0 := fun s hs =>
        (Finset.prod_pos fun q hq => pow_pos (hs q hq).pos _).ne'
      have hv_prod : ∀ (s : Finset ℕ), (∀ q ∈ s, q.Prime) →
          padicValNat p (∏ q ∈ s, q ^ padicValNat q t.factorial) =
            if p ∈ s then padicValNat p t.factorial else 0 := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert q s' hq ih =>
          intro hs
          have hq' : q.Prime := hs q (Finset.mem_insert_self q s')
          have hs' : ∀ r ∈ s', r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
          rw [Finset.prod_insert hq, padicValNat.mul (pow_ne_zero _ hq'.ne_zero) (hprod_ne s' hs'),
            padicValNat_pow_eq p hq'.ne_zero, ih hs']
          by_cases hpq : p = q
          · subst hpq
            simp [hq]
          · have hnd : ¬ p ∣ q := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq').mp hd)
            simp [hpq, padicValNat.eq_zero_of_not_dvd hnd]
      rw [hv_prod _ (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)]
      by_cases hpΔ : p ∣ Δ
      · by_cases hpf : p ∣ t.factorial
        · simp [hpΔ, hp, hpf, Nat.factorial_ne_zero]
        · simp [hpΔ, hpf, padicValNat.eq_zero_of_not_dvd hpf]
      · simp [hpΔ]
    rw [hv_bad (N - h), hv_bad h, hv_bad N]
    split_ifs with hpΔ
    · have hfac_dvd : (N - h).factorial * h.factorial ∣ N.factorial :=
        ⟨N.choose h, by linarith [Nat.choose_mul_factorial_mul_factorial hh]⟩
      exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero N)).mp
        (dvd_trans (by rw [pow_add]; exact mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd) hfac_dvd)
    · simp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **`prop:DNMbound` (`arXiv:2510.00892v4`)**: uniform integer denominator multiple
`D = (lcmUpto N)^(2M-1) * r_n^(6MN + 3M + N) * (badFactPart Δ₀ N)^(4M) * badFactPart Δ₀ σ`
clearing `Ω_{M,N}(α) * N!^(2M+1) / σ!`. -/
theorem denMultiple_Omega_gSigma {L : Type*} [Field L] [CharZero L]
    (R R₀ : ℤ[X]) (hdvd : R₀ ∣ R) (hdeg₀ : 1 ≤ R₀.natDegree) (hΔ₀ : polyDiscRes R₀ ≠ 0)
    (hR_ne : R ≠ 0)
    {α : L} (hα : Polynomial.aeval α R₀ = 0) (hirr : ∀ q : ℚ, (q : L) ≠ α)
    (M N : ℕ) (hM : 1 ≤ M)
    (hsplit : ∀ p : ℕ, p.Prime → p ≤ sigma M N → ¬ p ∣ R.leadingCoeff.natAbs →
      (R.map (Int.castRingHom (ZMod p))).Splits) :
    let D : ℕ := (lcmUpto N) ^ (2 * M - 1) *
      R.leadingCoeff.natAbs ^ (6 * M * N + 3 * M + N) *
      (badFactPart (polyDiscRes R₀) N) ^ (4 * M) *
      badFactPart (polyDiscRes R₀) (sigma M N)
    IsIntegral ℤ
      ((D : L) * (Omega M N α * ((N.factorial : L) ^ (2 * M + 1) / ((sigma M N).factorial : L)))) := by
  intro D
  rw [← lagrange_pade_sum M N hirr, Finset.mul_sum]
  refine isIntegral_finset_sum Finset.univ _ fun p _ => ?_
  set rabs : ℕ := R.leadingCoeff.natAbs
  set Δ₀ : ℕ := polyDiscRes R₀
  set B_N : ℕ := badFactPart Δ₀ N
  set B_σ : ℕ := badFactPart Δ₀ (sigma M N)
  set i : ℕ := p.1.val
  set h : ℕ := p.2.val
  set lo : ℕ := min i (2 * M - i)
  set hi : ℕ := max i (2 * M - i)
  have hi_le : i ≤ 2 * M := Nat.lt_succ_iff.mp p.1.isLt
  have hh_le : h ≤ N := Nat.lt_succ_iff.mp p.2.isLt
  have hN_le_σ : N ≤ sigma M N := by unfold sigma; nlinarith only [hM]
  have hsplit_t : ∀ t : ℕ, t ≤ sigma M N →
      ∀ q : ℕ, q.Prime → q ≤ t → ¬ q ∣ rabs → (R.map (Int.castRingHom (ZMod q))).Splits :=
    fun t ht q hq hqt hnd => hsplit q hq (le_trans hqt ht) hnd
  have hgb : ∀ (k s : ℤ) (t : ℕ), t ≤ sigma M N →
      IsIntegral ℤ (((rabs ^ t * badFactPart Δ₀ t : ℕ) : L) * genBinom ((k : L) * α + (s : L)) t) :=
    fun k s t ht => denMultiple_genBinom_of_dvd R R₀ hdvd hdeg₀ hΔ₀ hR_ne hα k s t (hsplit_t t ht)
  -- Integrality of (rabs * α) (via R₀ ∣ R ⇒ r0abs ∣ rabs)
  have hα_int : IsIntegral ℤ ((rabs : L) * α) := by
    have hr0_dvd : R₀.leadingCoeff.natAbs ∣ rabs := by
      rcases hdvd with ⟨Q, hQ⟩
      exact ⟨Q.leadingCoeff.natAbs, by dsimp only [rabs]; rw [hQ, Polynomial.leadingCoeff_mul, Int.natAbs_mul]⟩
    rcases hr0_dvd with ⟨c, hc⟩
    rw [hc, Nat.cast_mul, mul_comm (R₀.leadingCoeff.natAbs : L), mul_assoc]
    exact (isIntegral_nat c).mul (isIntegral_natAbs_leadingCoeff_mul_root R₀ hdeg₀ hα)
  -- 1. Integrality of matched pair: rabs^N * B_N * C(d α + N, N - h) * C(-d α + N, h)
  have hpair : ∀ (d : ℤ),
      IsIntegral ℤ (((rabs ^ N * B_N : ℕ) : L) *
        (genBinom ((d : L) * α + (N : L)) (N - h) * genBinom (-(d : L) * α + (N : L)) h)) := by
    intro d
    obtain ⟨q, hq⟩ := badFactPart_mul_dvd Δ₀ hh_le
    have h1 := hgb d (N : ℤ) (N - h) (le_trans (Nat.sub_le N h) hN_le_σ)
    have h2 := hgb (-d) (N : ℤ) h (le_trans hh_le hN_le_σ)
    simp only [Int.cast_natCast, Int.cast_neg] at h1 h2
    have hprod := h1.mul h2
    have hmul_eq : ((rabs ^ N * B_N : ℕ) : L) *
        (genBinom ((d : L) * α + (N : L)) (N - h) * genBinom (-(d : L) * α + (N : L)) h) =
        (q : L) * ((((rabs ^ (N - h) * badFactPart Δ₀ (N - h) : ℕ) : L) *
            genBinom ((d : L) * α + (N : L)) (N - h)) *
          (((rabs ^ h * badFactPart Δ₀ h : ℕ) : L) *
            genBinom (-(d : L) * α + (N : L)) h)) := by
      have hN_eq : (N - h) + h = N := Nat.sub_add_cancel hh_le
      have hrN : (rabs : L) ^ N = (rabs : L) ^ (N - h) * (rabs : L) ^ h := by
        rw [← pow_add, hN_eq]
      dsimp only [B_N]
      rw [hq]
      push_cast
      rw [hrN]
      ring
    rw [hmul_eq]
    exact (isIntegral_nat q).mul hprod
  -- 2. Integrality of single omegaK: rabs^(2N+1) * B_N^2 * omegaK k N α
  have homega : ∀ k : ℕ,
      IsIntegral ℤ (((rabs ^ (2 * N + 1) * B_N ^ 2 : ℕ) : L) * omegaK k N α) := by
    intro k
    have h1 := hgb (k : ℤ) (N : ℤ) N hN_le_σ
    have h2 := hgb (-(k : ℤ)) (N : ℤ) N hN_le_σ
    have h3 : IsIntegral ℤ ((rabs : L) * ((k : L) * α)) := by
      rw [show (rabs : L) * ((k : L) * α) = (k : L) * ((rabs : L) * α) by ring]
      exact (isIntegral_nat _).mul hα_int
    have heq : ((rabs ^ (2 * N + 1) * B_N ^ 2 : ℕ) : L) * omegaK k N α =
        (((rabs ^ N * B_N : ℕ) : L) * genBinom (((k : ℤ) : L) * α + ((N : ℤ) : L)) N) *
        ((rabs : L) * ((k : L) * α)) *
        (((rabs ^ N * B_N : ℕ) : L) * genBinom (((-(k : ℤ) : ℤ) : L) * α + ((N : ℤ) : L)) N) := by
      unfold omegaK
      push_cast
      rw [show 2 * N + 1 = N + N + 1 by omega, pow_add, pow_add, pow_one, sq]
      ring
    rw [heq]
    exact (h1.mul h3).mul h2
  -- 3. Integrality of (rabs^σ * B_σ) * genBinom (nodeVal p) σ
  have hlast : IsIntegral ℤ (((rabs ^ sigma M N * B_σ : ℕ) : L) *
      genBinom (nodeVal M N α p) (sigma M N)) := by
    have h := hgb (i : ℤ) (h : ℤ) (sigma M N) le_rfl
    simpa [nodeVal, i, h] using h
  -- 4. Combine with Omega_mul_lagrangeCoeff_eq and choose_dvd_lcmUpto!
  obtain ⟨ε, _, hOm_eq⟩ := Omega_mul_lagrangeCoeff_eq M N hM hirr p
  obtain ⟨c_lcm, hc_lcm⟩ := choose_dvd_lcmUpto hh_le
  have hch_ne : (N.choose h : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hh_le).ne'
  -- Express (D : L) * (Ω * c_p * genBinom_σ) as product of integral pieces!
  have hcard1 : (Finset.Icc 1 i).card = i := by rw [Nat.card_Icc]; omega
  have hcard2 : (Finset.Icc 1 (2 * M - i)).card = 2 * M - i := by rw [Nat.card_Icc]; omega
  have hcard3 : (Finset.Icc (lo + 1) M).card = M - lo := by
    rw [Nat.card_Icc]; simp only [lo]; omega
  have hcard4 : (Finset.Icc (hi + 1) (2 * M)).card = 2 * M - hi := by
    rw [Nat.card_Icc]; simp only [hi]; omega
  have hlo_hi : lo + hi = 2 * M := by simp only [lo, hi]; omega
  have hM_leftover : (M - lo) + (2 * M - hi) = M := by simp only [lo, hi]; omega
  set P1 : L := ∏ k ∈ Finset.Icc 1 i,
    genBinom ((k : L) * α + (N : L)) (N - h) * genBinom (-(k : L) * α + (N : L)) h
  set P2 : L := ∏ k ∈ Finset.Icc 1 (2 * M - i),
    genBinom (-(k : L) * α + (N : L)) (N - h) * genBinom ((k : L) * α + (N : L)) h
  set Q1 : L := ∏ k ∈ Finset.Icc (lo + 1) M, omegaK k N α
  set Q2 : L := ∏ k ∈ Finset.Icc (hi + 1) (2 * M), omegaK k N α
  have hP1 : IsIntegral ℤ (∏ k ∈ Finset.Icc 1 i,
      (((rabs ^ N * B_N : ℕ) : L) *
        (genBinom ((k : L) * α + (N : L)) (N - h) * genBinom (-(k : L) * α + (N : L)) h))) :=
    isIntegral_finset_prod _ _ fun k _ => by simpa using hpair (k : ℤ)
  have hP2 : IsIntegral ℤ (∏ k ∈ Finset.Icc 1 (2 * M - i),
      (((rabs ^ N * B_N : ℕ) : L) *
        (genBinom (-(k : L) * α + (N : L)) (N - h) * genBinom ((k : L) * α + (N : L)) h))) :=
    isIntegral_finset_prod _ _ fun k _ => by
      have h' := hpair (-(k : ℤ))
      simpa only [Int.cast_neg, Int.cast_natCast, neg_neg] using h'
  have hQ1 : IsIntegral ℤ (∏ k ∈ Finset.Icc (lo + 1) M,
      (((rabs ^ (2 * N + 1) * B_N ^ 2 : ℕ) : L) * omegaK k N α)) :=
    isIntegral_finset_prod _ _ fun k _ => homega k
  have hQ2 : IsIntegral ℤ (∏ k ∈ Finset.Icc (hi + 1) (2 * M),
      (((rabs ^ (2 * N + 1) * B_N ^ 2 : ℕ) : L) * omegaK k N α)) :=
    isIntegral_finset_prod _ _ fun k _ => homega k
  have htotal : IsIntegral ℤ
      ((ε : L) * (c_lcm : L) ^ (2 * M - 1) *
        ((∏ k ∈ Finset.Icc 1 i, (((rabs ^ N * B_N : ℕ) : L) *
            (genBinom ((k : L) * α + (N : L)) (N - h) * genBinom (-(k : L) * α + (N : L)) h))) *
         (∏ k ∈ Finset.Icc 1 (2 * M - i), (((rabs ^ N * B_N : ℕ) : L) *
            (genBinom (-(k : L) * α + (N : L)) (N - h) * genBinom ((k : L) * α + (N : L)) h))) *
         (∏ k ∈ Finset.Icc (lo + 1) M, (((rabs ^ (2 * N + 1) * B_N ^ 2 : ℕ) : L) * omegaK k N α)) *
         (∏ k ∈ Finset.Icc (hi + 1) (2 * M), (((rabs ^ (2 * N + 1) * B_N ^ 2 : ℕ) : L) * omegaK k N α)) *
         (((rabs ^ sigma M N * B_σ : ℕ) : L) * genBinom (nodeVal M N α p) (sigma M N)))) :=
    (((isIntegral_int _).mul ((isIntegral_nat _).pow _)).mul ((((hP1.mul hP2).mul hQ1).mul hQ2).mul hlast))
  -- Show this exact integral product equals (D : L) * ((Ω * c_p) * genBinom_σ)!
  have heq_main :
      (D : L) * ((Omega M N α * lagrangeCoeff M N α p) * genBinom (nodeVal M N α p) (sigma M N)) =
      (ε : L) * (c_lcm : L) ^ (2 * M - 1) *
        ((∏ k ∈ Finset.Icc 1 i, (((rabs ^ N * B_N : ℕ) : L) *
            (genBinom ((k : L) * α + (N : L)) (N - h) * genBinom (-(k : L) * α + (N : L)) h))) *
         (∏ k ∈ Finset.Icc 1 (2 * M - i), (((rabs ^ N * B_N : ℕ) : L) *
            (genBinom (-(k : L) * α + (N : L)) (N - h) * genBinom ((k : L) * α + (N : L)) h))) *
         (∏ k ∈ Finset.Icc (lo + 1) M, (((rabs ^ (2 * N + 1) * B_N ^ 2 : ℕ) : L) * omegaK k N α)) *
         (∏ k ∈ Finset.Icc (hi + 1) (2 * M), (((rabs ^ (2 * N + 1) * B_N ^ 2 : ℕ) : L) * omegaK k N α)) *
         (((rabs ^ sigma M N * B_σ : ℕ) : L) * genBinom (nodeVal M N α p) (sigma M N))) := by
    have hfacP1 : (∏ k ∈ Finset.Icc 1 i, (((rabs ^ N * B_N : ℕ) : L) *
        (genBinom ((k : L) * α + (N : L)) (N - h) * genBinom (-(k : L) * α + (N : L)) h))) =
        ((rabs ^ N * B_N : ℕ) : L) ^ i * P1 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard1]
    have hfacP2 : (∏ k ∈ Finset.Icc 1 (2 * M - i), (((rabs ^ N * B_N : ℕ) : L) *
        (genBinom (-(k : L) * α + (N : L)) (N - h) * genBinom ((k : L) * α + (N : L)) h))) =
        ((rabs ^ N * B_N : ℕ) : L) ^ (2 * M - i) * P2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard2]
    have hfacQ1 : (∏ k ∈ Finset.Icc (lo + 1) M, (((rabs ^ (2 * N + 1) * B_N ^ 2 : ℕ) : L) * omegaK k N α)) =
        ((rabs ^ (2 * N + 1) * B_N ^ 2 : ℕ) : L) ^ (M - lo) * Q1 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard3]
    have hfacQ2 : (∏ k ∈ Finset.Icc (hi + 1) (2 * M), (((rabs ^ (2 * N + 1) * B_N ^ 2 : ℕ) : L) * omegaK k N α)) =
        ((rabs ^ (2 * N + 1) * B_N ^ 2 : ℕ) : L) ^ (2 * M - hi) * Q2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard4]
    rw [hfacP1, hfacP2, hfacQ1, hfacQ2]
    have hpow_r :
        ((rabs : L) ^ N) ^ i * ((rabs : L) ^ N) ^ (2 * M - i) *
        ((rabs : L) ^ (2 * N + 1)) ^ (M - lo) * ((rabs : L) ^ (2 * N + 1)) ^ (2 * M - hi) *
        (rabs : L) ^ sigma M N = (rabs : L) ^ (6 * M * N + 3 * M + N) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      have h1 : N * i + N * (2 * M - i) = 2 * M * N := by
        rw [← mul_add, Nat.add_sub_of_le hi_le]; ring
      have h2 : (2 * N + 1) * (M - lo) + (2 * N + 1) * (2 * M - hi) = (2 * N + 1) * M := by
        rw [← mul_add, hM_leftover]
      calc N * i + N * (2 * M - i) + (2 * N + 1) * (M - lo) + (2 * N + 1) * (2 * M - hi) + sigma M N
          = (N * i + N * (2 * M - i)) + ((2 * N + 1) * (M - lo) + (2 * N + 1) * (2 * M - hi)) +
              ((2 * M + 1) * N + 2 * M) := by unfold sigma; ring
        _ = 2 * M * N + (2 * N + 1) * M + ((2 * M + 1) * N + 2 * M) := by rw [h1, h2]
        _ = 6 * M * N + 3 * M + N := by ring
    have hpow_B :
        (B_N : L) ^ i * (B_N : L) ^ (2 * M - i) *
        ((B_N : L) ^ 2) ^ (M - lo) * ((B_N : L) ^ 2) ^ (2 * M - hi) = (B_N : L) ^ (4 * M) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      omega
    have hD_cast : (D : L) =
        ((N.choose h : L) ^ (2 * M - 1) * (c_lcm : L) ^ (2 * M - 1)) *
        (rabs : L) ^ (6 * M * N + 3 * M + N) * (B_N : L) ^ (4 * M) * (B_σ : L) := by
      dsimp only [D]
      rw [hc_lcm]
      push_cast
      rw [mul_pow]
    have hOm_eq' : (N.choose h : L) ^ (2 * M - 1) * (Omega M N α * lagrangeCoeff M N α p) =
        (ε : L) * P1 * P2 * Q1 * Q2 := hOm_eq
    rw [hD_cast]
    calc ((N.choose h : L) ^ (2 * M - 1) * (c_lcm : L) ^ (2 * M - 1)) *
          (rabs : L) ^ (6 * M * N + 3 * M + N) * (B_N : L) ^ (4 * M) * (B_σ : L) *
          ((Omega M N α * lagrangeCoeff M N α p) * genBinom (nodeVal M N α p) (sigma M N))
        = (c_lcm : L) ^ (2 * M - 1) * (rabs : L) ^ (6 * M * N + 3 * M + N) * (B_N : L) ^ (4 * M) *
          ((N.choose h : L) ^ (2 * M - 1) * (Omega M N α * lagrangeCoeff M N α p)) *
          ((B_σ : L) * genBinom (nodeVal M N α p) (sigma M N)) := by ring
      _ = (c_lcm : L) ^ (2 * M - 1) * (rabs : L) ^ (6 * M * N + 3 * M + N) * (B_N : L) ^ (4 * M) *
          ((ε : L) * P1 * P2 * Q1 * Q2) *
          ((B_σ : L) * genBinom (nodeVal M N α p) (sigma M N)) := by rw [hOm_eq']
      _ = _ := by
          rw [← hpow_r, ← hpow_B]
          push_cast
          simp only [mul_pow]
          ring
  rw [heq_main]
  exact htotal

end EffectivePCurvature
end
