module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.Norm.Transitivity
public import EffectivePCurvature.AnalyticBounds
public import EffectivePCurvature.PadicBinomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective Version of Kronecker's Theorem (`arXiv:2510.00892v4`, Theorem 1 & `prop:Qb`)

Proves:
1. `effective_kronecker_of_lcm_bound`: exact Theorem 1 of Fürnsinn–Pannier (`arXiv:2510.00892v4`)
   for any `C₀ ≥ 2.826` satisfying `lcm(1, ..., N) ≤ C₀^N` (including Rosser–Schoenfeld `C₀ = 2.826`).
2. `effective_kronecker_unconditional`: 100% unconditional Effective Kronecker with `C₀ = 18`
   using pure Mathlib's Chebyshev `psi_le`.
3. `kronecker_splitting_theorem`: classical Kronecker splitting theorem as an unconditional corollary.
4. `splits_rat_roots_imp_rat_coeffs`: `prop:Qb` of `arXiv:2510.00892v4` (Vieta rationality).
-/

@[expose] public section

noncomputable section
namespace EffectivePCurvature

open Polynomial Finset

/-- Parameter `M = ⌈C₀ * |r_n|^3 * δ(Δ₀)^3⌉` of `arXiv:2510.00892v4` Theorem 1. -/
def kroneckerM (C₀ : ℝ) (rn Δ₀ : ℕ) : ℕ :=
  Nat.ceil (C₀ * (rn : ℝ) ^ 3 * (deltaRad Δ₀) ^ 3)

/-- Parameter `N = ⌈6.076 * B * M⌉` of `arXiv:2510.00892v4` Theorem 1. -/
def kroneckerN (C₀ B : ℝ) (rn Δ₀ : ℕ) : ℕ :=
  Nat.ceil (6.076 * B * (kroneckerM C₀ rn Δ₀ : ℝ))

/-- Effective prime bound `σ = (2M + 1) N + 2M` of `arXiv:2510.00892v4` Theorem 1. -/
def kroneckerSigma (C₀ B : ℝ) (rn Δ₀ : ℕ) : ℕ :=
  sigma (kroneckerM C₀ rn Δ₀) (kroneckerN C₀ B rn Δ₀)

/-! ### Part 1: Forward Direction (`ℚ`-Splitting Implies `𝔽_p`-Splitting for `p ∤ r_n`) -/

lemma splits_multiset_prod {K : Type*} [Field K] {s : Multiset K[X]}
    (hs : ∀ f ∈ s, f.Splits) : s.prod.Splits := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons f t ih =>
    rw [Multiset.prod_cons]
    exact (hs f (Multiset.mem_cons_self f t)).mul (ih fun g hg => hs g (Multiset.mem_cons_of_mem hg))

lemma isPrimitive_linear_rat (q : ℚ) :
    (Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num).IsPrimitive := by
  intro r hr
  rcases hr with ⟨g, hg⟩
  set f : ℤ[X] := Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num
  change f = Polynomial.C r * g at hg
  have h1 : f.coeff 1 = (q.den : ℤ) := by
    dsimp only [f]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have h0 : f.coeff 0 = -q.num := by
    dsimp only [f]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have hdvd_den : r ∣ (q.den : ℤ) := ⟨g.coeff 1, by
    have := congrArg (fun p : ℤ[X] => p.coeff 1) hg
    rw [h1, Polynomial.coeff_C_mul] at this
    exact this⟩
  have hdvd_num : r ∣ q.num := dvd_neg.mp ⟨g.coeff 0, by
    have := congrArg (fun p : ℤ[X] => p.coeff 0) hg
    rw [h0, Polynomial.coeff_C_mul] at this
    exact this⟩
  have hnat_den : r.natAbs ∣ q.den := by simpa using Int.natAbs_dvd_natAbs.mpr hdvd_den
  have hnat_num : r.natAbs ∣ q.num.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd_num
  have h1_abs : r.natAbs = 1 :=
    Nat.eq_one_of_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd hnat_num hnat_den)
  exact Int.isUnit_iff_natAbs_eq.mpr h1_abs

/-- If `R ∈ ℤ[X]` splits over `ℚ`, then `R mod p` splits in `𝔽_p[X]` for every prime `p ∤ |r_n|`. -/
theorem splits_map_zmod_of_splits_rat (R : ℤ[X])
    (hsplit : (R.map (Int.castRingHom ℚ)).Splits)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ R.leadingCoeff.natAbs) :
    (R.map (Int.castRingHom (ZMod p))).Splits := by
  have : Fact p.Prime := ⟨hp⟩
  have hR_ne : R ≠ 0 := by
    intro h0; subst h0; exact hndvd (by simp)
  set RQ : ℚ[X] := R.map (Int.castRingHom ℚ)
  have hRQ_lc : RQ.leadingCoeff = (R.leadingCoeff : ℚ) := by
    rw [Polynomial.leadingCoeff_map_of_injective (Int.cast_injective (α := ℚ))]
    rfl
  set P : ℤ[X] := (RQ.roots.map (fun q : ℚ => Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num)).prod
  set D : ℕ := (RQ.roots.map Rat.den).prod
  have hD_pos : 0 < D := by
    dsimp only [D]
    refine Multiset.prod_pos fun d hd => ?_
    rcases Multiset.mem_map.mp hd with ⟨q, _, rfl⟩
    exact q.pos
  have hP_prim : P.IsPrimitive := by
    dsimp only [P]
    clear hD_pos D
    induction RQ.roots using Multiset.induction_on with
    | empty => simp
    | @cons q t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (isPrimitive_linear_rat q).mul ih
  have hP_map : P.map (Int.castRingHom ℚ) =
      Polynomial.C (D : ℚ) * (RQ.roots.map (fun q : ℚ => Polynomial.X - Polynomial.C q)).prod := by
    dsimp only [P, D]
    induction RQ.roots using Multiset.induction_on with
    | empty => simp
    | @cons q t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, ih,
        Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
      have hlin : (Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num).map (Int.castRingHom ℚ) =
          Polynomial.C (q.den : ℚ) * (Polynomial.X - Polynomial.C q) := by
        rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
        simp only [eq_intCast, Int.cast_natCast]
        rw [mul_sub, ← map_mul]
        congr 2
        rw [mul_comm]
        exact (Rat.mul_den_eq_num q).symm
      rw [hlin, Nat.cast_mul, map_mul]
      ring
  have hrel_Q : (Polynomial.C (D : ℤ) * R).map (Int.castRingHom ℚ) =
      (Polynomial.C R.leadingCoeff * P).map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C, hP_map]
    simp only [eq_intCast, Int.cast_natCast]
    have hfac := hsplit.eq_prod_roots
    rw [hRQ_lc] at hfac
    conv_lhs => rw [show R.map (Int.castRingHom ℚ) = RQ from rfl, hfac]
    ring
  have hrel_Z : Polynomial.C (D : ℤ) * R = Polynomial.C R.leadingCoeff * P :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hrel_Q
  -- Compare content of both sides: D * R.content = |R.leadingCoeff|
  have hcont := congrArg Polynomial.content hrel_Z
  rw [Polynomial.content_C_mul, Polynomial.content_C_mul,
    Polynomial.isPrimitive_iff_content_eq_one.mp hP_prim, mul_one] at hcont
  have hD_dvd_lc : (D : ℤ) ∣ R.leadingCoeff := by
    have hdvd_norm : normalize (D : ℤ) ∣ normalize R.leadingCoeff := ⟨R.content, hcont.symm⟩
    exact normalize_dvd_iff.mp (dvd_normalize_iff.mp hdvd_norm)
  rcases hD_dvd_lc with ⟨c, hc⟩
  have hR_eq : R = Polynomial.C c * P := by
    have hC_ne : (Polynomial.C (D : ℤ) : ℤ[X]) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (by exact_mod_cast hD_pos.ne')
    apply mul_left_cancel₀ hC_ne
    rw [hrel_Z, hc, map_mul, mul_assoc]
  -- Reduce R = C c * P modulo p: every factor has degree ≤ 1, hence splits!
  rw [hR_eq, Polynomial.map_mul, Polynomial.map_C]
  refine Polynomial.Splits.mul (Polynomial.Splits.C _) ?_
  dsimp only [P]
  rw [Polynomial.map_multiset_prod]
  refine splits_multiset_prod fun f hf => ?_
  rcases Multiset.mem_map.mp hf with ⟨g, hg, rfl⟩
  rcases Multiset.mem_map.mp hg with ⟨q, _, rfl⟩
  refine Polynomial.Splits.of_natDegree_le_one ?_
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
  refine le_trans Polynomial.natDegree_mul_le ?_
  simp

/-! ### Part 2: Non-Rational Root Existence & Integrality of Norm -/

lemma exists_nonrat_root_of_not_splits_rat (R : ℤ[X]) (hR : R ≠ 0)
    (hns : ¬ (R.map (Int.castRingHom ℚ)).Splits) :
    ∃ α : (R.map (Int.castRingHom ℚ)).SplittingField,
      Polynomial.aeval α R = 0 ∧ ∀ q : ℚ, (q : (R.map (Int.castRingHom ℚ)).SplittingField) ≠ α := by
  set RQ : ℚ[X] := R.map (Int.castRingHom ℚ)
  let L := RQ.SplittingField
  have hRQ_ne : RQ ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℚ))).mpr hR
  have hsplitL : (RQ.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits RQ
  by_contra hall
  push Not at hall
  have hroots_rat : ∀ r ∈ (RQ.map (algebraMap ℚ L)).roots, ∃ q : ℚ, (q : L) = r := by
    intro r hr
    have hmap_ne : RQ.map (algebraMap ℚ L) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr hRQ_ne
    have hev : (RQ.map (algebraMap ℚ L)).eval r = 0 := (Polynomial.mem_roots hmap_ne).mp hr
    have haev : Polynomial.aeval r R = 0 := by
      have hcomp : ((algebraMap ℚ L).comp (Int.castRingHom ℚ)) = algebraMap ℤ L := by
        ext; simp
      rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval_map, ← Polynomial.map_map]
      exact hev
    exact hall r haev
  -- Lift the multiset of roots back to ℚ[X], contradicting ¬ RQ.Splits!
  have hlift : ∀ s : Multiset L, (∀ r ∈ s, ∃ q : ℚ, (q : L) = r) →
      ∃ t : Multiset ℚ, t.map (algebraMap ℚ L) = s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | @cons r s' ih =>
      intro hs
      obtain ⟨q, hq⟩ := hs r (Multiset.mem_cons_self r s')
      obtain ⟨t', ht'⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      refine ⟨q ::ₘ t', ?_⟩
      rw [Multiset.map_cons, ht']
      congr 1
  obtain ⟨t, ht⟩ := hlift (RQ.map (algebraMap ℚ L)).roots hroots_rat
  have hfacL := hsplitL.eq_prod_roots
  have hlcL : (RQ.map (algebraMap ℚ L)).leadingCoeff = algebraMap ℚ L RQ.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ L).injective RQ
  have hmap_eq : RQ.map (algebraMap ℚ L) =
      (Polynomial.C RQ.leadingCoeff * (t.map (fun q : ℚ => Polynomial.X - Polynomial.C q)).prod).map
        (algebraMap ℚ L) := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    rw [hfacL, hlcL, ← ht, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun q _ => ?_
    simp
  have hRQ_eq : RQ = Polynomial.C RQ.leadingCoeff * (t.map (fun q : ℚ => Polynomial.X - Polynomial.C q)).prod :=
    Polynomial.map_injective (algebraMap ℚ L) (algebraMap ℚ L).injective hmap_eq
  apply hns
  rw [hRQ_eq]
  refine Polynomial.Splits.mul (Polynomial.Splits.C _) (splits_multiset_prod fun f hf => ?_)
  rcases Multiset.mem_map.mp hf with ⟨q, _, rfl⟩
  exact Polynomial.Splits.X_sub_C q

lemma isIntegral_rat_imp_int {q : ℚ} (hq : IsIntegral ℤ q) : ∃ m : ℤ, (m : ℚ) = q := by
  rcases hq with ⟨P, hP_mon, hP_ev⟩
  have hden1 : q.den = 1 := by
    by_contra hne
    have hdeg_pos : 1 ≤ P.natDegree := by
      by_contra h0; push Not at h0
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_mon (by omega)
      rw [hP1, Polynomial.eval₂_one] at hP_ev
      exact one_ne_zero hP_ev
    have hsum : (q.num : ℤ) ^ P.natDegree +
        ∑ k ∈ range P.natDegree, P.coeff k * q.num ^ k * (q.den : ℤ) ^ (P.natDegree - k) = 0 := by
      have hqm : (q.den : ℚ) * q = (q.num : ℚ) := by
        rw [mul_comm]; exact Rat.mul_den_eq_num q
      have hQ : ((q.num : ℚ) ^ P.natDegree +
          ∑ k ∈ range P.natDegree, (P.coeff k : ℚ) * (q.num : ℚ) ^ k *
            (q.den : ℚ) ^ (P.natDegree - k)) = 0 := by
        have hmul : (q.den : ℚ) ^ P.natDegree * Polynomial.eval₂ (algebraMap ℤ ℚ) q P = 0 := by
          rw [hP_ev, mul_zero]
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_mon.coeff_natDegree,
          map_one, one_mul, mul_add, Finset.mul_sum] at hmul
        have htop : (q.den : ℚ) ^ P.natDegree * q ^ P.natDegree = (q.num : ℚ) ^ P.natDegree := by
          rw [← mul_pow, hqm]
        have hrest : ∀ k ∈ range P.natDegree,
            (q.den : ℚ) ^ P.natDegree * (algebraMap ℤ ℚ (P.coeff k) * q ^ k) =
              (P.coeff k : ℚ) * (q.num : ℚ) ^ k * (q.den : ℚ) ^ (P.natDegree - k) := by
          intro k hk
          have hk_le : k ≤ P.natDegree := (Finset.mem_range.mp hk).le
          have hsplit : (q.den : ℚ) ^ P.natDegree = (q.den : ℚ) ^ k * (q.den : ℚ) ^ (P.natDegree - k) := by
            rw [← pow_add, Nat.add_sub_of_le hk_le]
          rw [hsplit, eq_intCast]
          have hqk : (q.den : ℚ) ^ k * q ^ k = (q.num : ℚ) ^ k := by
            rw [← mul_pow, hqm]
          calc (q.den : ℚ) ^ k * (q.den : ℚ) ^ (P.natDegree - k) * ((P.coeff k : ℚ) * q ^ k)
              = (P.coeff k : ℚ) * ((q.den : ℚ) ^ k * q ^ k) * (q.den : ℚ) ^ (P.natDegree - k) := by ring
            _ = (P.coeff k : ℚ) * (q.num : ℚ) ^ k * (q.den : ℚ) ^ (P.natDegree - k) := by rw [hqk]
        rw [htop, Finset.sum_congr rfl hrest, add_comm] at hmul
        exact hmul
      exact Int.cast_injective (α := ℚ) (by push_cast; exact hQ)
    have hdvd_sum : (q.den : ℤ) ∣ ∑ k ∈ range P.natDegree,
        P.coeff k * q.num ^ k * (q.den : ℤ) ^ (P.natDegree - k) := by
      refine Finset.dvd_sum fun k hk => ?_
      have hk_pos : 1 ≤ P.natDegree - k := by have := Finset.mem_range.mp hk; omega
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hdvd_num : (q.den : ℤ) ∣ q.num ^ P.natDegree := by
      have h1 : q.num ^ P.natDegree = -(∑ k ∈ range P.natDegree,
          P.coeff k * q.num ^ k * (q.den : ℤ) ^ (P.natDegree - k)) := by linarith
      rw [h1]
      exact dvd_neg.mpr hdvd_sum
    have hnat : q.den ∣ q.num.natAbs ^ P.natDegree := by
      simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd_num
    have hcop : Nat.Coprime q.den (q.num.natAbs ^ P.natDegree) :=
      q.reduced.symm.pow_right P.natDegree
    exact hne (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hnat))
  exact ⟨q.num, by rw [← Rat.num_div_den q, hden1]; simp⟩

lemma one_le_abs_norm_of_isIntegral_ne_zero {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] {x : L} (hx : x ≠ 0) (hint : IsIntegral ℤ x) :
    (1 : ℝ) ≤ |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  have hn_ne : Algebra.norm ℚ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  have hnorm_C_int : IsIntegral ℤ (algebraMap ℚ ℂ (Algebra.norm ℚ x)) := by
    rw [hprod]
    refine isIntegral_finset_prod Finset.univ _ fun σ _ => ?_
    exact hint.map (σ.restrictScalars ℤ)
  have hnorm_Q_int : IsIntegral ℤ (Algebra.norm ℚ x) := by
    rcases hnorm_C_int with ⟨P, hP_mon, hP_ev⟩
    refine ⟨P, hP_mon, ?_⟩
    apply (algebraMap ℚ ℂ).injective
    rw [map_zero, ← hP_ev]
    simp only [Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
  obtain ⟨m, hm⟩ := isIntegral_rat_imp_int hnorm_Q_int
  have hm_ne : m ≠ 0 := by
    intro h0; subst h0; simp at hm; exact hn_ne hm.symm
  have hm_abs : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
  have hm_cast : ((Algebra.norm ℚ x : ℚ) : ℝ) = (m : ℝ) := by
    rw [← hm]; simp
  rw [hm_cast]
  exact_mod_cast hm_abs

lemma map_genBinom {L₁ L₂ : Type*} [Field L₁] [Field L₂] (φ : L₁ →+* L₂) (x : L₁) (n : ℕ) :
    φ (genBinom x n) = genBinom (φ x) n := by
  unfold genBinom
  simp [map_div₀, map_prod, map_sub, map_natCast]

lemma map_omegaK {L₁ L₂ : Type*} [Field L₁] [Field L₂] (φ : L₁ →+* L₂) (k N : ℕ) (α : L₁) :
    φ (omegaK k N α) = omegaK k N (φ α) := by
  unfold omegaK
  simp [map_mul, map_add, map_neg, map_natCast, map_genBinom]

lemma map_Omega {L₁ L₂ : Type*} [Field L₁] [Field L₂] (φ : L₁ →+* L₂) (M N : ℕ) (α : L₁) :
    φ (Omega M N α) = Omega M N (φ α) := by
  unfold Omega
  simp [map_mul, map_prod, map_omegaK]

lemma Omega_ne_zero_of_irr {L : Type*} [Field L] [CharZero L] (M N : ℕ) {α : L}
    (hirr : ∀ q : ℚ, (q : L) ≠ α) : Omega M N α ≠ 0 := by
  have homega_ne : ∀ k : ℕ, 1 ≤ k → omegaK k N α ≠ 0 := by
    intro k hk
    unfold omegaK genBinom
    have hfact_ne : (N.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hk_ne : (k : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hα_ne : α ≠ 0 := fun h0 => hirr 0 (by simpa using h0.symm)
    have hp1 : ∏ r ∈ range N, ((k : L) * α + (N : L) - (r : L)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro r _ h0
      apply hirr (((r : ℚ) - (N : ℚ)) / (k : ℚ))
      push_cast
      rw [div_eq_iff hk_ne]
      linear_combination -h0
    have hp2 : ∏ r ∈ range N, (-(k : L) * α + (N : L) - (r : L)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro r _ h0
      apply hirr (((N : ℚ) - (r : ℚ)) / (k : ℚ))
      push_cast
      rw [div_eq_iff hk_ne]
      linear_combination h0
    exact mul_ne_zero (mul_ne_zero (div_ne_zero hp1 hfact_ne) (mul_ne_zero hk_ne hα_ne))
      (div_ne_zero hp2 hfact_ne)
  unfold Omega
  exact mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun k hk => homega_ne k (Finset.mem_Icc.mp hk).1)
    (Finset.prod_ne_zero_iff.mpr fun k hk => homega_ne k (Finset.mem_Icc.mp hk).1)

/-! ### Part 3: Main Theorem 1 (`arXiv:2510.00892v4`) — Parametric & Unconditional -/

/-- **Theorem 1 of `arXiv:2510.00892v4` (Effective Kronecker, parametric in `C₀ ≥ 2.826`)**:
for any `C₀ ≥ 2.826` satisfying `lcm(1, ..., N) ≤ C₀^N` (e.g., Rosser–Schoenfeld `C₀ = 2.826`
or unconditional `C₀ = 18`), `R ∈ ℤ[X]` with `R.leadingCoeff > 0`, square-free divisor `R₀ ∣ R`
having the same complex roots as `R`, and complex root radius bound `B ≥ 1`:
`R` splits over `ℚ` iff `R mod p` splits in `𝔽_p[w]` for all primes `p ≤ σ` not dividing `r_n`. -/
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
  constructor
  · intro hsplit p hp _ hndvd
    exact splits_map_zmod_of_splits_rat R hsplit hp hndvd
  · intro hmod
    have hR_ne : R ≠ 0 := by intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hR_lc; omega
    have hR0_ne : R₀ ≠ 0 := by
      intro h0; subst h0; rcases hdvd with ⟨Q, hQ⟩; simp at hQ; exact hR_ne hQ
    -- First handle deg R₀ = 0: then R has no complex roots, so deg R = 0 and R splits trivially!
    by_cases hdeg₀ : R₀.natDegree = 0
    · have hR_deg0 : R.natDegree = 0 := by
        by_contra hpos
        have hRC_deg : 0 < (R.map (Int.castRingHom ℂ)).degree := by
          rw [Polynomial.degree_eq_natDegree ((Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hR_ne),
            Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ))]
          exact_mod_cast Nat.pos_of_ne_zero hpos
        obtain ⟨z, hz⟩ := Complex.exists_root hRC_deg
        have hza : Polynomial.aeval z R = 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
        have hza0 : Polynomial.aeval z R₀ = 0 := (hsame_roots z).mp hza
        have hR0_C : R₀ = Polynomial.C (R₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg₀
        rw [hR0_C, Polynomial.aeval_C, eq_intCast] at hza0
        have hc0 : R₀.coeff 0 = 0 := Int.cast_injective (α := ℂ) (by simpa using hza0)
        rw [hc0, map_zero] at hR0_C
        exact hR0_ne hR0_C
      refine Polynomial.Splits.of_natDegree_le_one ?_
      rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)), hR_deg0]
      omega
    -- Main case: 1 ≤ R₀.natDegree
    have hdeg₀_pos : 1 ≤ R₀.natDegree := Nat.pos_of_ne_zero hdeg₀
    -- Show it suffices to prove R₀ splits over ℚ (since R and R₀ have the same complex roots,
    -- every complex root of R is a root of R₀, hence lies in ℚ, so R splits over ℚ!)
    suffices hR0_split : (R₀.map (Int.castRingHom ℚ)).Splits by
      -- Every complex root of R is a root of R₀, hence rational!
      have hRC_split : (R.map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
      have hroots_rat : ∀ z ∈ (R.map (Int.castRingHom ℂ)).roots, ∃ q : ℚ, (q : ℂ) = z := by
        intro z hz
        have hRC_ne : R.map (Int.castRingHom ℂ) ≠ 0 :=
          (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hR_ne
        have hev : (R.map (Int.castRingHom ℂ)).eval z = 0 := (Polynomial.mem_roots hRC_ne).mp hz
        have hza : Polynomial.aeval z R = 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hev
        have hza0 : Polynomial.aeval z R₀ = 0 := (hsame_roots z).mp hza
        have hfac0 := hR0_split.eq_prod_roots
        have hev0 : ((R₀.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).eval z = 0 := by
          have hcomp : ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) = Int.castRingHom ℂ := by
            ext; simp
          rw [Polynomial.map_map, hcomp, Polynomial.eval_map]
          exact hza0
        rw [hfac0, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hev0
        have hlc0_ne : (algebraMap ℚ ℂ) (R₀.map (Int.castRingHom ℚ)).leadingCoeff ≠ 0 := by
          have hne : (R₀.map (Int.castRingHom ℚ)) ≠ 0 :=
            (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℚ))).mpr hR0_ne
          exact (map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hne)
        have hprod0 := (mul_eq_zero.mp hev0).resolve_left hlc0_ne
        rw [Multiset.prod_eq_zero_iff] at hprod0
        rcases Multiset.mem_map.mp hprod0 with ⟨p, hp, hp0⟩
        rcases Multiset.mem_map.mp hp with ⟨f, hf, rfl⟩
        rcases Multiset.mem_map.mp hf with ⟨q, _, rfl⟩
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp0
        exact ⟨q, hp0.symm⟩
      -- Lift multiset of roots of R_ℂ back to ℚ
      have hlift : ∀ s : Multiset ℂ, (∀ z ∈ s, ∃ q : ℚ, (q : ℂ) = z) →
          ∃ t : Multiset ℚ, t.map (algebraMap ℚ ℂ) = s := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; exact ⟨0, by simp⟩
        | @cons z s' ih =>
          intro hs
          obtain ⟨q, hq⟩ := hs z (Multiset.mem_cons_self z s')
          obtain ⟨t', ht'⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
          exact ⟨q ::ₘ t', by rw [Multiset.map_cons, ht']; congr 1⟩
      obtain ⟨t, ht⟩ := hlift (R.map (Int.castRingHom ℂ)).roots hroots_rat
      have hfacC := hRC_split.eq_prod_roots
      have hRQ_map : (R.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = R.map (Int.castRingHom ℂ) := by
        rw [Polynomial.map_map]; congr 1
      have hlcC : (R.map (Int.castRingHom ℂ)).leadingCoeff =
          algebraMap ℚ ℂ (R.map (Int.castRingHom ℚ)).leadingCoeff := by
        rw [← hRQ_map, Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℂ).injective]
      have hmap_eq : (R.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
          (Polynomial.C (R.map (Int.castRingHom ℚ)).leadingCoeff *
            (t.map (fun q : ℚ => Polynomial.X - Polynomial.C q)).prod).map (algebraMap ℚ ℂ) := by
        rw [hRQ_map, hfacC, hlcC, ← ht, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 2
        refine Multiset.map_congr rfl fun q _ => by simp
      have hRQ_eq := Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective hmap_eq
      rw [hRQ_eq]
      refine Polynomial.Splits.mul (Polynomial.Splits.C _) (splits_multiset_prod fun f hf => ?_)
      rcases Multiset.mem_map.mp hf with ⟨q, _, rfl⟩
      exact Polynomial.Splits.X_sub_C q
    -- Now prove (R₀.map (Int.castRingHom ℚ)).Splits by contradiction!
    by_contra hns0
    let L := (R₀.map (Int.castRingHom ℚ)).SplittingField
    obtain ⟨α, hα, hirr⟩ := exists_nonrat_root_of_not_splits_rat R₀ hR0_ne hns0
    set rabs : ℕ := R.leadingCoeff.natAbs
    set Δ₀ : ℕ := polyDiscRes R₀
    set M : ℕ := kroneckerM C₀ rabs Δ₀
    set N : ℕ := kroneckerN C₀ B rabs Δ₀
    have hrabs_ge1 : (1 : ℝ) ≤ (rabs : ℝ) := by
      have : 1 ≤ rabs := Int.natAbs_pos.mpr (by omega)
      exact_mod_cast this
    have hδ_ge1 : (1 : ℝ) ≤ deltaRad Δ₀ := one_le_deltaRad Δ₀
    have hM_ge1 : 1 ≤ M := by
      have hM_real : C₀ * (rabs : ℝ) ^ 3 * (deltaRad Δ₀) ^ 3 ≤ (M : ℝ) := Nat.le_ceil _
      have h1 : (1 : ℝ) ≤ (rabs : ℝ) ^ 3 := one_le_pow₀ hrabs_ge1
      have h2 : (1 : ℝ) ≤ (deltaRad Δ₀) ^ 3 := one_le_pow₀ hδ_ge1
      have hge : (2.826 : ℝ) ≤ (M : ℝ) := by
        calc (2.826 : ℝ) ≤ C₀ := hC₀
          _ = C₀ * 1 * 1 := by ring
          _ ≤ C₀ * (rabs : ℝ) ^ 3 * (deltaRad Δ₀) ^ 3 := by gcongr
          _ ≤ (M : ℝ) := hM_real
      have : (0 : ℝ) < (M : ℝ) := by linarith
      exact Nat.pos_of_ne_zero (by intro h0; rw [h0] at this; simp at this)
    have hN_ge : 6.076 * B * (M : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
    have hN_ge1 : 1 ≤ N := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_ge1
      have hpos : (0 : ℝ) < (N : ℝ) := by nlinarith only [hN_ge, hB, hM1]
      exact Nat.pos_of_ne_zero (by intro h0; rw [h0] at hpos; simp at hpos)
    have hNB : 4 * (M : ℝ) * B ≤ (N : ℝ) := by
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith only [hN_ge, hB, hM_nn]
    -- Define D and x ∈ L
    set D : ℕ := (lcmUpto N) ^ (2 * M - 1) *
      rabs ^ (6 * M * N + 3 * M + N) *
      (badFactPart Δ₀ N) ^ (4 * M) *
      badFactPart Δ₀ (sigma M N)
    set x : L := (D : L) * (Omega M N α * ((N.factorial : L) ^ (2 * M + 1) / ((sigma M N).factorial : L)))
    -- Step 1: x is integral over ℤ (by prop:DNMbound = denMultiple_Omega_gSigma)
    have hx_int : IsIntegral ℤ x := by
      rcases denMultiple_Omega_gSigma R R₀ hdvd hdeg₀_pos hΔ₀ hR_ne hα hirr M N hM_ge1 hmod with
        ⟨P, hP_mon, hP_ev⟩
      refine ⟨P, hP_mon, ?_⟩
      have halg : (@algebraMap ℤ L _ _ _) = (@algebraMap ℤ L _ _ (Ring.toIntAlgebra L)) :=
        Subsingleton.elim _ _
      dsimp only [x, D, rabs, Δ₀]
      rw [halg]
      exact hP_ev
    -- Step 2: x ≠ 0
    have hD_pos : 0 < D := by
      refine mul_pos (mul_pos (mul_pos ?_ ?_) ?_) (badFactPart_pos Δ₀ (sigma M N))
      · exact pow_pos (lcmUpto_pos N) _
      · exact pow_pos (Int.natAbs_pos.mpr (by omega)) _
      · exact pow_pos (badFactPart_pos Δ₀ N) _
    have hx_ne : x ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne') ?_
      refine mul_ne_zero (Omega_ne_zero_of_irr M N hirr) ?_
      exact div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (sigma M N)))
    -- Step 3: Lower bound |Norm_{L/ℚ}(x)| ≥ 1
    have hnorm_ge : (1 : ℝ) ≤ |((Algebra.norm ℚ x : ℚ) : ℝ)| :=
      one_le_abs_norm_of_isIntegral_ne_zero hx_ne hx_int
    -- Step 4: Upper bound (D : ℝ) ≤ C₀^((2M-1)N) * rabs^(6MN + 5M + N) * δ^(6MN + N + 2M)
    have hD_le : (D : ℝ) ≤
        C₀ ^ ((2 * M - 1) * N) * (rabs : ℝ) ^ (6 * M * N + 5 * M + N) *
          (deltaRad Δ₀) ^ (6 * M * N + N + 2 * M) := by
      dsimp only [D]
      push_cast
      have h1 : (lcmUpto N : ℝ) ^ (2 * M - 1) ≤ C₀ ^ ((2 * M - 1) * N) := by
        rw [mul_comm (2 * M - 1) N, pow_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hlcm N) _
      have h2 : (rabs : ℝ) ^ (6 * M * N + 3 * M + N) ≤ (rabs : ℝ) ^ (6 * M * N + 5 * M + N) :=
        pow_le_pow_right₀ hrabs_ge1 (by omega)
      have h3 : (badFactPart Δ₀ N : ℝ) ^ (4 * M) * (badFactPart Δ₀ (sigma M N) : ℝ) ≤
          (deltaRad Δ₀) ^ (6 * M * N + N + 2 * M) := by
        have hbN := badFactPart_le_deltaRad_pow Δ₀ N hΔ₀
        have hbσ := badFactPart_le_deltaRad_pow Δ₀ (sigma M N) hΔ₀
        calc (badFactPart Δ₀ N : ℝ) ^ (4 * M) * (badFactPart Δ₀ (sigma M N) : ℝ)
            ≤ ((deltaRad Δ₀) ^ N) ^ (4 * M) * (deltaRad Δ₀) ^ (sigma M N) := by
              exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hbN _) hbσ
                (Nat.cast_nonneg _) (by positivity)
          _ = (deltaRad Δ₀) ^ (N * (4 * M) + sigma M N) := by rw [← pow_mul, ← pow_add]
          _ = (deltaRad Δ₀) ^ (6 * M * N + N + 2 * M) := by
              congr 1; unfold sigma; ring
      calc (lcmUpto N : ℝ) ^ (2 * M - 1) * (rabs : ℝ) ^ (6 * M * N + 3 * M + N) *
            (badFactPart Δ₀ N : ℝ) ^ (4 * M) * (badFactPart Δ₀ (sigma M N) : ℝ)
          = (lcmUpto N : ℝ) ^ (2 * M - 1) * (rabs : ℝ) ^ (6 * M * N + 3 * M + N) *
            ((badFactPart Δ₀ N : ℝ) ^ (4 * M) * (badFactPart Δ₀ (sigma M N) : ℝ)) := by ring
        _ ≤ C₀ ^ ((2 * M - 1) * N) * (rabs : ℝ) ^ (6 * M * N + 5 * M + N) *
            (deltaRad Δ₀) ^ (6 * M * N + N + 2 * M) := by gcongr
    -- Step 5: For every embedding τ : L →ₐ[ℚ] ℂ, ‖τ x‖ < 1!
    have hτ_lt : ∀ τ : L →ₐ[ℚ] ℂ, ‖τ x‖ < 1 := by
      intro τ
      have hτα_root0 : Polynomial.aeval (τ α) R₀ = 0 := by
        have h1 : τ.toRingHom (Polynomial.eval₂ (algebraMap ℤ L) α R₀) = 0 := by
          rw [← map_zero τ.toRingHom]
          exact congrArg τ.toRingHom (by simpa [Polynomial.aeval_def] using hα)
        rw [Polynomial.hom_eval₂] at h1
        have hcomp : τ.toRingHom.comp (algebraMap ℤ L) = algebraMap ℤ ℂ := Subsingleton.elim _ _
        rw [Polynomial.aeval_def, ← hcomp]
        exact h1
      have hτα_root : Polynomial.aeval (τ α) R = 0 := (hsame_roots (τ α)).mpr hτα_root0
      have hτα_le : ‖τ α‖ ≤ B := hB_roots (τ α) hτα_root
      have hτx : ‖τ x‖ = (D : ℝ) * (((N.factorial : ℝ) ^ (2 * M + 1)) / ((sigma M N).factorial : ℝ)) *
          ‖Omega M N (τ α)‖ := by
        have hτ_nat : ∀ k : ℕ, τ (k : L) = (k : ℂ) := fun k => map_natCast τ.toRingHom k
        have hτ_Om : τ (Omega M N α) = Omega M N (τ α) := map_Omega τ.toRingHom M N α
        dsimp only [x]
        rw [map_mul, map_mul, map_div₀, map_pow, hτ_nat, hτ_nat, hτ_nat, hτ_Om]
        rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
          Complex.norm_natCast]
        ring
      rw [hτx]
      have hg_lt := gSigma_upper_bound hM_ge1 hN_ge1
      have hOm_le := norm_Omega_le hN_ge1 (by linarith : (0 : ℝ) ≤ B) hτα_le hNB
      have hfin := final_product_lt_one hC₀ hrabs_ge1 hδ_ge1 hB M N rfl rfl
      have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
      have hg_pos : (0 : ℝ) < ((N.factorial : ℝ) ^ (2 * M + 1)) / ((sigma M N).factorial : ℝ) := by
        positivity
      have hstep1 : (D : ℝ) * (((N.factorial : ℝ) ^ (2 * M + 1)) / ((sigma M N).factorial : ℝ)) <
          (C₀ ^ ((2 * M - 1) * N) * (rabs : ℝ) ^ (6 * M * N + 5 * M + N) *
            (deltaRad Δ₀) ^ (6 * M * N + N + 2 * M)) *
          (((2 * M + 1 : ℝ) ^ (-(((2 * M + 1) * N : ℕ) : ℝ))) *
           ((N : ℝ) ^ (-(M : ℝ))) *
           ((2 * M + 1 : ℝ) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2)) *
           (2 * Real.pi * Real.exp 2) ^ M *
           Real.exp (((M : ℝ) + 1) / (6 * (N : ℝ)))) := by
        calc (D : ℝ) * (((N.factorial : ℝ) ^ (2 * M + 1)) / ((sigma M N).factorial : ℝ))
            < (D : ℝ) * (((2 * M + 1 : ℝ) ^ (-(((2 * M + 1) * N : ℕ) : ℝ))) *
                ((N : ℝ) ^ (-(M : ℝ))) *
                ((2 * M + 1 : ℝ) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2)) *
                (2 * Real.pi * Real.exp 2) ^ M *
                Real.exp (((M : ℝ) + 1) / (6 * (N : ℝ)))) :=
              mul_lt_mul_of_pos_left hg_lt hD_posR
          _ ≤ _ := by gcongr
      have hOm_rhs_pos : 0 < (1 / Real.pi ^ (3 * M)) *
          Real.exp (Real.pi * B * u1 M + 4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * u2 M) := by
        positivity
      calc (D : ℝ) * (((N.factorial : ℝ) ^ (2 * M + 1)) / ((sigma M N).factorial : ℝ)) * ‖Omega M N (τ α)‖
          ≤ (D : ℝ) * (((N.factorial : ℝ) ^ (2 * M + 1)) / ((sigma M N).factorial : ℝ)) *
            ((1 / Real.pi ^ (3 * M)) *
              Real.exp (Real.pi * B * u1 M + 4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * u2 M)) :=
            mul_le_mul_of_nonneg_left hOm_le (mul_pos hD_posR hg_pos).le
        _ < (C₀ ^ ((2 * M - 1) * N) * (rabs : ℝ) ^ (6 * M * N + 5 * M + N) *
              (deltaRad Δ₀) ^ (6 * M * N + N + 2 * M)) *
            (((2 * M + 1 : ℝ) ^ (-(((2 * M + 1) * N : ℕ) : ℝ))) *
             ((N : ℝ) ^ (-(M : ℝ))) *
             ((2 * M + 1 : ℝ) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2)) *
             (2 * Real.pi * Real.exp 2) ^ M *
             Real.exp (((M : ℝ) + 1) / (6 * (N : ℝ)))) *
            ((1 / Real.pi ^ (3 * M)) *
              Real.exp (Real.pi * B * u1 M + 4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * u2 M)) :=
            mul_lt_mul_of_pos_right hstep1 hOm_rhs_pos
        _ < 1 := hfin
    -- Step 6: Product over all embeddings τ : L →ₐ[ℚ] ℂ is strictly < 1, contradicting |Norm(x)| ≥ 1!
    have hnorm_lt : |((Algebra.norm ℚ x : ℚ) : ℝ)| < 1 := by
      have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ x
      have habs : |((Algebra.norm ℚ x : ℚ) : ℝ)| = ∏ τ : L →ₐ[ℚ] ℂ, ‖τ x‖ := by
        have h1 : ‖algebraMap ℚ ℂ (Algebra.norm ℚ x)‖ = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
          have : algebraMap ℚ ℂ (Algebra.norm ℚ x) = (((Algebra.norm ℚ x : ℚ) : ℝ) : ℂ) := by
            simp
          rw [this, Complex.norm_real, Real.norm_eq_abs]
        rw [← h1, hprod, norm_prod]
      rw [habs]
      have hne_univ : (Finset.univ : Finset (L →ₐ[ℚ] ℂ)).Nonempty := by
        have hcard := AlgHom.card ℚ L ℂ
        have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
        rw [← hcard] at hpos
        exact Finset.card_pos.mp (by simpa using hpos)
      have hprod_lt : ∏ τ ∈ (Finset.univ : Finset (L →ₐ[ℚ] ℂ)), ‖τ x‖ < 1 := by
        classical
        obtain ⟨τ₀, hτ₀⟩ := hne_univ
        rw [← Finset.mul_prod_erase _ _ hτ₀]
        have hrest : ∏ τ ∈ Finset.univ.erase τ₀, ‖τ x‖ ≤ 1 := by
          have hsub : ∀ s : Finset (L →ₐ[ℚ] ℂ), ∏ τ ∈ s, ‖τ x‖ ≤ 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a t ha ih =>
              rw [Finset.prod_insert ha]
              calc ‖a x‖ * ∏ τ ∈ t, ‖τ x‖
                  ≤ 1 * 1 := mul_le_mul (hτ_lt a).le ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
          exact hsub _
        calc ‖τ₀ x‖ * ∏ τ ∈ Finset.univ.erase τ₀, ‖τ x‖
            ≤ ‖τ₀ x‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
          _ = ‖τ₀ x‖ := mul_one _
          _ < 1 := hτ_lt τ₀
      exact hprod_lt
    linarith

/-- **Unconditional Effective Kronecker Theorem (`C₀ = 18`, zero external hypotheses)**:
uses pure Mathlib's `Chebyshev.psi_le` (`lcmUpto_le_eighteen_pow`). -/
theorem effective_kronecker_unconditional
    (R R₀ : ℤ[X]) (hR_lc : 0 < R.leadingCoeff)
    (hdvd : R₀ ∣ R) (hΔ₀ : polyDiscRes R₀ ≠ 0)
    (hsame_roots : ∀ z : ℂ, Polynomial.aeval z R = 0 ↔ Polynomial.aeval z R₀ = 0)
    {B : ℝ} (hB : 1 ≤ B)
    (hB_roots : ∀ z : ℂ, Polynomial.aeval z R = 0 → ‖z‖ ≤ B) :
    (R.map (Int.castRingHom ℚ)).Splits ↔
      ∀ p : ℕ, p.Prime → p ≤ kroneckerSigma 18 B R.leadingCoeff.natAbs (polyDiscRes R₀) →
        ¬ p ∣ R.leadingCoeff.natAbs →
        (R.map (Int.castRingHom (ZMod p))).Splits :=
  effective_kronecker_of_lcm_bound R R₀ hR_lc hdvd hΔ₀ hsame_roots (C₀ := 18)
    (by norm_num) hB lcmUpto_le_eighteen_pow hB_roots

/-- **Classical Kronecker Splitting Theorem** (unconditional corollary):
a squarefree integer polynomial whose reduction modulo `p` splits completely for all primes
`p ∤ R.leadingCoeff` must split completely over `ℚ`. -/
theorem kronecker_splitting_theorem (R : ℤ[X]) (hR_lc : 0 < R.leadingCoeff)
    (hΔ : polyDiscRes R ≠ 0)
    (hmod : ∀ p : ℕ, p.Prime → ¬ p ∣ R.leadingCoeff.natAbs →
      (R.map (Int.castRingHom (ZMod p))).Splits) :
    (R.map (Int.castRingHom ℚ)).Splits := by
  -- Cauchy's root radius bound B = 1 + ∑_{k < deg R} |R.coeff k| ≥ 1
  set B : ℝ := 1 + ∑ k ∈ range R.natDegree, |(R.coeff k : ℝ)|
  have hB : 1 ≤ B := by
    dsimp only [B]
    have : 0 ≤ ∑ k ∈ range R.natDegree, |(R.coeff k : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hB_roots : ∀ z : ℂ, Polynomial.aeval z R = 0 → ‖z‖ ≤ B := by
    intro z hz
    by_cases hz1 : ‖z‖ ≤ 1
    · linarith
    · push Not at hz1
      have hpos : 0 < ‖z‖ := by linarith
      set n := R.natDegree
      have hsum : (R.leadingCoeff : ℂ) * z ^ n = -(∑ k ∈ range n, (R.coeff k : ℂ) * z ^ k) := by
        have h := hz
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
          Polynomial.coeff_natDegree] at h
        dsimp only [n]
        simp only [eq_intCast] at h
        linear_combination h
      have hnorm : |(R.leadingCoeff : ℝ)| * ‖z‖ ^ n ≤
          ∑ k ∈ range n, |(R.coeff k : ℝ)| * ‖z‖ ^ k := by
        have h1 := congrArg norm hsum
        rw [norm_mul, norm_pow, Complex.norm_intCast, norm_neg] at h1
        rw [h1]
        refine le_trans (norm_sum_le _ _) ?_
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_pow, Complex.norm_intCast]
      have hlc_ge1 : (1 : ℝ) ≤ |(R.leadingCoeff : ℝ)| := by
        have : (1 : ℤ) ≤ R.leadingCoeff := hR_lc
        rw [abs_of_pos (by exact_mod_cast hR_lc)]
        exact_mod_cast this
      have hn_pos : 1 ≤ n := by
        by_contra h0; push Not at h0
        have hn0 : n = 0 := Nat.eq_zero_of_le_zero (by omega)
        rw [hn0] at hsum; simp at hsum
        rw [hsum, Polynomial.leadingCoeff_zero] at hR_lc
        omega
      have hpow_le : ∀ k ∈ range n, |(R.coeff k : ℝ)| * ‖z‖ ^ k ≤ |(R.coeff k : ℝ)| * ‖z‖ ^ (n - 1) := by
        intro k hk
        have hk_le : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1.le hk_le) (abs_nonneg _)
      have h2 : ‖z‖ ^ n ≤ (∑ k ∈ range n, |(R.coeff k : ℝ)|) * ‖z‖ ^ (n - 1) := by
        calc ‖z‖ ^ n = 1 * ‖z‖ ^ n := (one_mul _).symm
          _ ≤ |(R.leadingCoeff : ℝ)| * ‖z‖ ^ n := mul_le_mul_of_nonneg_right hlc_ge1 (by positivity)
          _ ≤ ∑ k ∈ range n, |(R.coeff k : ℝ)| * ‖z‖ ^ k := hnorm
          _ ≤ ∑ k ∈ range n, |(R.coeff k : ℝ)| * ‖z‖ ^ (n - 1) := Finset.sum_le_sum hpow_le
          _ = (∑ k ∈ range n, |(R.coeff k : ℝ)|) * ‖z‖ ^ (n - 1) := (Finset.sum_mul _ _ _).symm
      have hpow_split : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ']
      rw [hpow_split] at h2
      have hle_sum : ‖z‖ ≤ ∑ k ∈ range n, |(R.coeff k : ℝ)| :=
        le_of_mul_le_mul_right h2 (pow_pos hpos _)
      dsimp only [B]; linarith
  exact (effective_kronecker_unconditional R R hR_lc dvd_rfl hΔ (fun _ => Iff.rfl) hB hB_roots).mpr
    fun p hp _ hnd => hmod p hp hnd

/-! ### Part 4: `prop:Qb` of `arXiv:2510.00892v4` (Vieta Rationality) -/

/-- **`prop:Qb` (`arXiv:2510.00892v4`)**: if a nonzero polynomial `R ∈ K[w]` over a field `K`
of characteristic `0` splits completely over `K` with all roots in `ℚ`, then
`(1 / r_n) * R(w)` lies in `ℚ[w]`. -/
theorem splits_rat_roots_imp_rat_coeffs {K : Type*} [Field K] [CharZero K]
    (R : K[X]) (hR : R ≠ 0) (hsplit : R.Splits)
    (hroots : ∀ r ∈ R.roots, ∃ q : ℚ, (q : K) = r) :
    ∃ P : ℚ[X], P.map (Rat.castHom K) = Polynomial.C R.leadingCoeff⁻¹ * R := by
  have hlift : ∀ s : Multiset K, (∀ r ∈ s, ∃ q : ℚ, (q : K) = r) →
      ∃ t : Multiset ℚ, t.map (Rat.castHom K) = s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | @cons r s' ih =>
      intro hs
      obtain ⟨q, hq⟩ := hs r (Multiset.mem_cons_self r s')
      obtain ⟨t', ht'⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      refine ⟨q ::ₘ t', ?_⟩
      rw [Multiset.map_cons, ht']
      congr 1
  obtain ⟨t, ht⟩ := hlift R.roots hroots
  refine ⟨(t.map (fun q : ℚ => Polynomial.X - Polynomial.C q)).prod, ?_⟩
  have hfac : R = Polynomial.C R.leadingCoeff *
      (R.roots.map (fun x => Polynomial.X - Polynomial.C x)).prod := hsplit.eq_prod_roots
  conv_rhs => arg 2; rw [hfac]
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hR),
    map_one, one_mul, ← ht, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun q _ => by simp

end EffectivePCurvature
end
