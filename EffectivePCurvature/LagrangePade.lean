module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact Lagrange–Hermite–Padé Identity & Denominator Cancellation

Implements the corrected Chudnovsky / Fürnsinn–Pannier Hermite–Padé identity for
binomial powers `(1 - z)^(i α)` (`0 ≤ i ≤ 2M`) via Lagrange interpolation on the
`σ + 1 = (2M + 1)(N + 1)` nodes `S = {i α + h | 0 ≤ i ≤ 2M, 0 ≤ h ≤ N}`, together
with the exact signed cancellation of `Ω * c_{i,h}` into products of generalized
binomial coefficients divided by `N.choose h ^ (2M - 1)`.
-/

@[expose] public section

noncomputable section
namespace EffectivePCurvature

open Polynomial Finset

/-- The total Hermite–Padé order `σ(M, N) = (2M + 1)N + 2M = (2M + 1)(N + 1) - 1`. -/
def sigma (M N : ℕ) : ℕ := (2 * M + 1) * N + 2 * M

/-- Generalized falling binomial coefficient `x(x - 1)⋯(x - n + 1) / n!` in any field. -/
def genBinom {L : Type*} [Field L] (x : L) (n : ℕ) : L :=
  (∏ k ∈ range n, (x - (k : L))) / (n.factorial : L)

/-- Polynomial version of `genBinom · n` of degree `n` with leading coefficient `1 / n!`. -/
def genBinomPoly (L : Type*) [Field L] (n : ℕ) : L[X] :=
  C ((n.factorial : L)⁻¹) * ∏ k ∈ range n, (X - C (k : L))

lemma eval_genBinomPoly {L : Type*} [Field L] (n : ℕ) (x : L) :
    (genBinomPoly L n).eval x = genBinom x n := by
  simp [genBinomPoly, genBinom, eval_mul, eval_C, eval_prod, div_eq_inv_mul]

lemma natDegree_genBinomPoly_le {L : Type*} [Field L] (n : ℕ) :
    (genBinomPoly L n).natDegree ≤ n := by
  unfold genBinomPoly
  refine le_trans natDegree_mul_le ?_
  rw [natDegree_C, zero_add]
  refine le_trans (natDegree_prod_le _ _) ?_
  have h1 : ∑ k ∈ range n, (X - C (k : L)).natDegree = n := by
    simp_rw [natDegree_X_sub_C]
    simp
  exact h1.le

lemma coeff_genBinomPoly_self {L : Type*} [Field L] (n : ℕ) :
    (genBinomPoly L n).coeff n = (n.factorial : L)⁻¹ := by
  unfold genBinomPoly
  rw [coeff_C_mul]
  have hmonic : (∏ k ∈ range n, (X - C (k : L))).Monic :=
    monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (k : L)
  have hdeg : (∏ k ∈ range n, (X - C (k : L))).natDegree = n := by
    rw [Polynomial.natDegree_prod (range n) (fun k => X - C (k : L))
      (fun k _ => X_sub_C_ne_zero (k : L))]
    simp_rw [natDegree_X_sub_C]
    simp
  have hlc : (∏ k ∈ range n, (X - C (k : L))).coeff n = 1 := by
    rw [← hmonic.leadingCoeff, leadingCoeff, hdeg]
  rw [hlc, mul_one]

/-- Single factor `ω_k = C(k α + N, N) * (k α) * C(-k α + N, N)` of `Ω`. -/
def omegaK {L : Type*} [Field L] (k N : ℕ) (α : L) : L :=
  genBinom ((k : L) * α + N) N * ((k : L) * α) * genBinom (-(k : L) * α + N) N

/-- The multiplier `Ω_{M,N}(α) = (∏_{k=1}^M ω_k) * (∏_{k=1}^{2M} ω_k)`. -/
def Omega {L : Type*} [Field L] (M N : ℕ) (α : L) : L :=
  (∏ k ∈ Icc 1 M, omegaK k N α) * (∏ k ∈ Icc 1 (2 * M), omegaK k N α)

/-- Node map `(i, h) ↦ i α + h` on `Fin (2M + 1) × Fin (N + 1)`. -/
def nodeVal {L : Type*} [Field L] (M N : ℕ) (α : L) (p : Fin (2 * M + 1) × Fin (N + 1)) : L :=
  (p.1.val : L) * α + (p.2.val : L)

lemma nodeVal_injective {L : Type*} [Field L] [CharZero L] (M N : ℕ) {α : L}
    (hirr : ∀ q : ℚ, (q : L) ≠ α) : Function.Injective (nodeVal M N α) := by
  intro p₁ p₂ h
  simp only [nodeVal] at h
  by_cases hi : p₁.1.val = p₂.1.val
  · have hh : (p₁.2.val : L) = (p₂.2.val : L) := by
      have : (p₁.1.val : L) * α = (p₂.1.val : L) * α := by rw [hi]
      linear_combination h - this
    have hh' : p₁.2.val = p₂.2.val := Nat.cast_injective hh
    exact Prod.ext (Fin.ext hi) (Fin.ext hh')
  · exfalso
    have hdiff : ((p₁.1.val : L) - (p₂.1.val : L)) ≠ 0 := by
      intro h0
      exact hi (Nat.cast_injective (sub_eq_zero.mp h0))
    have hq : (((p₂.2.val : ℚ) - (p₁.2.val : ℚ)) / ((p₁.1.val : ℚ) - (p₂.1.val : ℚ)) : ℚ) =
        (((p₂.2.val : ℚ) - (p₁.2.val : ℚ)) / ((p₁.1.val : ℚ) - (p₂.1.val : ℚ)) : ℚ) := rfl
    apply hirr (((p₂.2.val : ℚ) - (p₁.2.val : ℚ)) / ((p₁.1.val : ℚ) - (p₂.1.val : ℚ)))
    push_cast
    rw [div_eq_iff hdiff]
    linear_combination -h

/-- The Lagrange–Hermite–Padé coefficient
`c_{i,h} = N!^(2M+1) / ∏_{(j,r) ≠ (i,h)} ((i - j)α + (h - r))`. -/
def lagrangeCoeff {L : Type*} [Field L] (M N : ℕ) (α : L)
    (p : Fin (2 * M + 1) × Fin (N + 1)) : L :=
  (N.factorial : L) ^ (2 * M + 1) /
    ∏ q ∈ univ.erase p, (nodeVal M N α p - nodeVal M N α q)

/-- **Lagrange Top-Coefficient Identity**: for any injective nodes `v : ι → L` on a nonempty
fintype `ι` and any polynomial `Q` of degree `< |ι|`, the Lagrange weighted sum equals the
coefficient of `X^(|ι| - 1)` in `Q`. -/
theorem lagrange_sum_top_coeff {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L]
    [Nonempty ι] (v : ι → L) (hv : Function.Injective v)
    (Q : L[X]) (hdeg : Q.natDegree < Fintype.card ι) :
    ∑ i : ι, Q.eval (v i) / (∏ j ∈ univ.erase i, (v i - v j)) =
      Q.coeff (Fintype.card ι - 1) := by
  have hlt : Q.degree < (univ : Finset ι).card := by
    rw [card_univ]
    by_cases hQ : Q = 0
    · subst hQ; simp
    · rw [degree_eq_natDegree hQ]; exact_mod_cast hdeg
  have hinterp : Lagrange.interpolate (univ : Finset ι) v (fun i => Q.eval (v i)) = Q :=
    (Lagrange.eq_interpolate (s := univ) (v := v) (fun _ _ _ _ h => hv h) hlt).symm
  have hcoeff := congrArg (fun p : L[X] => p.coeff (Fintype.card ι - 1)) hinterp
  rw [Lagrange.interpolate_apply, finsetSum_coeff] at hcoeff
  rw [← hcoeff]
  refine sum_congr rfl fun i _ => ?_
  have hbasis_eq : Lagrange.basis (univ : Finset ι) v i =
      C ((∏ j ∈ univ.erase i, (v i - v j))⁻¹) * ∏ j ∈ univ.erase i, (X - C (v j)) := by
    rw [Lagrange.basis]
    have hdiv : ∀ j ∈ univ.erase i, Lagrange.basisDivisor (v i) (v j) =
        C ((v i - v j)⁻¹) * (X - C (v j)) := fun j _ => by
      simp [Lagrange.basisDivisor]
    rw [prod_congr rfl hdiv, prod_mul_distrib, ← map_prod, prod_inv_distrib]
  have hmonic : (∏ j ∈ univ.erase i, (X - C (v j))).Monic :=
    monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (v j)
  have hdeg_prod : (∏ j ∈ univ.erase i, (X - C (v j))).natDegree = Fintype.card ι - 1 := by
    rw [Polynomial.natDegree_prod (univ.erase i) (fun j => X - C (v j))
      (fun j _ => X_sub_C_ne_zero (v j))]
    have hdeg1 : ∀ j : ι, (X - C (v j)).natDegree = 1 := fun j => natDegree_X_sub_C (v j)
    simp [hdeg1, card_erase_of_mem (mem_univ i), card_univ]
  have hcoeff1 : (∏ j ∈ univ.erase i, (X - C (v j))).coeff (Fintype.card ι - 1) = 1 := by
    rw [← hmonic.leadingCoeff, leadingCoeff, hdeg_prod]
  rw [hbasis_eq, ← mul_assoc, ← map_mul, coeff_C_mul, hcoeff1, mul_one, div_eq_mul_inv]

/-- **Exact Lagrange–Hermite–Padé Sum Identity (`eq:coeffsigma` corrected)**:
for any `α ∈ L \ ℚ` and `M, N : ℕ`:
`∑_{i, h} (Ω c_{i,h}) · C(i α + h, σ) = Ω · N!^(2M+1) / σ!`. -/
theorem lagrange_pade_sum {L : Type*} [Field L] [CharZero L] (M N : ℕ) {α : L}
    (hirr : ∀ q : ℚ, (q : L) ≠ α) :
    ∑ p : Fin (2 * M + 1) × Fin (N + 1),
      (Omega M N α * lagrangeCoeff M N α p) * genBinom (nodeVal M N α p) (sigma M N) =
    Omega M N α * ((N.factorial : L) ^ (2 * M + 1) / ((sigma M N).factorial : L)) := by
  have hcard : Fintype.card (Fin (2 * M + 1) × Fin (N + 1)) = sigma M N + 1 := by
    simp [sigma]; ring
  have hdeg : (genBinomPoly L (sigma M N)).natDegree <
      Fintype.card (Fin (2 * M + 1) × Fin (N + 1)) := by
    rw [hcard]
    exact Nat.lt_succ_of_le (natDegree_genBinomPoly_le (sigma M N))
  have hlag := lagrange_sum_top_coeff (nodeVal M N α) (nodeVal_injective M N hirr)
    (genBinomPoly L (sigma M N)) hdeg
  rw [hcard, Nat.add_sub_cancel, coeff_genBinomPoly_self] at hlag
  have hmul := congrArg (fun x => Omega M N α * (N.factorial : L) ^ (2 * M + 1) * x) hlag
  simp only [mul_sum] at hmul
  calc ∑ p : Fin (2 * M + 1) × Fin (N + 1),
        (Omega M N α * lagrangeCoeff M N α p) * genBinom (nodeVal M N α p) (sigma M N)
      = ∑ p : Fin (2 * M + 1) × Fin (N + 1),
          Omega M N α * (N.factorial : L) ^ (2 * M + 1) *
            ((genBinomPoly L (sigma M N)).eval (nodeVal M N α p) /
              ∏ q ∈ univ.erase p, (nodeVal M N α p - nodeVal M N α q)) := by
        refine sum_congr rfl fun p _ => ?_
        rw [eval_genBinomPoly, lagrangeCoeff]
        ring
    _ = Omega M N α * (N.factorial : L) ^ (2 * M + 1) * ((sigma M N).factorial : L)⁻¹ := hmul
    _ = Omega M N α * ((N.factorial : L) ^ (2 * M + 1) / ((sigma M N).factorial : L)) := by
        rw [div_eq_mul_inv, mul_assoc]

/-! ### Exact Signed Cancellation of `ω_k` Against Block Denominators -/

lemma prod_range_sub_eq_falling {L : Type*} [Field L] (x : L) (n : ℕ) :
    ∏ r ∈ range n, (x + (n : L) - (r : L)) = ∏ t ∈ range n, (x + 1 + (t : L)) := by
  rw [← prod_range_reflect]
  refine prod_congr rfl fun r hr => ?_
  have hr' : r < n := mem_range.mp hr
  have hcast : ((n - 1 - r : ℕ) : L) = (n : L) - 1 - (r : L) := by
    have : n - 1 - r + (r + 1) = n := by omega
    have h1 : ((n - 1 - r + (r + 1) : ℕ) : L) = (n : L) := congrArg (Nat.cast : ℕ → L) this
    push_cast at h1
    linear_combination h1
  rw [hcast]; ring

lemma prod_range_succ_block {L : Type*} [Field L] (y : L) (N h : ℕ) (hh : h ≤ N) :
    ∏ r ∈ range (N + 1), (y + (h : L) - (r : L)) =
      (-1 : L) ^ (N - h) * y *
        (∏ t ∈ range h, (y + 1 + (t : L))) *
        (∏ t ∈ range (N - h), (-y + 1 + (t : L))) := by
  have hsplit : N + 1 = h + 1 + (N - h) := by omega
  rw [hsplit, prod_range_add, prod_range_succ]
  have h1 : ∏ r ∈ range h, (y + (h : L) - (r : L)) = ∏ t ∈ range h, (y + 1 + (t : L)) :=
    prod_range_sub_eq_falling y h
  have h2 : y + (h : L) - (h : L) = y := by ring
  have h3 : ∏ r ∈ range (N - h), (y + (h : L) - ((h + 1 + r : ℕ) : L)) =
      (-1 : L) ^ (N - h) * ∏ t ∈ range (N - h), (-y + 1 + (t : L)) := by
    have hconst : (-1 : L) ^ (N - h) = ∏ _r ∈ range (N - h), (-1 : L) := by
      rw [prod_const, card_range]
    rw [hconst, ← prod_mul_distrib]
    refine prod_congr rfl fun r _ => ?_
    push_cast; ring
  rw [h1, h2, h3]; ring

lemma genBinom_add_eq_prod {L : Type*} [Field L] (x : L) (N m : ℕ) (hm : m ≤ N) :
    genBinom (x + (N : L)) m =
      (∏ t ∈ range m, (x + (N - m + 1 : ℕ) + (t : L))) / (m.factorial : L) := by
  unfold genBinom
  congr 1
  rw [← prod_range_reflect]
  refine prod_congr rfl fun r hr => ?_
  have hr' : r < m := mem_range.mp hr
  have hcast : ((m - 1 - r : ℕ) : L) = (m : L) - 1 - (r : L) := by
    have : m - 1 - r + (r + 1) = m := by omega
    have h1 : ((m - 1 - r + (r + 1) : ℕ) : L) = (m : L) := congrArg (Nat.cast : ℕ → L) this
    push_cast at h1; linear_combination h1
  have hcast2 : ((N - m + 1 : ℕ) : L) = (N : L) - (m : L) + 1 := by
    have : N - m + m = N := by omega
    have h1 : ((N - m + m : ℕ) : L) = (N : L) := congrArg (Nat.cast : ℕ → L) this
    push_cast at h1 ⊢; linear_combination h1
  rw [hcast, hcast2]; ring

lemma prod_range_add_one_split {L : Type*} [Field L] (x : L) (N h : ℕ) (hh : h ≤ N) :
    ∏ t ∈ range N, (x + 1 + (t : L)) =
      (∏ t ∈ range h, (x + 1 + (t : L))) *
      (∏ t ∈ range (N - h), (x + (h + 1 : ℕ) + (t : L))) := by
  have hN : N = h + (N - h) := by omega
  conv_lhs => rw [hN, prod_range_add]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  push_cast; ring

/-- **Exact Signed Cancellation Lemma**: for `d = ± k` (`k ≥ 1`), `α ∉ ℚ`, and `h ≤ N`,
`ω_k * N! / ∏_{r=0}^N (d α + h - r)` equals
`(-1)^(N - h) * sgn(d) * C(d α + N, N - h) * C(-d α + N, h) / C(N, h)`. -/
theorem omegaK_mul_fact_div_block {L : Type*} [Field L] [CharZero L]
    (k N h : ℕ) (hk : 0 < k) (hh : h ≤ N) (s : ℤ) (hs : s = 1 ∨ s = -1)
    {α : L} (hirr : ∀ q : ℚ, (q : L) ≠ α) :
    let d : L := (s : L) * (k : L)
    omegaK k N α * (N.factorial : L) / (∏ r ∈ range (N + 1), (d * α + (h : L) - (r : L))) =
      (-1 : L) ^ (N - h) * (s : L) *
        (genBinom (d * α + (N : L)) (N - h) * genBinom (-d * α + (N : L)) h) /
        (N.choose h : L) := by
  intro d
  have hfact_ne : (N.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hhfact_ne : (h.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
  have hnhfact_ne : ((N - h).factorial : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - h))
  have hch_ne : (N.choose h : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hh).ne'
  have hch_fact : (N.choose h : L) * (h.factorial : L) * ((N - h).factorial : L) = (N.factorial : L) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hh
  have hs_sq : (s : L) * (s : L) = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hblock_ne : ∏ r ∈ range (N + 1), (d * α + (h : L) - (r : L)) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro r _ h0
    have hd_ne : d ≠ 0 := by
      rcases hs with rfl | rfl
      · simp [d, hk.ne']
      · simp [d, hk.ne']
    apply hirr (((r : ℚ) - (h : ℚ)) / ((s : ℚ) * (k : ℚ)))
    push_cast
    rw [div_eq_iff hd_ne]
    linear_combination -h0
  -- Rewrite omegaK using d and -d (since {d, -d} = {k, -k})
  have homega_d : omegaK k N α =
      (s : L) * (genBinom (d * α + (N : L)) N * (d * α) * genBinom (-d * α + (N : L)) N) := by
    unfold omegaK
    rcases hs with rfl | rfl
    · simp [d]
    · simp [d]; ring
  rw [homega_d, prod_range_succ_block (d * α) N h hh]
  rw [genBinom_add_eq_prod (d * α) N N le_rfl,
      genBinom_add_eq_prod (-d * α) N N le_rfl,
      genBinom_add_eq_prod (d * α) N (N - h) (Nat.sub_le N h),
      genBinom_add_eq_prod (-d * α) N h hh]
  have hNsub : N - (N - h) = h := Nat.sub_sub_self hh
  simp only [Nat.sub_self, zero_add, Nat.cast_one, hNsub]
  rw [prod_range_add_one_split (d * α) N h hh,
      prod_range_add_one_split (-d * α) N (N - h) (Nat.sub_le N h)]
  have hsub2 : N - (N - h) = h := Nat.sub_sub_self hh
  rw [hsub2]
  -- Now cancel the common products!
  rw [div_eq_div_iff (by rw [← prod_range_succ_block (d * α) N h hh]; exact hblock_ne) hch_ne]
  have hneg1sq : ((-1 : L) ^ (N - h)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp [hfact_ne, hhfact_ne, hnhfact_ne, hch_ne]
  rw [hneg1sq, ← hch_fact]
  ring

/-- Exact factorization of `Ω_{M,N}(α) * c_{i,h}` into `± C(N,h)^(1 - 2M)` times `2M` matched
products `C(d α + N, N - h) * C(-d α + N, h)` and `M` leftover `ω_k` factors. -/
theorem Omega_mul_lagrangeCoeff_eq {L : Type*} [Field L] [CharZero L]
    (M N : ℕ) (hM : 1 ≤ M) {α : L} (hirr : ∀ q : ℚ, (q : L) ≠ α)
    (p : Fin (2 * M + 1) × Fin (N + 1)) :
    let i := p.1.val
    let h := p.2.val
    let lo := min i (2 * M - i)
    let hi := max i (2 * M - i)
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (N.choose h : L) ^ (2 * M - 1) * (Omega M N α * lagrangeCoeff M N α p) =
        (ε : L) *
          (∏ k ∈ Icc 1 i,
            genBinom ((k : L) * α + (N : L)) (N - h) * genBinom (-(k : L) * α + (N : L)) h) *
          (∏ k ∈ Icc 1 (2 * M - i),
            genBinom (-(k : L) * α + (N : L)) (N - h) * genBinom ((k : L) * α + (N : L)) h) *
          (∏ k ∈ Icc (lo + 1) M, omegaK k N α) *
          (∏ k ∈ Icc (hi + 1) (2 * M), omegaK k N α) := by
  intro i h lo hi
  have hi_le : i ≤ 2 * M := Nat.lt_succ_iff.mp p.1.isLt
  have hh_le : h ≤ N := Nat.lt_succ_iff.mp p.2.isLt
  have hlo_le_M : lo ≤ M := by simp only [lo]; omega
  have hhi_le_2M : hi ≤ 2 * M := by simp only [hi]; omega
  have hfact_ne : (N.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hhfact_ne : (h.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
  have hnhfact_ne : ((N - h).factorial : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - h))
  have hch_ne : (N.choose h : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hh_le).ne'
  -- Step 1: Split ∏_{q ≠ p} (nodeVal p - nodeVal q) into same-block (j = p.1) and other blocks (j ≠ p.1)
  have hsame : ∏ r ∈ (univ : Finset (Fin (N + 1))).erase p.2, ((h : L) - (r.val : L)) =
      (-1 : L) ^ (N - h) * (h.factorial : L) * ((N - h).factorial : L) := by
    have h1 : ∏ r ∈ (univ : Finset (Fin (N + 1))).erase p.2, ((h : L) - (r.val : L)) =
        (∏ r ∈ (range (N + 1)).erase h, ((h : L) - (r : L))) := by
      refine prod_nbij (fun r => r.val) ?_ ?_ ?_ ?_
      · intro r hr
        rw [mem_erase] at hr ⊢
        exact ⟨fun h0 => hr.1 (Fin.ext h0), mem_range.mpr r.isLt⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro r hr
        rw [mem_coe, mem_erase, mem_range] at hr
        exact ⟨⟨r, hr.2⟩, mem_coe.mpr (mem_erase.mpr ⟨fun h0 => hr.1 (congrArg Fin.val h0), mem_univ _⟩), rfl⟩
      · intro _ _; rfl
    rw [h1]
    have hsplit : (range (N + 1)).erase h = range h ∪ Ico (h + 1) (N + 1) := by
      ext r; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range h) (Ico (h + 1) (N + 1)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2; simp only [mem_range, mem_Ico] at hr1 hr2; omega
    rw [hsplit, prod_union hdisj]
    have hleft : ∏ r ∈ range h, ((h : L) - (r : L)) = (h.factorial : L) := by
      have := prod_range_sub_eq_falling (0 : L) h
      simp only [zero_add] at this
      rw [this]
      induction h with
      | zero => simp
      | succ m ih => rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, ih]; push_cast; ring
    have hright : ∏ r ∈ Ico (h + 1) (N + 1), ((h : L) - (r : L)) =
        (-1 : L) ^ (N - h) * ((N - h).factorial : L) := by
      have hbi : ∏ r ∈ Ico (h + 1) (N + 1), ((h : L) - (r : L)) =
          ∏ t ∈ range (N - h), (-1 : L) * ((t : L) + 1) := by
        refine prod_nbij (fun r => r - (h + 1)) ?_ ?_ ?_ ?_
        · intro r hr; simp only [mem_Ico, mem_range] at hr ⊢; omega
        · intro a ha b hb hab; simp only [mem_coe, mem_Ico] at ha hb; dsimp only at hab; omega
        · intro t ht; simp only [mem_coe, mem_range] at ht
          exact ⟨h + 1 + t, mem_coe.mpr (mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro r hr; simp only [mem_Ico] at hr
          have : r = h + 1 + (r - (h + 1)) := by omega
          have hc : (r : L) = (h : L) + 1 + ((r - (h + 1) : ℕ) : L) := by
            have h' := congrArg (Nat.cast : ℕ → L) this
            push_cast at h'; exact h'
          rw [hc]; ring
      rw [hbi, prod_mul_distrib, prod_const, card_range]
      congr 1
      induction (N - h) with
      | zero => simp
      | succ m ih => rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, ih]; push_cast; ring
    rw [hleft, hright]; ring
  -- Step 2: Factor ∏_{q ≠ p} (nodeVal p - nodeVal q) across j = p.1, j < p.1, j > p.1
  have hden_split :
      ∏ q ∈ (univ : Finset (Fin (2 * M + 1) × Fin (N + 1))).erase p,
        (nodeVal M N α p - nodeVal M N α q) =
      ((-1 : L) ^ (N - h) * (h.factorial : L) * ((N - h).factorial : L)) *
      (∏ k ∈ Icc 1 i, ∏ r ∈ range (N + 1), ((k : L) * α + (h : L) - (r : L))) *
      (∏ k ∈ Icc 1 (2 * M - i), ∏ r ∈ range (N + 1), (-(k : L) * α + (h : L) - (r : L))) := by
    have h1 : (univ : Finset (Fin (2 * M + 1) × Fin (N + 1))).erase p =
        ({p.1} ×ˢ (univ : Finset (Fin (N + 1))).erase p.2) ∪
        ((univ : Finset (Fin (2 * M + 1))).erase p.1 ×ˢ (univ : Finset (Fin (N + 1)))) := by
      rcases p with ⟨p1, p2⟩
      ext ⟨j, r⟩
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_product, mem_singleton]
      by_cases hj : j = p1 <;> simp [hj]
    have hdisj : Disjoint ({p.1} ×ˢ (univ : Finset (Fin (N + 1))).erase p.2)
        ((univ : Finset (Fin (2 * M + 1))).erase p.1 ×ˢ (univ : Finset (Fin (N + 1)))) := by
      rw [Finset.disjoint_left]
      intro ⟨j, r⟩ h1 h2
      simp only [mem_product, mem_singleton, mem_erase] at h1 h2
      exact h2.1.1 h1.1
    rw [h1, prod_union hdisj, prod_product, prod_singleton, prod_product]
    have hfirst : ∏ r ∈ (univ : Finset (Fin (N + 1))).erase p.2,
        (nodeVal M N α p - nodeVal M N α (p.1, r)) =
        (-1 : L) ^ (N - h) * (h.factorial : L) * ((N - h).factorial : L) := by
      rw [← hsame]
      refine prod_congr rfl fun r _ => ?_
      simp [nodeVal, h]
    have hsecond : ∏ j ∈ (univ : Finset (Fin (2 * M + 1))).erase p.1,
        ∏ r : Fin (N + 1), (nodeVal M N α p - nodeVal M N α (j, r)) =
        (∏ k ∈ Icc 1 i, ∏ r ∈ range (N + 1), ((k : L) * α + (h : L) - (r : L))) *
        (∏ k ∈ Icc 1 (2 * M - i), ∏ r ∈ range (N + 1), (-(k : L) * α + (h : L) - (r : L))) := by
      have herase : (univ : Finset (Fin (2 * M + 1))).erase p.1 =
          (univ.filter fun j : Fin (2 * M + 1) => j.val < i) ∪
          (univ.filter fun j : Fin (2 * M + 1) => i < j.val) := by
        ext j; simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and, i]
        constructor
        · intro hne
          have : j.val ≠ p.1.val := fun e => hne (Fin.ext e)
          omega
        · intro hor heq; subst heq; omega
      have hdisj2 : Disjoint (univ.filter fun j : Fin (2 * M + 1) => j.val < i)
          (univ.filter fun j : Fin (2 * M + 1) => i < j.val) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_filter] at h1 h2; omega
      rw [herase, prod_union hdisj2]
      congr 1
      · refine prod_nbij (fun j : Fin (2 * M + 1) => i - j.val) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_filter, mem_Icc] at hj ⊢; omega
        · intro a ha b hb hab; simp only [mem_coe, mem_filter] at ha hb; dsimp only at hab; exact Fin.ext (by omega)
        · intro k hk; simp only [mem_coe, mem_Icc] at hk
          exact ⟨⟨i - k, by omega⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩), by dsimp only; omega⟩
        · intro j hj; simp only [mem_filter] at hj
          refine prod_nbij (fun r : Fin (N + 1) => r.val)
            (fun r _ => mem_range.mpr r.isLt)
            (fun _ _ _ _ e => Fin.ext e)
            (fun r hr => ⟨⟨r, mem_range.mp (mem_coe.mp hr)⟩, mem_coe.mpr (mem_univ _), rfl⟩) fun r _ => ?_
          have hsub : ((i - j.val : ℕ) : L) = (i : L) - (j.val : L) := by
            have : i - j.val + j.val = i := by omega
            have hc : ((i - j.val + j.val : ℕ) : L) = (i : L) := congrArg (Nat.cast : ℕ → L) this
            push_cast at hc; linear_combination hc
          simp only [nodeVal, i, h, hsub]; ring
      · refine prod_nbij (fun j : Fin (2 * M + 1) => j.val - i) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_filter, mem_Icc] at hj ⊢; omega
        · intro a ha b hb hab; simp only [mem_coe, mem_filter] at ha hb; dsimp only at hab; exact Fin.ext (by omega)
        · intro k hk; simp only [mem_coe, mem_Icc] at hk
          exact ⟨⟨i + k, by omega⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩), by dsimp only; omega⟩
        · intro j hj; simp only [mem_filter] at hj
          refine prod_nbij (fun r : Fin (N + 1) => r.val)
            (fun r _ => mem_range.mpr r.isLt)
            (fun _ _ _ _ e => Fin.ext e)
            (fun r hr => ⟨⟨r, mem_range.mp (mem_coe.mp hr)⟩, mem_coe.mpr (mem_univ _), rfl⟩) fun r _ => ?_
          have hsub : ((j.val - i : ℕ) : L) = (j.val : L) - (i : L) := by
            have : j.val - i + i = j.val := by omega
            have hc : ((j.val - i + i : ℕ) : L) = (j.val : L) := congrArg (Nat.cast : ℕ → L) this
            push_cast at hc; linear_combination hc
          simp only [nodeVal, i, h, hsub]; ring
    rw [hfirst, hsecond]; ring
  -- Step 3: Split Omega = (∏_{1..lo} ω) * (∏_{lo+1..M} ω) * (∏_{1..hi} ω) * (∏_{hi+1..2M} ω)
  have hOm_split : Omega M N α =
      (∏ k ∈ Icc 1 i, omegaK k N α) * (∏ k ∈ Icc 1 (2 * M - i), omegaK k N α) *
      (∏ k ∈ Icc (lo + 1) M, omegaK k N α) * (∏ k ∈ Icc (hi + 1) (2 * M), omegaK k N α) := by
    have split_Icc : ∀ (a b : ℕ), a ≤ b →
        ∏ k ∈ Icc 1 b, omegaK k N α =
          (∏ k ∈ Icc 1 a, omegaK k N α) * (∏ k ∈ Icc (a + 1) b, omegaK k N α) := by
      intro a b hab
      have hu : Icc 1 b = Icc 1 a ∪ Icc (a + 1) b := by ext k; simp only [mem_Icc, mem_union]; omega
      have hd : Disjoint (Icc 1 a) (Icc (a + 1) b) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
      rw [hu, prod_union hd]
    unfold Omega
    rw [split_Icc lo M hlo_le_M, split_Icc hi (2 * M) hhi_le_2M]
    have hpair : (∏ k ∈ Icc 1 lo, omegaK k N α) * (∏ k ∈ Icc 1 hi, omegaK k N α) =
        (∏ k ∈ Icc 1 i, omegaK k N α) * (∏ k ∈ Icc 1 (2 * M - i), omegaK k N α) := by
      by_cases hle : i ≤ 2 * M - i
      · simp only [lo, hi, min_eq_left hle, max_eq_right hle]
      · push Not at hle
        simp only [lo, hi, min_eq_right hle.le, max_eq_left hle.le, mul_comm]
    calc ((∏ k ∈ Icc 1 lo, omegaK k N α) * ∏ k ∈ Icc (lo + 1) M, omegaK k N α) *
          ((∏ k ∈ Icc 1 hi, omegaK k N α) * ∏ k ∈ Icc (hi + 1) (2 * M), omegaK k N α)
        = ((∏ k ∈ Icc 1 lo, omegaK k N α) * ∏ k ∈ Icc 1 hi, omegaK k N α) *
          (∏ k ∈ Icc (lo + 1) M, omegaK k N α) * (∏ k ∈ Icc (hi + 1) (2 * M), omegaK k N α) := by ring
      _ = _ := by rw [hpair]
  -- Step 4: Match each ω_k with its block denominator via omegaK_mul_fact_div_block!
  have hpow_split : (N.factorial : L) ^ (2 * M + 1) =
      (N.factorial : L) * (∏ _k ∈ Icc 1 i, (N.factorial : L)) *
      (∏ _k ∈ Icc 1 (2 * M - i), (N.factorial : L)) := by
    rw [prod_const, prod_const, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel,
      ← pow_succ', ← pow_add, show i + 1 + (2 * M - i) = 2 * M + 1 by omega]
  have hmatch1 : (∏ k ∈ Icc 1 i, omegaK k N α) * (∏ _k ∈ Icc 1 i, (N.factorial : L)) /
      (∏ k ∈ Icc 1 i, ∏ r ∈ range (N + 1), ((k : L) * α + (h : L) - (r : L))) =
      (-1 : L) ^ ((N - h) * i) *
        (∏ k ∈ Icc 1 i,
          genBinom ((k : L) * α + (N : L)) (N - h) * genBinom (-(k : L) * α + (N : L)) h) /
        (N.choose h : L) ^ i := by
    rw [← prod_mul_distrib, ← prod_div_distrib]
    have hcongr : ∀ k ∈ Icc 1 i,
        omegaK k N α * (N.factorial : L) / (∏ r ∈ range (N + 1), ((k : L) * α + (h : L) - (r : L))) =
        (-1 : L) ^ (N - h) *
          (genBinom ((k : L) * α + (N : L)) (N - h) * genBinom (-(k : L) * α + (N : L)) h) /
          (N.choose h : L) := by
      intro k hk
      have hk1 : 0 < k := (mem_Icc.mp hk).1
      have h := omegaK_mul_fact_div_block k N h hk1 hh_le 1 (Or.inl rfl) hirr
      simpa using h
    rw [prod_congr rfl hcongr, prod_div_distrib, prod_mul_distrib, prod_const, prod_const,
      Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul]
  have hmatch2 : (∏ k ∈ Icc 1 (2 * M - i), omegaK k N α) * (∏ _k ∈ Icc 1 (2 * M - i), (N.factorial : L)) /
      (∏ k ∈ Icc 1 (2 * M - i), ∏ r ∈ range (N + 1), (-(k : L) * α + (h : L) - (r : L))) =
      (-1 : L) ^ ((N - h + 1) * (2 * M - i)) *
        (∏ k ∈ Icc 1 (2 * M - i),
          genBinom (-(k : L) * α + (N : L)) (N - h) * genBinom ((k : L) * α + (N : L)) h) /
        (N.choose h : L) ^ (2 * M - i) := by
    rw [← prod_mul_distrib, ← prod_div_distrib]
    have hcongr : ∀ k ∈ Icc 1 (2 * M - i),
        omegaK k N α * (N.factorial : L) / (∏ r ∈ range (N + 1), (-(k : L) * α + (h : L) - (r : L))) =
        (-1 : L) ^ (N - h + 1) *
          (genBinom (-(k : L) * α + (N : L)) (N - h) * genBinom ((k : L) * α + (N : L)) h) /
          (N.choose h : L) := by
      intro k hk
      have hk1 : 0 < k := (mem_Icc.mp hk).1
      have h := omegaK_mul_fact_div_block k N h hk1 hh_le (-1) (Or.inr rfl) hirr
      simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg, pow_succ, mul_neg, mul_one] using h
    rw [prod_congr rfl hcongr, prod_div_distrib, prod_mul_distrib, prod_const, prod_const,
      Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul]
  have hsame_div : (N.factorial : L) /
      ((-1 : L) ^ (N - h) * (h.factorial : L) * ((N - h).factorial : L)) =
      (-1 : L) ^ (N - h) * (N.choose h : L) := by
    have hch_fact : (N.choose h : L) * (h.factorial : L) * ((N - h).factorial : L) = (N.factorial : L) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hh_le
    have hs2 : (-1 : L) ^ (N - h) * (-1 : L) ^ (N - h) = 1 := by rw [← mul_pow]; norm_num
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hhfact_ne) hnhfact_ne)]
    calc (N.factorial : L) = (N.choose h : L) * (h.factorial : L) * ((N - h).factorial : L) * 1 := by
          rw [hch_fact, mul_one]
      _ = (N.choose h : L) * (h.factorial : L) * ((N - h).factorial : L) *
            ((-1 : L) ^ (N - h) * (-1 : L) ^ (N - h)) := by rw [hs2]
      _ = (-1 : L) ^ (N - h) * (N.choose h : L) *
            ((-1 : L) ^ (N - h) * (h.factorial : L) * ((N - h).factorial : L)) := by ring
  -- Combine signs into ε ∈ {1, -1}
  set e : ℕ := (N - h) + (N - h) * i + (N - h + 1) * (2 * M - i)
  refine ⟨(-1 : ℤ) ^ e, ?_, ?_⟩
  · rcases Nat.even_or_odd e with ⟨m, hm⟩ | ⟨m, hm⟩
    · left; rw [hm, ← two_mul, pow_mul]; norm_num
    · right; rw [hm, pow_succ, pow_mul]; norm_num
  · rw [lagrangeCoeff, hOm_split, hpow_split, hden_split]
    have hcomb :
        ((∏ k ∈ Icc 1 i, omegaK k N α) * (∏ k ∈ Icc 1 (2 * M - i), omegaK k N α) *
          (∏ k ∈ Icc (lo + 1) M, omegaK k N α) * (∏ k ∈ Icc (hi + 1) (2 * M), omegaK k N α)) *
        ((N.factorial : L) * (∏ _k ∈ Icc 1 i, (N.factorial : L)) *
          (∏ _k ∈ Icc 1 (2 * M - i), (N.factorial : L)) /
          (((-1 : L) ^ (N - h) * (h.factorial : L) * ((N - h).factorial : L)) *
            (∏ k ∈ Icc 1 i, ∏ r ∈ range (N + 1), ((k : L) * α + (h : L) - (r : L))) *
            (∏ k ∈ Icc 1 (2 * M - i), ∏ r ∈ range (N + 1), (-(k : L) * α + (h : L) - (r : L))))) =
        ((N.factorial : L) / ((-1 : L) ^ (N - h) * (h.factorial : L) * ((N - h).factorial : L))) *
        ((∏ k ∈ Icc 1 i, omegaK k N α) * (∏ _k ∈ Icc 1 i, (N.factorial : L)) /
          (∏ k ∈ Icc 1 i, ∏ r ∈ range (N + 1), ((k : L) * α + (h : L) - (r : L)))) *
        ((∏ k ∈ Icc 1 (2 * M - i), omegaK k N α) * (∏ _k ∈ Icc 1 (2 * M - i), (N.factorial : L)) /
          (∏ k ∈ Icc 1 (2 * M - i), ∏ r ∈ range (N + 1), (-(k : L) * α + (h : L) - (r : L)))) *
        (∏ k ∈ Icc (lo + 1) M, omegaK k N α) * (∏ k ∈ Icc (hi + 1) (2 * M), omegaK k N α) := by
      ring
    rw [hcomb, hsame_div, hmatch1, hmatch2]
    have hch_cancel : (N.choose h : L) ^ (2 * M - 1) * (N.choose h : L) =
        (N.choose h : L) ^ i * (N.choose h : L) ^ (2 * M - i) := by
      rw [← pow_succ, ← pow_add, show 2 * M - 1 + 1 = i + (2 * M - i) by omega]
    have hch_i : (N.choose h : L) ^ i ≠ 0 := pow_ne_zero _ hch_ne
    have hch_2Mi : (N.choose h : L) ^ (2 * M - i) ≠ 0 := pow_ne_zero _ hch_ne
    have hsign_cast : (((-1 : ℤ) ^ e : ℤ) : L) =
        (-1 : L) ^ (N - h) * (-1 : L) ^ ((N - h) * i) * (-1 : L) ^ ((N - h + 1) * (2 * M - i)) := by
      push_cast; simp only [e, pow_add]
    rw [hsign_cast]
    set P1 : L := ∏ k ∈ Icc 1 i,
      genBinom ((k : L) * α + (N : L)) (N - h) * genBinom (-(k : L) * α + (N : L)) h
    set P2 : L := ∏ k ∈ Icc 1 (2 * M - i),
      genBinom (-(k : L) * α + (N : L)) (N - h) * genBinom ((k : L) * α + (N : L)) h
    set Q1 : L := ∏ k ∈ Icc (lo + 1) M, omegaK k N α
    set Q2 : L := ∏ k ∈ Icc (hi + 1) (2 * M), omegaK k N α
    have hpull :
        (N.choose h : L) ^ (2 * M - 1) *
          (((-1 : L) ^ (N - h) * (N.choose h : L)) *
            (((-1 : L) ^ ((N - h) * i) * P1) / (N.choose h : L) ^ i) *
            (((-1 : L) ^ ((N - h + 1) * (2 * M - i)) * P2) / (N.choose h : L) ^ (2 * M - i)) *
            Q1 * Q2) =
        (((N.choose h : L) ^ (2 * M - 1) * (N.choose h : L)) /
          ((N.choose h : L) ^ i * (N.choose h : L) ^ (2 * M - i))) *
        ((-1 : L) ^ (N - h) * (-1 : L) ^ ((N - h) * i) * (-1 : L) ^ ((N - h + 1) * (2 * M - i)) *
          P1 * P2 * Q1 * Q2) := by
      ring
    rw [hpull, hch_cancel, div_self (mul_ne_zero hch_i hch_2Mi), one_mul]

end EffectivePCurvature
end
