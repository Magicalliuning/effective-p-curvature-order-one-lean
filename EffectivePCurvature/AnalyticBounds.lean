module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.NumberTheory.Chebyshev
public import EffectivePCurvature.LagrangePade
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Estimates for Effective Kronecker (`arXiv:2510.00892v4` §4.1.2 & §4.2)

Proves:
1. Robbins' sharp Stirling upper bound `n! ≤ √(2 π n) * (n / e)^n * exp(1 / (12 n))`.
2. `lem:ANMfactorialbound`: upper bound on `g_σ = N!^(2M+1) / σ!`.
3. `lem:Omegabound`: Euler sine-product upper bound on `‖Ω_{M,N}(α)‖` for `‖α‖ ≤ B`, `N ≥ 4MB`.
4. `lem:Mpower2` & `prop:smaller1`: explicit positivity/negativity showing `X(M)^N Y(M,N) Z(M,N) < 1`
   for any `C₀ ≥ 2.826`, `r_n ≥ 1`, `δ ≥ 1`, `B ≥ 1`, `M = ⌈C₀ r_n^3 δ^3⌉`, `N = ⌈6.076 B M⌉`.
5. Unconditional Chebyshev bound `(Chebyshev.lcmUpto N : ℝ) ≤ 18 ^ N` directly from Mathlib.
-/

@[expose] public section

noncomputable section
namespace EffectivePCurvature

open Real Finset Filter Topology

/-- `u₁(M) = ∑_{k=1}^{2M} k + ∑_{k=1}^M k = (5/2) M^2 + (3/2) M`. -/
def u1 (M : ℕ) : ℝ := (5 / 2 : ℝ) * (M : ℝ) ^ 2 + (3 / 2 : ℝ) * (M : ℝ)

/-- `u₂(M) = ∑_{k=1}^{2M} k^2 + ∑_{k=1}^M k^2 = 3 M^3 + (5/2) M^2 + (1/2) M`. -/
def u2 (M : ℕ) : ℝ := 3 * (M : ℝ) ^ 3 + (5 / 2 : ℝ) * (M : ℝ) ^ 2 + (1 / 2 : ℝ) * (M : ℝ)

lemma sum_Icc_nat_eq (n : ℕ) :
    (∑ k ∈ Icc 1 n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos n), ih]
    push_cast; ring

lemma sum_Icc_sq_eq (n : ℕ) :
    (∑ k ∈ Icc 1 n, ((k : ℝ) ^ 2)) = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos n), ih]
    push_cast; ring

lemma sum_u1_eq (M : ℕ) :
    (∑ k ∈ Icc 1 M, (k : ℝ)) + (∑ k ∈ Icc 1 (2 * M), (k : ℝ)) = u1 M := by
  rw [sum_Icc_nat_eq, sum_Icc_nat_eq, u1]
  push_cast; ring

lemma sum_u2_eq (M : ℕ) :
    (∑ k ∈ Icc 1 M, (k : ℝ) ^ 2) + (∑ k ∈ Icc 1 (2 * M), (k : ℝ) ^ 2) = u2 M := by
  rw [sum_Icc_sq_eq, sum_Icc_sq_eq, u2]
  push_cast; ring

/-! ### Part 1: Robbins' Sharp Stirling Upper Bound & `lem:ANMfactorialbound` -/

/-- Robbins' sharp upper bound `n! ≤ √(2 π n) * (n / e)^n * exp(1 / (12 n))` for `n ≥ 1`,
proved directly from Mathlib's `Stirling.log_stirlingSeq_sdiff_le` and `tendsto_stirlingSeq_sqrt_pi`. -/
theorem factorial_le_stirling_robbins {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hst_pos : ∀ k : ℕ, 1 ≤ k → 0 < Stirling.stirlingSeq k := fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact Stirling.stirlingSeq'_pos m
  -- Telescope log(stirlingSeq n) - log(stirlingSeq (n + m)) ≤ 1/(12 n)
  have htele : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m)) ≤
        1 / (12 * (n : ℝ)) := by
    intro m
    let f : ℕ → ℝ := fun k => Real.log (Stirling.stirlingSeq (n + k))
    let g : ℕ → ℝ := fun k => 1 / (12 * ((n + k : ℕ) : ℝ))
    have hstep : ∀ k ∈ range m, f k - f (k + 1) ≤ g k - g (k + 1) := by
      intro k _
      have h1 := Stirling.log_stirlingSeq_sdiff_le (n + k)
      have hnk : (0 : ℝ) < (n + k : ℕ) := Nat.cast_pos.mpr (by omega)
      have hnk1 : (0 : ℝ) < ((n + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff : 1 / (12 * ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1)) =
          1 / (12 * ((n + k : ℕ) : ℝ)) - 1 / (12 * (((n + k + 1 : ℕ) : ℝ))) := by
        push_cast; field_simp; ring
      simpa only [f, g, Nat.add_assoc, hdiff] using h1
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    simp only [f, g, Nat.add_zero] at hsum
    have hg_nonneg : 0 ≤ 1 / (12 * ((n + m : ℕ) : ℝ)) := by positivity
    linarith
  -- Pass to limit m → ∞
  have hlim : Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq n) -
      Real.log (Stirling.stirlingSeq (n + m))) atTop
      (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
    have hshift : Tendsto (fun m : ℕ => Stirling.stirlingSeq (n + m)) atTop (𝓝 (Real.sqrt Real.pi)) := by
      have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n)
      simpa [Function.comp_def, Nat.add_comm] using h1
    have hlog : Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq (n + m))) atTop
        (𝓝 (Real.log (Real.sqrt Real.pi))) :=
      (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp hshift
    exact tendsto_const_nhds.sub hlog
  have hlog_le : Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤
      1 / (12 * (n : ℝ)) :=
    le_of_tendsto hlim (Eventually.of_forall htele)
  have hst_le : Stirling.stirlingSeq n ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) := by
    have h1 : Real.log (Stirling.stirlingSeq n) ≤
        Real.log (Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ)))) := by
      rw [Real.log_mul (Real.sqrt_pos.mpr Real.pi_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
    exact (Real.log_le_log_iff (hst_pos n hn) (by positivity)).mp h1
  unfold Stirling.stirlingSeq at hst_le
  have hden_pos : 0 < Real.sqrt (2 * n) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hmul := (div_le_iff₀ hden_pos).mp hst_le
  have hsq : Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ)) = Real.sqrt (2 * Real.pi * n) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
  calc (n.factorial : ℝ)
      ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (n : ℝ))) *
          (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := hmul
    _ = (Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ))) *
          ((n : ℝ) / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ))) := by ring
    _ = Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
          Real.exp (1 / (12 * (n : ℝ))) := by rw [hsq]

/-- **`lem:ANMfactorialbound` (`arXiv:2510.00892v4`)**: sharp upper bound on
`g_σ = N!^(2M+1) / σ!` where `σ = (2M+1)N + 2M`. -/
theorem gSigma_upper_bound {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ((N.factorial : ℝ) ^ (2 * M + 1)) / ((sigma M N).factorial : ℝ) <
      ((2 * M + 1 : ℝ) ^ (-(((2 * M + 1) * N : ℕ) : ℝ))) *
      ((N : ℝ) ^ (-(M : ℝ))) *
      ((2 * M + 1 : ℝ) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2)) *
      (2 * Real.pi * Real.exp 2) ^ M *
      Real.exp (((M : ℝ) + 1) / (6 * (N : ℝ))) := by
  set s : ℕ := sigma M N
  have hs_gt : (2 * M + 1) * N < s := by simp [s, sigma]; omega
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h2M1_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have hMN_pos : (0 : ℝ) < (2 * (M : ℝ) + 1) * N := mul_pos h2M1_pos hN_pos
  have hs_gtR : (2 * (M : ℝ) + 1) * N < s := by exact_mod_cast hs_gt
  have hnum_le : (N.factorial : ℝ) ^ (2 * M + 1) ≤
      (Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N *
        Real.exp (1 / (12 * (N : ℝ)))) ^ (2 * M + 1) :=
    pow_le_pow_left₀ (by positivity) (factorial_le_stirling_robbins hN) _
  have hden_ge : Real.sqrt (2 * Real.pi * s) * ((s : ℝ) / Real.exp 1) ^ s ≤ (s.factorial : ℝ) :=
    Stirling.le_factorial_stirling s
  have hden_lt : Real.sqrt (2 * Real.pi * ((2 * (M : ℝ) + 1) * N)) *
      (((2 * (M : ℝ) + 1) * N) / Real.exp 1) ^ s <
      Real.sqrt (2 * Real.pi * s) * ((s : ℝ) / Real.exp 1) ^ s := by
    have h1 : Real.sqrt (2 * Real.pi * ((2 * (M : ℝ) + 1) * N)) < Real.sqrt (2 * Real.pi * s) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith [Real.pi_pos])
    have h2 : (((2 * (M : ℝ) + 1) * N) / Real.exp 1) ^ s < ((s : ℝ) / Real.exp 1) ^ s :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_right hs_gtR (Real.exp_pos 1)) (by positivity) (by omega)
    exact mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  have hdiv_lt : ((N.factorial : ℝ) ^ (2 * M + 1)) / (s.factorial : ℝ) <
      (Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N *
        Real.exp (1 / (12 * (N : ℝ)))) ^ (2 * M + 1) /
      (Real.sqrt (2 * Real.pi * ((2 * (M : ℝ) + 1) * N)) *
        (((2 * (M : ℝ) + 1) * N) / Real.exp 1) ^ s) := by
    calc ((N.factorial : ℝ) ^ (2 * M + 1)) / (s.factorial : ℝ)
        ≤ (Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N *
            Real.exp (1 / (12 * (N : ℝ)))) ^ (2 * M + 1) / (s.factorial : ℝ) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ < _ := div_lt_div_of_pos_left (by positivity) (by positivity) (lt_of_lt_of_le hden_lt hden_ge)
  -- Simplify the RHS of hdiv_lt and use (2M+1)/(12N) < (M+1)/(6N)
  have hexp_le : (Real.exp (1 / (12 * (N : ℝ)))) ^ (2 * M + 1) ≤
      Real.exp (((M : ℝ) + 1) / (6 * (N : ℝ))) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : ((2 * M + 1 : ℕ) : ℝ) * (1 / (12 * (N : ℝ))) ≤ ((M : ℝ) + 1) / (6 * (N : ℝ)) := by
      push_cast
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact this
  refine lt_of_lt_of_le hdiv_lt ?_
  -- Exact algebraic identity on the main factors
  set E : ℝ := Real.exp (1 / (12 * (N : ℝ))) ^ (2 * M + 1)
  have hsq_num : (Real.sqrt (2 * Real.pi * N)) ^ (2 * M + 1) =
      (2 * Real.pi * N) ^ M * Real.sqrt (2 * Real.pi * N) := by
    rw [pow_succ, pow_mul, Real.sq_sqrt (by positivity)]
  have hsq_den : Real.sqrt (2 * Real.pi * ((2 * (M : ℝ) + 1) * N)) =
      Real.sqrt (2 * Real.pi * N) * Real.sqrt (2 * (M : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hs_def : s = (2 * M + 1) * N + 2 * M := rfl
  have hnum_rw : (Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N *
      Real.exp (1 / (12 * (N : ℝ)))) ^ (2 * M + 1) =
      (2 * Real.pi) ^ M * (N : ℝ) ^ M * Real.sqrt (2 * Real.pi * N) *
        ((N : ℝ) ^ ((2 * M + 1) * N) / (Real.exp 1) ^ ((2 * M + 1) * N)) * E := by
    rw [mul_pow, mul_pow, hsq_num, mul_pow, mul_pow, ← pow_mul, mul_comm N (2 * M + 1), div_pow]
  have hden_rw : Real.sqrt (2 * Real.pi * ((2 * (M : ℝ) + 1) * N)) *
      (((2 * (M : ℝ) + 1) * N) / Real.exp 1) ^ s =
      Real.sqrt (2 * Real.pi * N) * Real.sqrt (2 * (M : ℝ) + 1) *
        ((2 * (M : ℝ) + 1) ^ ((2 * M + 1) * N) *
          ((N : ℝ) ^ ((2 * M + 1) * N) / (Real.exp 1) ^ ((2 * M + 1) * N)) *
          ((2 * (M : ℝ) + 1) ^ (2 * M) *
            ((N : ℝ) ^ M * (N : ℝ) ^ M / (Real.exp 1) ^ (2 * M)))) := by
    rw [hsq_den, hs_def, pow_add, div_pow, div_pow, mul_pow, mul_pow]
    have hN2M : (N : ℝ) ^ (2 * M) = (N : ℝ) ^ M * (N : ℝ) ^ M := by rw [two_mul, pow_add]
    rw [hN2M]; ring
  rw [hnum_rw, hden_rw]
  -- Convert negative rpow on RHS to inverse natural powers and sqrt
  have hrp1 : (2 * (M : ℝ) + 1) ^ (-(((2 * M + 1) * N : ℕ) : ℝ)) =
      ((2 * (M : ℝ) + 1) ^ ((2 * M + 1) * N))⁻¹ := by
    rw [Real.rpow_neg h2M1_pos.le, Real.rpow_natCast]
  have hrp2 : (N : ℝ) ^ (-(M : ℝ)) = ((N : ℝ) ^ M)⁻¹ := by
    rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast]
  have hrp3 : (2 * (M : ℝ) + 1) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2) =
      ((2 * (M : ℝ) + 1) ^ (2 * M) * Real.sqrt (2 * (M : ℝ) + 1))⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add h2M1_pos, Real.rpow_neg h2M1_pos.le, Real.rpow_natCast,
        Real.rpow_neg h2M1_pos.le, ← Real.sqrt_eq_rpow, mul_inv]
  rw [hrp1, hrp2, hrp3]
  have he2 : (Real.exp 2) ^ M = (Real.exp 1) ^ (2 * M) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2pie : (2 * Real.pi * Real.exp 2) ^ M = (2 * Real.pi) ^ M * (Real.exp 2) ^ M := by
    rw [mul_pow]
  rw [h2pie, he2]
  have hsqrt_ne : Real.sqrt (2 * Real.pi * N) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt2M_ne : Real.sqrt (2 * (M : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h2M1_pos).ne'
  have hNM_ne : (N : ℝ) ^ M ≠ 0 := pow_ne_zero M hN_pos.ne'
  have hN_pow_ne : (N : ℝ) ^ ((2 * M + 1) * N) ≠ 0 := pow_ne_zero _ hN_pos.ne'
  have he_pow_ne : (Real.exp 1) ^ ((2 * M + 1) * N) ≠ 0 := pow_ne_zero _ (Real.exp_pos 1).ne'
  have he_2M_ne : (Real.exp 1) ^ (2 * M) ≠ 0 := pow_ne_zero _ (Real.exp_pos 1).ne'
  have h2M1_pow_ne : (2 * (M : ℝ) + 1) ^ ((2 * M + 1) * N) ≠ 0 := pow_ne_zero _ h2M1_pos.ne'
  have h2M1_2M_ne : (2 * (M : ℝ) + 1) ^ (2 * M) ≠ 0 := pow_ne_zero _ h2M1_pos.ne'
  calc (2 * Real.pi) ^ M * (N : ℝ) ^ M * Real.sqrt (2 * Real.pi * N) *
        ((N : ℝ) ^ ((2 * M + 1) * N) / (Real.exp 1) ^ ((2 * M + 1) * N)) * E /
        (Real.sqrt (2 * Real.pi * N) * Real.sqrt (2 * (M : ℝ) + 1) *
          ((2 * (M : ℝ) + 1) ^ ((2 * M + 1) * N) *
            ((N : ℝ) ^ ((2 * M + 1) * N) / (Real.exp 1) ^ ((2 * M + 1) * N)) *
            ((2 * (M : ℝ) + 1) ^ (2 * M) *
              ((N : ℝ) ^ M * (N : ℝ) ^ M / (Real.exp 1) ^ (2 * M)))))
      = ((2 * (M : ℝ) + 1) ^ ((2 * M + 1) * N))⁻¹ * ((N : ℝ) ^ M)⁻¹ *
          ((2 * (M : ℝ) + 1) ^ (2 * M) * Real.sqrt (2 * (M : ℝ) + 1))⁻¹ *
          ((2 * Real.pi) ^ M * (Real.exp 1) ^ (2 * M)) * E := by
        field_simp [hsqrt_ne, hsqrt2M_ne, hNM_ne, hN_pow_ne, he_pow_ne, he_2M_ne,
          h2M1_pow_ne, h2M1_2M_ne]
    _ ≤ _ := by gcongr

/-! ### Part 2: Euler Sine-Product Bound on `‖Ω_{M,N}(α)‖` (`lem:Omegabound`) -/

lemma norm_complex_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-z * Complex.I).re = z.im := by simp
    rw [hre]
    exact le_trans (le_abs_self _) (Complex.abs_im_le_norm z)
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (z * Complex.I).re = -z.im := by simp
    rw [hre]
    exact le_trans (neg_le_abs _) (Complex.abs_im_le_norm z)
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by
        simp
    _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / 2 := by linarith
    _ = Real.exp ‖z‖ := by ring

lemma neg_log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    -Real.log (1 - x) ≤ 4 * Real.log (4 / 3 : ℝ) * x := by
  -- Convexity of exp: exp(-4 log(4/3) x) ≤ (1 - 4x) * exp(0) + (4x) * exp(-log(4/3)) = 1 - x
  have hconv : Real.exp ((1 - 4 * x) * 0 + (4 * x) * (-Real.log (4 / 3 : ℝ))) ≤
      (1 - 4 * x) * Real.exp 0 + (4 * x) * Real.exp (-Real.log (4 / 3 : ℝ)) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) (by linarith) (by ring)
  have hexp34 : Real.exp (-Real.log (4 / 3 : ℝ)) = 3 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]; norm_num
  rw [Real.exp_zero, hexp34] at hconv
  have hrhs : (1 - 4 * x) * 1 + (4 * x) * (3 / 4 : ℝ) = 1 - x := by ring
  have hlhs : (1 - 4 * x) * 0 + (4 * x) * (-Real.log (4 / 3 : ℝ)) = -(4 * Real.log (4 / 3 : ℝ) * x) := by
    ring
  rw [hrhs, hlhs] at hconv
  have hlog : -(4 * Real.log (4 / 3 : ℝ) * x) ≤ Real.log (1 - x) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hconv
  linarith

lemma sum_inv_sq_tail_le (N m : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ Ico N (N + m), (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ≤ 1 / (N : ℝ) := by
  have hstep : ∀ j ∈ Ico N (N + m),
      (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans hN (mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    rw [div_sub_div _ _ hj_pos.ne' (by positivity : ((j : ℝ) + 1) ≠ 0)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hj_pos]
  have hsum := Finset.sum_le_sum hstep
  have htele : (∑ j ∈ Ico N (N + m), (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) =
      1 / (N : ℝ) - 1 / ((N + m : ℕ) : ℝ) := by
    clear hstep hsum
    induction m with
    | zero => simp
    | succ m ih =>
      have hle : N ≤ N + m := Nat.le_add_right N m
      rw [← Nat.add_assoc, sum_Ico_succ_top hle, ih]
      push_cast; ring
  rw [htele] at hsum
  have hlast : 0 ≤ 1 / ((N + m : ℕ) : ℝ) := by positivity
  linarith

lemma omegaK_eq_euler_partial (k N : ℕ) (z : ℂ) :
    omegaK k N z =
      ((k : ℂ) * z) * ∏ j ∈ range N, ((1 : ℂ) - ((k : ℂ) * z) ^ 2 / ((j : ℂ) + 1) ^ 2) := by
  unfold omegaK genBinom
  set w : ℂ := (k : ℂ) * z
  have h1 : ∏ r ∈ range N, (w + (N : ℂ) - (r : ℂ)) = ∏ j ∈ range N, (w + ((j : ℂ) + 1)) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have hj' : j < N := mem_range.mp hj
    have hc : ((N - 1 - j : ℕ) : ℂ) = (N : ℂ) - 1 - (j : ℂ) := by
      have : N - 1 - j + (j + 1) = N := by omega
      have h : ((N - 1 - j + (j + 1) : ℕ) : ℂ) = (N : ℂ) := congrArg (Nat.cast : ℕ → ℂ) this
      push_cast at h; linear_combination h
    rw [hc]; ring
  have h2 : ∏ r ∈ range N, (-w + (N : ℂ) - (r : ℂ)) = ∏ j ∈ range N, (-w + ((j : ℂ) + 1)) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have hj' : j < N := mem_range.mp hj
    have hc : ((N - 1 - j : ℕ) : ℂ) = (N : ℂ) - 1 - (j : ℂ) := by
      have : N - 1 - j + (j + 1) = N := by omega
      have h : ((N - 1 - j + (j + 1) : ℕ) : ℂ) = (N : ℂ) := congrArg (Nat.cast : ℕ → ℂ) this
      push_cast at h; linear_combination h
    rw [hc]; ring
  have hfact : (N.factorial : ℂ) = ∏ j ∈ range N, ((j : ℂ) + 1) := by
    clear h1 h2
    induction N with
    | zero => simp
    | succ n ih => rw [Nat.factorial_succ, prod_range_succ, Nat.cast_mul, ih]; push_cast; ring
  have hfact_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [show -(k : ℂ) * z = -w by ring, h1, h2]
  have hprod : (∏ j ∈ range N, (w + ((j : ℂ) + 1))) * (∏ j ∈ range N, (-w + ((j : ℂ) + 1))) /
      ((N.factorial : ℂ) * (N.factorial : ℂ)) =
      ∏ j ∈ range N, ((1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2) := by
    rw [← prod_mul_distrib, hfact, ← prod_mul_distrib, ← prod_div_distrib]
    refine prod_congr rfl fun j _ => ?_
    have hj1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    field_simp [hj1]; ring
  calc (∏ j ∈ range N, (w + ((j : ℂ) + 1))) / (N.factorial : ℂ) * w *
        ((∏ j ∈ range N, (-w + ((j : ℂ) + 1))) / (N.factorial : ℂ))
      = w * ((∏ j ∈ range N, (w + ((j : ℂ) + 1))) * (∏ j ∈ range N, (-w + ((j : ℂ) + 1))) /
          ((N.factorial : ℂ) * (N.factorial : ℂ))) := by ring
    _ = w * ∏ j ∈ range N, ((1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2) := by rw [hprod]

lemma norm_omegaK_le {k N : ℕ} {B : ℝ} {z : ℂ} (hN : 1 ≤ N) (hB : 0 ≤ B)
    (hz : ‖z‖ ≤ B) (hNB : 2 * (k : ℝ) * B ≤ (N : ℝ)) :
    ‖omegaK k N z‖ ≤ (1 / Real.pi) *
      Real.exp (Real.pi * (k : ℝ) * B + 4 * Real.log (4 / 3 : ℝ) * ((k : ℝ) ^ 2 * B ^ 2 / (N : ℝ))) := by
  set w : ℂ := (k : ℂ) * z
  have hw_le : ‖w‖ ≤ (k : ℝ) * B := by
    simp only [w, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [omegaK_eq_euler_partial]
  -- Bound ‖π * w * ∏_{j<N} (1 - w^2/(j+1)^2)‖ via Complex.tendsto_euler_sin_prod
  let P : ℕ → ℂ := fun n => (Real.pi : ℂ) * w * ∏ j ∈ range n, ((1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2)
  have hlim : Tendsto (fun m : ℕ => ‖P (N + m)‖) atTop (𝓝 ‖Complex.sin ((Real.pi : ℂ) * w)‖) := by
    have hshift : Tendsto (fun m : ℕ => N + m) atTop atTop := by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat N
    exact (Complex.tendsto_euler_sin_prod w).norm.comp hshift
  have htail_lb : ∀ m : ℕ,
      ‖P N‖ * Real.exp (-(4 * Real.log (4 / 3 : ℝ) * ((k : ℝ) ^ 2 * B ^ 2 / (N : ℝ)))) ≤
        ‖P (N + m)‖ := by
    intro m
    have hsplit : P (N + m) = P N * ∏ j ∈ Ico N (N + m), ((1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2) := by
      simp only [P, mul_assoc]
      congr 2
      rw [range_eq_Ico, ← prod_Ico_consecutive _ (Nat.zero_le N) (Nat.le_add_right N m),
        ← range_eq_Ico]
    conv_rhs => rw [hsplit, norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hterm : ∀ j ∈ Ico N (N + m),
        Real.exp (-(4 * Real.log (4 / 3 : ℝ) * (((k : ℝ) * B) ^ 2 / ((j : ℝ) + 1) ^ 2))) ≤
          ‖(1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2‖ := by
      intro j hj
      have hjN : N ≤ j := (mem_Ico.mp hj).1
      have hj1 : (N : ℝ) < (j : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hjN
      set x : ℝ := ((k : ℝ) * B) ^ 2 / ((j : ℝ) + 1) ^ 2
      have hx0 : 0 ≤ x := by positivity
      have hx14 : x ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        have : 2 * ((k : ℝ) * B) ≤ (j : ℝ) + 1 := by linarith
        nlinarith [mul_nonneg (Nat.cast_nonneg k) hB]
      have hwnorm : ‖w ^ 2 / ((j : ℂ) + 1) ^ 2‖ ≤ x := by
        rw [norm_div, norm_pow, norm_pow]
        have hjn : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
          rw [show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
          push_cast; rfl
        rw [hjn]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw_le 2) (by positivity)
      have htri : 1 - x ≤ ‖(1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (w ^ 2 / ((j : ℂ) + 1) ^ 2)
        simp only [norm_one] at h
        linarith
      have hexp : Real.exp (-(4 * Real.log (4 / 3 : ℝ) * x)) ≤ 1 - x := by
        have hlog := neg_log_one_sub_le hx0 hx14
        have h1x : 0 < 1 - x := by linarith
        rw [← Real.exp_log h1x]
        exact Real.exp_le_exp.mpr (by linarith)
      exact le_trans hexp htri
    calc Real.exp (-(4 * Real.log (4 / 3 : ℝ) * ((k : ℝ) ^ 2 * B ^ 2 / (N : ℝ))))
        ≤ Real.exp (-(4 * Real.log (4 / 3 : ℝ) *
            (((k : ℝ) * B) ^ 2 * ∑ j ∈ Ico N (N + m), (1 : ℝ) / ((j : ℝ) + 1) ^ 2))) := by
          apply Real.exp_le_exp.mpr
          have hlog43 : 0 ≤ Real.log (4 / 3 : ℝ) := Real.log_nonneg (by norm_num)
          have htail := sum_inv_sq_tail_le N m hN
          have hmul := mul_le_mul_of_nonneg_left htail (sq_nonneg ((k : ℝ) * B))
          have hmul2 := mul_le_mul_of_nonneg_left hmul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hlog43)
          have hrew : ((k : ℝ) * B) ^ 2 * (1 / (N : ℝ)) = (k : ℝ) ^ 2 * B ^ 2 / (N : ℝ) := by ring
          rw [← hrew]; linarith
      _ = ∏ j ∈ Ico N (N + m),
            Real.exp (-(4 * Real.log (4 / 3 : ℝ) * (((k : ℝ) * B) ^ 2 / ((j : ℝ) + 1) ^ 2))) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∏ j ∈ Ico N (N + m), ‖(1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2‖ := by
          gcongr with j hj
          exact hterm j hj
  have hPN_le : ‖P N‖ * Real.exp (-(4 * Real.log (4 / 3 : ℝ) * ((k : ℝ) ^ 2 * B ^ 2 / (N : ℝ)))) ≤
      ‖Complex.sin ((Real.pi : ℂ) * w)‖ :=
    ge_of_tendsto hlim (Eventually.of_forall htail_lb)
  have hsin_le : ‖Complex.sin ((Real.pi : ℂ) * w)‖ ≤ Real.exp (Real.pi * (k : ℝ) * B) := by
    refine le_trans (norm_complex_sin_le_exp _) (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
    nlinarith [hw_le, hpi_pos]
  have hPN_norm : ‖P N‖ = Real.pi * ‖w * ∏ j ∈ range N, ((1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2)‖ := by
    simp only [P, mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
  rw [hPN_norm] at hPN_le
  have hfin : Real.pi * ‖w * ∏ j ∈ range N, ((1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2)‖ ≤
      Real.exp (Real.pi * (k : ℝ) * B + 4 * Real.log (4 / 3 : ℝ) * ((k : ℝ) ^ 2 * B ^ 2 / (N : ℝ))) := by
    rw [Real.exp_add]
    have h1 := le_trans hPN_le hsin_le
    rw [Real.exp_neg] at h1
    have hpos := Real.exp_pos (4 * Real.log (4 / 3 : ℝ) * ((k : ℝ) ^ 2 * B ^ 2 / (N : ℝ)))
    have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at h2
    exact h2
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hpi_pos]
  exact hfin

/-- **`lem:Omegabound` (`arXiv:2510.00892v4`)**: for any `z : ℂ` with `‖z‖ ≤ B` and `N ≥ 4 M B`,
`‖Ω_{M,N}(z)‖ ≤ π^(-3M) * exp(π B u₁(M) + 4 log(4/3) (B^2 / N) u₂(M))`. -/
theorem norm_Omega_le {M N : ℕ} {B : ℝ} {z : ℂ} (hN : 1 ≤ N) (hB : 0 ≤ B)
    (hz : ‖z‖ ≤ B) (hNB : 4 * (M : ℝ) * B ≤ (N : ℝ)) :
    ‖Omega M N z‖ ≤ (1 / Real.pi ^ (3 * M)) *
      Real.exp (Real.pi * B * u1 M + 4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * u2 M) := by
  unfold Omega
  rw [norm_mul, norm_prod, norm_prod]
  have hbound : ∀ (n : ℕ), n ≤ 2 * M →
      (∏ k ∈ Icc 1 n, ‖omegaK k N z‖) ≤
        (1 / Real.pi ^ n) *
          Real.exp (Real.pi * B * (∑ k ∈ Icc 1 n, (k : ℝ)) +
            4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * (∑ k ∈ Icc 1 n, (k : ℝ) ^ 2)) := by
    intro n hn
    calc ∏ k ∈ Icc 1 n, ‖omegaK k N z‖
        ≤ ∏ k ∈ Icc 1 n, ((1 / Real.pi) *
            Real.exp (Real.pi * (k : ℝ) * B +
              4 * Real.log (4 / 3 : ℝ) * ((k : ℝ) ^ 2 * B ^ 2 / (N : ℝ)))) := by
          gcongr with k hk
          have hkn : (k : ℝ) ≤ 2 * (M : ℝ) := by
            have : k ≤ 2 * M := le_trans (mem_Icc.mp hk).2 hn
            exact_mod_cast this
          exact norm_omegaK_le hN hB hz (by nlinarith)
      _ = (∏ _k ∈ Icc 1 n, (1 / Real.pi)) *
            ∏ k ∈ Icc 1 n, Real.exp (Real.pi * (k : ℝ) * B +
              4 * Real.log (4 / 3 : ℝ) * ((k : ℝ) ^ 2 * B ^ 2 / (N : ℝ))) := prod_mul_distrib
      _ = (1 / Real.pi ^ n) *
            Real.exp (Real.pi * B * (∑ k ∈ Icc 1 n, (k : ℝ)) +
              4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * (∑ k ∈ Icc 1 n, (k : ℝ) ^ 2)) := by
          rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel, one_div_pow, ← Real.exp_sum,
            Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 2; congr 1
          · refine sum_congr rfl fun k _ => by ring
          · refine sum_congr rfl fun k _ => by ring
  have h1 := hbound M (by omega)
  have h2 := hbound (2 * M) le_rfl
  calc (∏ k ∈ Icc 1 M, ‖omegaK k N z‖) * (∏ k ∈ Icc 1 (2 * M), ‖omegaK k N z‖)
      ≤ ((1 / Real.pi ^ M) *
          Real.exp (Real.pi * B * (∑ k ∈ Icc 1 M, (k : ℝ)) +
            4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * (∑ k ∈ Icc 1 M, (k : ℝ) ^ 2))) *
        ((1 / Real.pi ^ (2 * M)) *
          Real.exp (Real.pi * B * (∑ k ∈ Icc 1 (2 * M), (k : ℝ)) +
            4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * (∑ k ∈ Icc 1 (2 * M), (k : ℝ) ^ 2))) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (1 / Real.pi ^ (3 * M)) *
          Real.exp (Real.pi * B * u1 M + 4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * u2 M) := by
        have hpi3 : (1 / Real.pi ^ M) * (1 / Real.pi ^ (2 * M)) = 1 / Real.pi ^ (3 * M) := by
          rw [one_div_mul_one_div, ← pow_add, show M + 2 * M = 3 * M by omega]
        rw [show ∀ a b c d : ℝ, (a * b) * (c * d) = (a * c) * (b * d) by intros; ring,
          hpi3, ← Real.exp_add]
        congr 2
        rw [← sum_u1_eq M, ← sum_u2_eq M]
        ring

/-! ### Part 3: Explicit Contradiction Bound `prop:smaller1` & Unconditional Chebyshev `C₀ = 18` -/

lemma log_four_thirds_lt : Real.log (4 / 3 : ℝ) < 0.2877 := by
  have h1 : (4 / 3 : ℝ) < Real.exp 0.2877 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (0.2877 : ℝ)) (by norm_num) 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h1

lemma log_2C0_sq_div3_ge {C₀ : ℝ} (hC₀ : 2.826 ≤ C₀) :
    (1.67 : ℝ) < Real.log (2 * C₀ ^ 2 / 3) := by
  have h1 : Real.exp 1.67 < 2 * C₀ ^ 2 / 3 := by
    have he := Real.exp_one_lt_d9
    -- Bound exp(0.67) < 1.955 via exp(0.67)^3 = exp(2.01) = exp(1)^2 * exp(0.01) < 7.472 < 1.955^3
    have hexp001 : Real.exp (0.01 : ℝ) ≤ 100 / 99 := by
      have hneg : (99 / 100 : ℝ) ≤ Real.exp (-0.01 : ℝ) := by
        have := Real.add_one_le_exp (-0.01 : ℝ); linarith
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 99 / 100) hneg
      rw [← Real.exp_neg, neg_neg] at hinv
      linarith [show (99 / 100 : ℝ)⁻¹ = 100 / 99 by norm_num]
    have hexp2 : Real.exp (2 : ℝ) < (2.7182818286 : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have hexp201 : Real.exp (2.01 : ℝ) < (1.955 : ℝ) ^ 3 := by
      rw [show (2.01 : ℝ) = 2 + 0.01 by norm_num, Real.exp_add]
      calc Real.exp 2 * Real.exp 0.01
          < (2.7182818286 : ℝ) ^ 2 * Real.exp 0.01 :=
            mul_lt_mul_of_pos_right hexp2 (Real.exp_pos _)
        _ ≤ (2.7182818286 : ℝ) ^ 2 * (100 / 99 : ℝ) :=
            mul_le_mul_of_nonneg_left hexp001 (by positivity)
        _ < (1.955 : ℝ) ^ 3 := by norm_num
    have hexp067 : Real.exp (0.67 : ℝ) < 1.955 := by
      by_contra h
      push Not at h
      have h3 : (1.955 : ℝ) ^ 3 ≤ (Real.exp (0.67 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) h 3
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3
      linarith
    have hexp167 : Real.exp (1.67 : ℝ) < 5.324 := by
      rw [show (1.67 : ℝ) = 1 + 0.67 by norm_num, Real.exp_add]
      calc Real.exp 1 * Real.exp 0.67
          < (2.7182818286 : ℝ) * 1.955 :=
            mul_lt_mul'' he hexp067 (Real.exp_pos _).le (Real.exp_pos _).le
        _ < 5.324 := by norm_num
    have hC : (5.324 : ℝ) < 2 * C₀ ^ 2 / 3 := by nlinarith
    exact lt_trans hexp167 hC
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h1

/-- **`prop:smaller1` (`arXiv:2510.00892v4`)**: for any `C₀ ≥ 2.826`, `r_n ≥ 1`, `δ ≥ 1`,
`B ≥ 1`, `M = ⌈C₀ r_n^3 δ^3⌉`, and `N = ⌈6.076 B M⌉`, the product of the denominator bound
and the analytic norm bound is strictly less than `1`. -/
theorem final_product_lt_one {C₀ rn δ B : ℝ}
    (hC₀ : 2.826 ≤ C₀) (hrn : 1 ≤ rn) (hδ : 1 ≤ δ) (hB : 1 ≤ B)
    (M N : ℕ) (hM : M = Nat.ceil (C₀ * rn ^ 3 * δ ^ 3))
    (hN : N = Nat.ceil (6.076 * B * (M : ℝ))) :
    (C₀ ^ ((2 * M - 1) * N) * rn ^ (6 * M * N + 5 * M + N) * δ ^ (6 * M * N + N + 2 * M)) *
      (((2 * M + 1 : ℝ) ^ (-(((2 * M + 1) * N : ℕ) : ℝ))) *
       ((N : ℝ) ^ (-(M : ℝ))) *
       ((2 * M + 1 : ℝ) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2)) *
       (2 * Real.pi * Real.exp 2) ^ M *
       Real.exp (((M : ℝ) + 1) / (6 * (N : ℝ)))) *
      ((1 / Real.pi ^ (3 * M)) *
       Real.exp (Real.pi * B * u1 M + 4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * u2 M)) < 1 := by
  have hC0_pos : 0 < C₀ := by linarith
  have hrn_pos : 0 < rn := by linarith
  have hδ_pos : 0 < δ := by linarith
  have hB_pos : 0 < B := by linarith
  have hM_ge_real : C₀ * rn ^ 3 * δ ^ 3 ≤ (M : ℝ) := by
    rw [hM]; exact Nat.le_ceil _
  have hM_lt_real : (M : ℝ) < C₀ * rn ^ 3 * δ ^ 3 + 1 := by
    rw [hM]; exact Nat.ceil_lt_add_one (by positivity)
  have hM3 : 3 ≤ M := by
    have : (2.826 : ℝ) ≤ (M : ℝ) := by
      calc (2.826 : ℝ) ≤ C₀ := hC₀
        _ ≤ C₀ * rn ^ 3 * δ ^ 3 := by
          have h1 : 1 ≤ rn ^ 3 := one_le_pow₀ hrn
          have h2 : 1 ≤ δ ^ 3 := one_le_pow₀ hδ
          calc C₀ = C₀ * 1 * 1 := by ring
            _ ≤ C₀ * rn ^ 3 * δ ^ 3 := by gcongr
        _ ≤ M := hM_ge_real
    have : (2 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hN_ge_real : 6.076 * B * (M : ℝ) ≤ (N : ℝ) := by
    rw [hN]; exact Nat.le_ceil _
  have hN_pos : (0 : ℝ) < N := by nlinarith
  set A : ℝ := (N : ℝ) / (B * (M : ℝ))
  have hA_ge : 6.076 ≤ A := by
    rw [le_div_iff₀ (mul_pos hB_pos hM_pos)]
    linarith
  have hN_eq : (N : ℝ) = A * B * (M : ℝ) := by
    dsimp only [A]; field_simp [hB_pos.ne', hM_pos.ne']
  -- Combine powers into X(M)^N * Y(M, N) * Z(M, N) and bound logarithm < 0
  have h2M1_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  -- Lemma lem:Mpower2: X(M) = (C₀^(2M-1) * rn^(6M+1) * δ^(6M+1)) / (2M+1)^(2M+1)
  --   ≤ (C₀ rn δ)^(-2) * 2^(-(2M+1))
  have hX_le : C₀ ^ (2 * M - 1) * rn ^ (6 * M + 1) * δ ^ (6 * M + 1) /
      (2 * (M : ℝ) + 1) ^ (2 * M + 1) ≤
      (C₀ * rn * δ) ^ (-(2 : ℤ)) * (2 : ℝ) ^ (-((2 * M + 1 : ℕ) : ℤ)) := by
    have h1 : C₀ ^ (2 * M - 1) * rn ^ (6 * M + 1) * δ ^ (6 * M + 1) =
        (C₀ * rn * δ) ^ (-(2 : ℤ)) * (C₀ * rn ^ 3 * δ ^ 3) ^ (2 * M + 1) := by
      rw [zpow_neg, zpow_two]
      have h2M : 2 * M - 1 + 2 = 2 * M + 1 := by omega
      have h6M : 6 * M + 1 + 2 = 3 * (2 * M + 1) := by omega
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← h6M]
      field_simp [hC0_pos.ne', hrn_pos.ne', hδ_pos.ne']
      calc C₀ ^ (2 * M - 1) * rn ^ (6 * M + 1) * δ ^ (6 * M + 1) * C₀ ^ 2 * rn ^ 2 * δ ^ 2
          = (C₀ ^ (2 * M - 1) * C₀ ^ 2) * (rn ^ (6 * M + 1) * rn ^ 2) * (δ ^ (6 * M + 1) * δ ^ 2) := by ring
        _ = C₀ ^ (2 * M - 1 + 2) * rn ^ (6 * M + 1 + 2) * δ ^ (6 * M + 1 + 2) := by
            rw [← pow_add, ← pow_add, ← pow_add]
        _ = C₀ ^ (2 * M + 1) * rn ^ (6 * M + 1 + 2) * δ ^ (6 * M + 1 + 2) := by rw [h2M]
    rw [h1, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [zpow_neg, zpow_natCast, div_le_iff₀ (pow_pos h2M1_pos _), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    linarith
  -- Step 1: crude bound (2 * e^2 * rn^5 * δ^2) / (N * π^2) ≤ M
  have hcrude : 2 * Real.exp 2 * rn ^ 5 * δ ^ 2 / ((N : ℝ) * Real.pi ^ 2) ≤ (M : ℝ) := by
    have he2 : Real.exp 2 < 7.4 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 := Real.exp_one_lt_d9
      have h0 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith only [h1, h0]
    have hpi2 : (9.8 : ℝ) < Real.pi ^ 2 := by
      have h1 := Real.pi_gt_d4
      nlinarith only [h1]
    rw [div_le_iff₀ (by positivity)]
    have hM2 : (C₀ * rn ^ 3 * δ ^ 3) ^ 2 ≤ (M : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM_ge_real 2
    have hN_lb : 6.076 * (M : ℝ) ≤ (N : ℝ) := by nlinarith only [hN_ge_real, hB, hM_pos]
    have hC02 : (7.9 : ℝ) ≤ C₀ ^ 2 := by nlinarith only [hC₀]
    have hrn_δ : rn ^ 5 * δ ^ 2 ≤ rn ^ 6 * δ ^ 6 := by
      have h2 : 1 ≤ δ ^ 4 := one_le_pow₀ hδ
      have hrn5 : 0 ≤ rn ^ 5 := pow_nonneg hrn_pos.le 5
      have hδ2 : 0 ≤ δ ^ 2 := pow_nonneg hδ_pos.le 2
      calc rn ^ 5 * δ ^ 2 = rn ^ 5 * δ ^ 2 * (1 * 1) := by ring
        _ ≤ rn ^ 5 * δ ^ 2 * (rn * δ ^ 4) := by gcongr
        _ = rn ^ 6 * δ ^ 6 := by ring
    have hmain : 2 * Real.exp 2 * rn ^ 5 * δ ^ 2 ≤ 15 * (rn ^ 6 * δ ^ 6) := by
      calc 2 * Real.exp 2 * rn ^ 5 * δ ^ 2
          = (2 * Real.exp 2) * (rn ^ 5 * δ ^ 2) := by ring
        _ ≤ 15 * (rn ^ 6 * δ ^ 6) := by
          have : 2 * Real.exp 2 ≤ 15 := by linarith only [he2]
          exact mul_le_mul this hrn_δ (by positivity) (by norm_num)
    have hM2_lb : 7.9 * (rn ^ 6 * δ ^ 6) ≤ (M : ℝ) ^ 2 := by
      calc 7.9 * (rn ^ 6 * δ ^ 6) ≤ C₀ ^ 2 * (rn ^ 6 * δ ^ 6) := by gcongr
        _ = (C₀ * rn ^ 3 * δ ^ 3) ^ 2 := by ring
        _ ≤ (M : ℝ) ^ 2 := hM2
    have hMNpi : 6.076 * 9.8 * (M : ℝ) ^ 2 ≤ (M : ℝ) * ((N : ℝ) * Real.pi ^ 2) := by
      calc 6.076 * 9.8 * (M : ℝ) ^ 2 = (M : ℝ) * ((6.076 * (M : ℝ)) * 9.8) := by ring
        _ ≤ (M : ℝ) * ((N : ℝ) * Real.pi ^ 2) := by gcongr
    have h15 : 15 * (rn ^ 6 * δ ^ 6) ≤ 6.076 * 9.8 * (7.9 * (rn ^ 6 * δ ^ 6)) := by
      have hpos6 : 0 ≤ rn ^ 6 * δ ^ 6 := by positivity
      linarith only [hpos6]
    have hcombine : 6.076 * 9.8 * (7.9 * (rn ^ 6 * δ ^ 6)) ≤ 6.076 * 9.8 * (M : ℝ) ^ 2 := by
      gcongr
    linarith only [hmain, h15, hcombine, hMNpi]
  -- Step 2: Assemble the product and show its log < 0!
  have hLHS_pos : 0 < (C₀ ^ ((2 * M - 1) * N) * rn ^ (6 * M * N + 5 * M + N) *
      δ ^ (6 * M * N + N + 2 * M)) *
      (((2 * M + 1 : ℝ) ^ (-(((2 * M + 1) * N : ℕ) : ℝ))) *
       ((N : ℝ) ^ (-(M : ℝ))) *
       ((2 * M + 1 : ℝ) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2)) *
       (2 * Real.pi * Real.exp 2) ^ M *
       Real.exp (((M : ℝ) + 1) / (6 * (N : ℝ)))) *
      ((1 / Real.pi ^ (3 * M)) *
       Real.exp (Real.pi * B * u1 M + 4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * u2 M)) := by
    positivity
  -- Rewrite LHS as X(M)^N * ((2 e^2 rn^5 δ^2 / (N π^2))^M) * (2M+1)^(-2M-1/2) * exp(...)
  have hrew : (C₀ ^ ((2 * M - 1) * N) * rn ^ (6 * M * N + 5 * M + N) *
      δ ^ (6 * M * N + N + 2 * M)) *
      (((2 * M + 1 : ℝ) ^ (-(((2 * M + 1) * N : ℕ) : ℝ))) *
       ((N : ℝ) ^ (-(M : ℝ))) *
       ((2 * M + 1 : ℝ) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2)) *
       (2 * Real.pi * Real.exp 2) ^ M *
       Real.exp (((M : ℝ) + 1) / (6 * (N : ℝ)))) *
      ((1 / Real.pi ^ (3 * M)) *
       Real.exp (Real.pi * B * u1 M + 4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * u2 M)) =
      (C₀ ^ (2 * M - 1) * rn ^ (6 * M + 1) * δ ^ (6 * M + 1) /
        (2 * (M : ℝ) + 1) ^ (2 * M + 1)) ^ N *
      (2 * Real.exp 2 * rn ^ 5 * δ ^ 2 / ((N : ℝ) * Real.pi ^ 2)) ^ M *
      ((2 * (M : ℝ) + 1) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2)) *
      Real.exp (Real.pi * B * u1 M + 4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * u2 M +
        ((M : ℝ) + 1) / (6 * (N : ℝ))) := by
    rw [Real.rpow_neg h2M1_pos.le, Real.rpow_natCast, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
    conv_rhs => rw [Real.exp_add]
    simp only [div_pow, mul_pow, ← pow_mul]
    have e1 : 6 * M * N + 5 * M + N = (6 * M + 1) * N + 5 * M := by ring
    have e2 : 6 * M * N + N + 2 * M = (6 * M + 1) * N + 2 * M := by ring
    have e3 : 3 * M = M + 2 * M := by omega
    rw [e1, e2, e3, pow_add, pow_add, pow_add]
    have hpiM : Real.pi ^ M ≠ 0 := pow_ne_zero M Real.pi_pos.ne'
    have hpi2M : Real.pi ^ (2 * M) ≠ 0 := pow_ne_zero (2 * M) Real.pi_pos.ne'
    have hNM : (N : ℝ) ^ M ≠ 0 := pow_ne_zero M hN_pos.ne'
    have h2M1N : (2 * (M : ℝ) + 1) ^ ((2 * M + 1) * N) ≠ 0 := pow_ne_zero _ h2M1_pos.ne'
    field_simp [hpiM, hpi2M, hNM, h2M1N]
  rw [hrew]
  -- Bound each factor by its exponential upper bound!
  have hfac1 : (C₀ ^ (2 * M - 1) * rn ^ (6 * M + 1) * δ ^ (6 * M + 1) /
      (2 * (M : ℝ) + 1) ^ (2 * M + 1)) ^ N ≤
      Real.exp (-((N : ℝ) * ((2 / 3 : ℝ) * Real.log (2 * C₀ ^ 2 / 3) +
        (2 / 3 : ℝ) * Real.log (M : ℝ) + ((2 * M + 1 : ℕ) : ℝ) * Real.log 2))) := by
    have hstep1 := pow_le_pow_left₀ (by positivity) hX_le N
    refine le_trans hstep1 ?_
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_zpow, Real.log_zpow]
    push_cast
    -- Show -2 * log(C₀ rn δ) ≤ -(2/3) * log(2 C₀^2 / 3) - (2/3) * log M
    have hM_rel : (2 / 3 : ℝ) * (M : ℝ) ≤ C₀ * rn ^ 3 * δ ^ 3 := by
      have hM3R : (3 : ℝ) ≤ M := by exact_mod_cast hM3
      linarith
    have hlog_M : Real.log ((2 / 3 : ℝ) * (M : ℝ)) ≤ Real.log (C₀ * rn ^ 3 * δ ^ 3) :=
      Real.log_le_log (by positivity) hM_rel
    have hlog_expand : Real.log (C₀ * rn ^ 3 * δ ^ 3) =
        Real.log C₀ + 3 * Real.log rn + 3 * Real.log δ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hC0_pos.ne' (by positivity),
        Real.log_pow, Real.log_pow]; ring
    have hlog_Crd : Real.log (C₀ * rn * δ) = Real.log C₀ + Real.log rn + Real.log δ := by
      rw [Real.log_mul (by positivity) hδ_pos.ne', Real.log_mul hC0_pos.ne' hrn_pos.ne']
    have hlog_23M : Real.log ((2 / 3 : ℝ) * (M : ℝ)) = Real.log (2 / 3 : ℝ) + Real.log (M : ℝ) :=
      Real.log_mul (by norm_num) hM_pos.ne'
    have hlog_2C0 : Real.log (2 * C₀ ^ 2 / 3) = Real.log (2 / 3 : ℝ) + 2 * Real.log C₀ := by
      rw [show 2 * C₀ ^ 2 / 3 = (2 / 3 : ℝ) * C₀ ^ 2 by ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    rw [hlog_Crd, hlog_2C0]
    rw [hlog_expand, hlog_23M] at hlog_M
    nlinarith only [hlog_M, hN_pos]
  have hfac2 : (2 * Real.exp 2 * rn ^ 5 * δ ^ 2 / ((N : ℝ) * Real.pi ^ 2)) ^ M *
      ((2 * (M : ℝ) + 1) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2)) ≤
      Real.exp ((-(M : ℝ) - 1 / 2) * Real.log (M : ℝ)) := by
    have h2M1_ge_M : (M : ℝ) ≤ 2 * (M : ℝ) + 1 := by linarith
    have hpow_le : (2 * (M : ℝ) + 1) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2) ≤
        (M : ℝ) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2) :=
      Real.rpow_le_rpow_of_nonpos hM_pos h2M1_ge_M (by linarith [Nat.cast_nonneg (α := ℝ) (2 * M)])
    have hcr_pow : (2 * Real.exp 2 * rn ^ 5 * δ ^ 2 / ((N : ℝ) * Real.pi ^ 2)) ^ M ≤ (M : ℝ) ^ M :=
      pow_le_pow_left₀ (by positivity) hcrude M
    calc (2 * Real.exp 2 * rn ^ 5 * δ ^ 2 / ((N : ℝ) * Real.pi ^ 2)) ^ M *
          ((2 * (M : ℝ) + 1) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2))
        ≤ (M : ℝ) ^ M * (M : ℝ) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2) :=
          mul_le_mul hcr_pow hpow_le (by positivity) (by positivity)
      _ = (M : ℝ) ^ ((M : ℝ) + (-((2 * M : ℕ) : ℝ) - 1 / 2)) := by
          rw [← Real.rpow_natCast (M : ℝ) M, ← Real.rpow_add hM_pos]
      _ = Real.exp ((-(M : ℝ) - 1 / 2) * Real.log (M : ℝ)) := by
          rw [Real.rpow_def_of_pos hM_pos]
          congr 1; push_cast; ring
  have hcomb : (C₀ ^ (2 * M - 1) * rn ^ (6 * M + 1) * δ ^ (6 * M + 1) /
        (2 * (M : ℝ) + 1) ^ (2 * M + 1)) ^ N *
      (2 * Real.exp 2 * rn ^ 5 * δ ^ 2 / ((N : ℝ) * Real.pi ^ 2)) ^ M *
      ((2 * (M : ℝ) + 1) ^ (-((2 * M : ℕ) : ℝ) - 1 / 2)) *
      Real.exp (Real.pi * B * u1 M + 4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * u2 M +
        ((M : ℝ) + 1) / (6 * (N : ℝ))) ≤
      Real.exp (-((N : ℝ) * ((2 / 3 : ℝ) * Real.log (2 * C₀ ^ 2 / 3) +
          (2 / 3 : ℝ) * Real.log (M : ℝ) + ((2 * M + 1 : ℕ) : ℝ) * Real.log 2)) +
        ((-(M : ℝ) - 1 / 2) * Real.log (M : ℝ)) +
        (Real.pi * B * u1 M + 4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * u2 M +
          ((M : ℝ) + 1) / (6 * (N : ℝ)))) := by
    conv_rhs => rw [Real.exp_add, Real.exp_add]
    rw [mul_assoc (_ ^ N)]
    have h12 := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
  refine lt_of_le_of_lt hcomb ?_
  rw [Real.exp_lt_one_iff]
  -- Prove the exponent is strictly negative!
  have hM3R : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
  have hlogM_ge1 : (1 : ℝ) < Real.log (M : ℝ) := by
    have : Real.exp 1 < (M : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    exact (Real.lt_log_iff_exp_lt hM_pos).mpr this
  have hlog2_gt : (0.693147 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog43_lt : Real.log (4 / 3 : ℝ) < 0.2877 := log_four_thirds_lt
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hlogC0 : (1.67 : ℝ) < Real.log (2 * C₀ ^ 2 / 3) := log_2C0_sq_div3_ge hC₀
  have hM1_6N : ((M : ℝ) + 1) / (6 * (N : ℝ)) < 1 / 18 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 18)]
    nlinarith only [hN_ge_real, hB, hM3R]
  have hB2N : B ^ 2 / (N : ℝ) = B / (A * (M : ℝ)) := by
    rw [hN_eq]; field_simp [hB_pos.ne', hM_pos.ne', (show A ≠ 0 by linarith only [hA_ge])]
  -- Rewrite the exponent in terms of A, B, M:
  have hu2_div : (B ^ 2 / (N : ℝ)) * u2 M =
      B * (3 * (M : ℝ) ^ 2 + (5 / 2 : ℝ) * (M : ℝ) + 1 / 2) / A := by
    rw [hB2N, u2]; field_simp [hM_pos.ne', (show A ≠ 0 by linarith only [hA_ge])]
  -- Bound the M^2 coefficient c2 < 0:
  have hc2 : (-2 * A * Real.log 2 + 5 * Real.pi / 2 + 12 * Real.log (4 / 3 : ℝ) / A) < 0 := by
    have h1 : 12 * Real.log (4 / 3 : ℝ) / A < 12 * 0.2877 / 6.076 := by
      calc 12 * Real.log (4 / 3 : ℝ) / A
          ≤ 12 * Real.log (4 / 3 : ℝ) / 6.076 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hA_ge
        _ < 12 * 0.2877 / 6.076 := by gcongr
    nlinarith only [h1, hlog2_gt, hpi_lt, hA_ge]
  -- Bound the M coefficient c1 < 0:
  have hc1 : (-A * ((2 / 3 : ℝ) * Real.log (2 * C₀ ^ 2 / 3) + Real.log 2) +
      3 * Real.pi / 2 + 10 * Real.log (4 / 3 : ℝ) / A) < 0 := by
    have h1 : 10 * Real.log (4 / 3 : ℝ) / A < 10 * 0.2877 / 6.076 := by
      calc 10 * Real.log (4 / 3 : ℝ) / A
          ≤ 10 * Real.log (4 / 3 : ℝ) / 6.076 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hA_ge
        _ < 10 * 0.2877 / 6.076 := by gcongr
    nlinarith only [h1, hlogC0, hlog2_gt, hpi_lt, hA_ge]
  -- Bound the remaining terms (M log M, log M, constant):
  have hrem : (-(2 / 3 : ℝ) * A * B * (M : ℝ) - (M : ℝ) - 1 / 2) * Real.log (M : ℝ) +
      2 * Real.log (4 / 3 : ℝ) * B / A + ((M : ℝ) + 1) / (6 * (N : ℝ)) < 0 := by
    have h1 : 2 * Real.log (4 / 3 : ℝ) * B / A < 0.1 * B := by
      calc 2 * Real.log (4 / 3 : ℝ) * B / A
          ≤ 2 * Real.log (4 / 3 : ℝ) * B / 6.076 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hA_ge
        _ < 2 * 0.2877 * B / 6.076 := by gcongr
        _ < 0.1 * B := by
          have hnum : (2 * 0.2877 / 6.076 : ℝ) < 0.1 := by norm_num
          calc 2 * 0.2877 * B / 6.076 = (2 * 0.2877 / 6.076) * B := by ring
            _ < 0.1 * B := by gcongr
    have hABM : 6.076 * B * 3 ≤ A * B * (M : ℝ) := by
      have hAB : 6.076 * B ≤ A * B := by nlinarith only [hA_ge, hB_pos]
      nlinarith only [hAB, hM3R, hB_pos]
    have hcoef : (-(2 / 3 : ℝ) * A * B * (M : ℝ) - (M : ℝ) - 1 / 2) ≤ -12 * B - 3 := by
      linarith only [hABM, hM3R, hB_pos]
    have hprod_neg : (-(2 / 3 : ℝ) * A * B * (M : ℝ) - (M : ℝ) - 1 / 2) * Real.log (M : ℝ) ≤
        (-12 * B - 3) * 1 := by
      nlinarith only [hcoef, hlogM_ge1, hB]
    linarith only [hprod_neg, h1, hM1_6N, hB]
  -- Exact sum = c2 * B * M^2 + c1 * B * M + hrem < 0!
  have hident :
      -((N : ℝ) * ((2 / 3 : ℝ) * Real.log (2 * C₀ ^ 2 / 3) +
          (2 / 3 : ℝ) * Real.log (M : ℝ) + ((2 * M + 1 : ℕ) : ℝ) * Real.log 2)) +
        ((-(M : ℝ) - 1 / 2) * Real.log (M : ℝ)) +
        (Real.pi * B * u1 M + 4 * Real.log (4 / 3 : ℝ) * (B ^ 2 / (N : ℝ)) * u2 M +
          ((M : ℝ) + 1) / (6 * (N : ℝ))) =
      (-2 * A * Real.log 2 + 5 * Real.pi / 2 + 12 * Real.log (4 / 3 : ℝ) / A) * (B * (M : ℝ) ^ 2) +
      (-A * ((2 / 3 : ℝ) * Real.log (2 * C₀ ^ 2 / 3) + Real.log 2) +
        3 * Real.pi / 2 + 10 * Real.log (4 / 3 : ℝ) / A) * (B * (M : ℝ)) +
      ((-(2 / 3 : ℝ) * A * B * (M : ℝ) - (M : ℝ) - 1 / 2) * Real.log (M : ℝ) +
        2 * Real.log (4 / 3 : ℝ) * B / A + ((M : ℝ) + 1) / (6 * (N : ℝ))) := by
    rw [mul_assoc (4 * Real.log (4 / 3 : ℝ)), hu2_div, hN_eq, u1]
    push_cast
    field_simp [(show A ≠ 0 by linarith)]
    ring
  rw [hident]
  have hterm2 : (-2 * A * Real.log 2 + 5 * Real.pi / 2 + 12 * Real.log (4 / 3 : ℝ) / A) *
      (B * (M : ℝ) ^ 2) < 0 := mul_neg_of_neg_of_pos hc2 (by positivity)
  have hterm1 : (-A * ((2 / 3 : ℝ) * Real.log (2 * C₀ ^ 2 / 3) + Real.log 2) +
      3 * Real.pi / 2 + 10 * Real.log (4 / 3 : ℝ) / A) * (B * (M : ℝ)) < 0 :=
    mul_neg_of_neg_of_pos hc1 (by positivity)
  linarith

/-! ### Part 4: Unconditional Chebyshev `C₀ = 18` Bound from Pure Mathlib -/

/-- Least common multiple `lcm(1, 2, ..., N)`. -/
def lcmUpto (N : ℕ) : ℕ := (Finset.Icc 1 N).lcm id

lemma lcmUpto_zero : lcmUpto 0 = 1 := by
  simp [lcmUpto]

lemma lcmUpto_pos (N : ℕ) : 0 < lcmUpto N := by
  unfold lcmUpto
  by_contra h0
  push Not at h0
  have heq : (Finset.Icc 1 N).lcm id = 0 := Nat.eq_zero_of_le_zero h0
  rw [Finset.lcm_eq_zero_iff] at heq
  rcases heq with ⟨a, ha, ha0⟩
  simp only [Finset.mem_Icc, id_eq] at ha ha0
  omega

lemma dvd_lcmUpto {m N : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) : m ∣ lcmUpto N :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)

lemma pow_padicValNat_lcmUpto_le {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N) :
    p ^ padicValNat p (lcmUpto N) ≤ N := by
  set k := padicValNat p (lcmUpto N)
  rcases eq_or_ne k 0 with hk0 | hk0
  · simp [hk0, hN]
  have hdvd : p ^ k ∣ (Finset.Icc 1 N).lcm id := pow_padicValNat_dvd
  -- If p^k > N, then every m ∈ Icc 1 N has padicValNat p m < k, so m ∣ (lcm / p) ...
  -- Easier: prove by induction on Finset s that (∀ m ∈ s, 1 ≤ m → padicValNat p m ≤ t) → padicValNat p (s.lcm id) ≤ t
  have hbound : ∀ (s : Finset ℕ) (t : ℕ),
      (∀ m ∈ s, 1 ≤ m ∧ padicValNat p m ≤ t) → padicValNat p (s.lcm id) ≤ t := by
    classical
    intro s t
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s' ha ih =>
      intro hall
      have ha1 : 1 ≤ a := (hall a (Finset.mem_insert_self a s')).1
      have hat : padicValNat p a ≤ t := (hall a (Finset.mem_insert_self a s')).2
      have hs' : padicValNat p (s'.lcm id) ≤ t :=
        ih (fun m hm => hall m (Finset.mem_insert_of_mem hm))
      have hs'_ne : s'.lcm id ≠ 0 := by
        intro h0
        rw [Finset.lcm_eq_zero_iff] at h0
        rcases h0 with ⟨m, hm, hm0⟩
        have := (hall m (Finset.mem_insert_of_mem hm)).1
        simp only [id_eq] at hm0; omega
      rw [Finset.lcm_insert]
      have : Fact p.Prime := ⟨hp⟩
      have hlcm_le : padicValNat p (Nat.lcm a (s'.lcm id)) ≤ max (padicValNat p a) (padicValNat p (s'.lcm id)) := by
        set M := max (padicValNat p a) (padicValNat p (s'.lcm id))
        have h1 : padicValNat p (Nat.lcm a (s'.lcm id)) ≤ M := by
          have ha_ne : a ≠ 0 := by omega
          have hmul := Nat.gcd_mul_lcm a (s'.lcm id)
          have hlcm_ne : Nat.lcm a (s'.lcm id) ≠ 0 := Nat.lcm_ne_zero ha_ne hs'_ne
          have hgcd_ne : Nat.gcd a (s'.lcm id) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
          have hv_sum := congrArg (padicValNat p) hmul
          rw [padicValNat.mul hgcd_ne hlcm_ne, padicValNat.mul ha_ne hs'_ne] at hv_sum
          have hv_gcd : min (padicValNat p a) (padicValNat p (s'.lcm id)) ≤ padicValNat p (Nat.gcd a (s'.lcm id)) := by
            have hd1 : p ^ min (padicValNat p a) (padicValNat p (s'.lcm id)) ∣ a :=
              dvd_trans (pow_dvd_pow p (min_le_left _ _)) pow_padicValNat_dvd
            have hd2 : p ^ min (padicValNat p a) (padicValNat p (s'.lcm id)) ∣ s'.lcm id :=
              dvd_trans (pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd
            exact (padicValNat_dvd_iff_le hgcd_ne).mp (Nat.dvd_gcd hd1 hd2)
          omega
        exact h1
      exact le_trans hlcm_le (max_le hat hs')
  have hk_le : k ≤ Nat.log p N := by
    refine hbound (Finset.Icc 1 N) (Nat.log p N) fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    refine ⟨hm.1, ?_⟩
    have hpow_le : p ^ padicValNat p m ≤ m :=
      Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    exact Nat.le_log_of_pow_le hp.one_lt (le_trans hpow_le hm.2)
  exact le_trans (Nat.pow_le_pow_right hp.pos hk_le) (Nat.pow_log_le_self p (by omega))

lemma prod_primeFactors_pow_padicValNat (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ padicValNat p n = n := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    have hgt1 : 1 < n := by omega
    set p : ℕ := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have : Fact p.Prime := ⟨hp⟩
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    set k : ℕ := padicValNat p n
    have hk_pos : 1 ≤ k := one_le_padicValNat_of_dvd hn hp_dvd
    set m : ℕ := n / p ^ k
    have hpk_dvd : p ^ k ∣ n := pow_padicValNat_dvd
    have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
    have hm_ne : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hn_eq; exact hn hn_eq
    have hp_ndvd_m : ¬ p ∣ m := by
      intro hd
      have : p ^ (k + 1) ∣ n := by rw [hn_eq, pow_succ]; exact mul_dvd_mul_left _ hd
      have := (padicValNat_dvd_iff_le hn).mp this
      omega
    have hm_lt : m < n := by
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      calc m = 1 * m := (one_mul m).symm
        _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (Nat.pos_of_ne_zero hm_ne)
        _ = n := hn_eq.symm
    have hpf_eq : n.primeFactors = insert p m.primeFactors := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_insert]
      constructor
      · rintro ⟨hq, hqn, _⟩
        rw [hn_eq] at hqn
        rcases hq.dvd_mul.mp hqn with h1 | h2
        · left; exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)
        · right; exact ⟨hq, h2, hm_ne⟩
      · rintro (rfl | ⟨hq, hqm, _⟩)
        · exact ⟨hp, hp_dvd, hn⟩
        · exact ⟨hq, dvd_trans hqm ⟨p ^ k, by rw [hn_eq, mul_comm]⟩, hn⟩
    have hp_not_mem : p ∉ m.primeFactors := fun h => hp_ndvd_m (Nat.dvd_of_mem_primeFactors h)
    rw [hpf_eq, Finset.prod_insert hp_not_mem]
    have hcongr : ∏ q ∈ m.primeFactors, q ^ padicValNat q n = ∏ q ∈ m.primeFactors, q ^ padicValNat q m := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
      have : Fact q.Prime := ⟨hq'⟩
      have hqp : q ≠ p := fun e => hp_not_mem (e ▸ hq)
      have hv_pk : padicValNat q (p ^ k) = 0 :=
        padicValNat.eq_zero_of_not_dvd fun hd =>
          hqp ((Nat.prime_dvd_prime_iff_eq hq' hp).mp (hq'.dvd_of_dvd_pow hd))
      rw [hn_eq, padicValNat.mul (pow_ne_zero k hp.ne_zero) hm_ne, hv_pk, zero_add]
    rw [hcongr, ih m hm_lt hm_ne, ← hn_eq]

lemma log_lcmUpto_le_psi (N : ℕ) (hN : 1 ≤ N) :
    Real.log (lcmUpto N : ℝ) ≤ Chebyshev.psi (N : ℝ) := by
  classical
  have hlcm_ne : lcmUpto N ≠ 0 := (lcmUpto_pos N).ne'
  have hfac : lcmUpto N = ∏ p ∈ (lcmUpto N).primeFactors, p ^ padicValNat p (lcmUpto N) :=
    (prod_primeFactors_pow_padicValNat (lcmUpto N) hlcm_ne).symm
  have hlog : Real.log (lcmUpto N : ℝ) =
      ∑ p ∈ (lcmUpto N).primeFactors, (padicValNat p (lcmUpto N) : ℝ) * Real.log (p : ℝ) := by
    conv_lhs => rw [hfac]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact_mod_cast pow_ne_zero _ hp'.ne_zero
  rw [hlog]
  -- Embed {(p, k) | p ∈ primeFactors, 1 ≤ k ≤ v_p(lcmUpto N)} into Finset.Ioc 0 N via (p, k) ↦ p^k
  let T : Finset (Σ _ : ℕ, ℕ) :=
    (lcmUpto N).primeFactors.sigma fun p => Finset.Icc 1 (padicValNat p (lcmUpto N))
  have hsum_T : ∑ p ∈ (lcmUpto N).primeFactors, (padicValNat p (lcmUpto N) : ℝ) * Real.log (p : ℝ) =
      ∑ x ∈ T, ArithmeticFunction.vonMangoldt (x.1 ^ x.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hinner : ∀ k ∈ Finset.Icc 1 (padicValNat p (lcmUpto N)),
        ArithmeticFunction.vonMangoldt (p ^ k) = Real.log (p : ℝ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp']
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hsum_T]
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1 ^ x.2
  have hf_inj : Set.InjOn f T := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_Icc] at hx hy
    have hpx : x.1.Prime := Nat.prime_of_mem_primeFactors hx.1
    have hpy : y.1.Prime := Nat.prime_of_mem_primeFactors hy.1
    dsimp only [f] at hxy
    have hdvd : x.1 ∣ y.1 ^ y.2 := by
      rw [← hxy]; exact dvd_pow_self _ (by omega : x.2 ≠ 0)
    have hp_eq : x.1 = y.1 := (Nat.prime_dvd_prime_iff_eq hpx hpy).mp (hpx.dvd_of_dvd_pow hdvd)
    have hk_eq : x.2 = y.2 := by
      rw [hp_eq] at hxy
      exact Nat.pow_right_injective hpy.two_le hxy
    cases x; cases y; simp only at hp_eq hk_eq; subst hp_eq; subst hk_eq; rfl
  have hf_sub : T.image f ⊆ Finset.Ioc 0 N := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
    simp only [T, Finset.mem_sigma, Finset.mem_Icc] at hx
    have hpx : x.1.Prime := Nat.prime_of_mem_primeFactors hx.1
    rw [Finset.mem_Ioc]
    refine ⟨pow_pos hpx.pos _, ?_⟩
    exact le_trans (Nat.pow_le_pow_right hpx.pos hx.2.2) (pow_padicValNat_lcmUpto_le hpx hN)
  calc ∑ x ∈ T, ArithmeticFunction.vonMangoldt (f x)
      = ∑ m ∈ T.image f, ArithmeticFunction.vonMangoldt m := (Finset.sum_image hf_inj).symm
    _ ≤ ∑ m ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt m :=
        Finset.sum_le_sum_of_subset_of_nonneg hf_sub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Chebyshev.psi (N : ℝ) := by
        unfold Chebyshev.psi
        rw [Nat.floor_natCast]

/-- Pure-Mathlib unconditional bound `lcm(1, ..., N) ≤ 18^N` for all `N : ℕ`,
derived directly from `Chebyshev.psi_le` and `log_lcmUpto_le_psi`. -/
theorem lcmUpto_le_eighteen_pow (N : ℕ) : (lcmUpto N : ℝ) ≤ (18 : ℝ) ^ N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [lcmUpto_zero]
  have hN_nat : 1 ≤ N := Nat.pos_of_ne_zero hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_nat
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlcm_pos : (0 : ℝ) < lcmUpto N := Nat.cast_pos.mpr (lcmUpto_pos N)
  rw [← Real.log_le_log_iff hlcm_pos (by positivity), Real.log_pow]
  have hlog_psi := log_lcmUpto_le_psi N hN_nat
  have hpsi := Chebyshev.psi_le hN1
  -- Show 2 * √N * log N ≤ (4 / e) * N
  have hsq_log : 2 * Real.sqrt N * Real.log N ≤ (4 / Real.exp 1) * N := by
    set u : ℝ := Real.sqrt N
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hN_pos
    have hu_sq : u ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hlogN : Real.log N = 2 * Real.log u := by
      rw [← hu_sq, Real.log_pow]; ring
    have hlog_u : Real.log u ≤ u / Real.exp 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hu_pos (Real.exp_pos 1))
      rw [Real.log_div hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
      linarith
    rw [hlogN]
    calc 2 * u * (2 * Real.log u) = 4 * u * Real.log u := by ring
      _ ≤ 4 * u * (u / Real.exp 1) := by gcongr
      _ = (4 / Real.exp 1) * u ^ 2 := by ring
      _ = (4 / Real.exp 1) * N := by rw [hu_sq]
  -- Show log 4 + 4 / e ≤ log 18 (since 4 / e < 3/2 and exp(3/2) < 9/2, so 4 * exp(4/e) < 18)
  have hconst : Real.log 4 + 4 / Real.exp 1 ≤ Real.log 18 := by
    have he_gt : (2.71828 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have he_lt : Real.exp 1 < 2.71829 := by have := Real.exp_one_lt_d9; linarith
    have h4e : 4 / Real.exp 1 < 3 / 2 := by
      rw [div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hexp32 : Real.exp (3 / 2 : ℝ) < 9 / 2 := by
      by_contra h
      push Not at h
      have h2 : (9 / 2 : ℝ) ^ 2 ≤ (Real.exp (3 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h 2
      rw [← Real.exp_nat_mul] at h2
      have h3 : Real.exp ((2 : ℕ) * (3 / 2 : ℝ)) = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3] at h2
      have : (Real.exp 1) ^ 3 < (2.71829 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
      norm_num at h2 this
      linarith
    have h18 : Real.exp (Real.log 4 + 4 / Real.exp 1) < 18 := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      have := lt_trans (Real.exp_lt_exp.mpr h4e) hexp32
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h18 |>.le
  calc Real.log (lcmUpto N : ℝ) ≤ Chebyshev.psi N := hlog_psi
    _ ≤ Real.log 4 * N + 2 * Real.sqrt N * Real.log N := hpsi
    _ ≤ Real.log 4 * N + (4 / Real.exp 1) * N := by linarith
    _ = (Real.log 4 + 4 / Real.exp 1) * N := by ring
    _ ≤ Real.log 18 * N := mul_le_mul_of_nonneg_right hconst hN_pos.le
    _ = (N : ℝ) * Real.log 18 := by ring

end EffectivePCurvature
end
