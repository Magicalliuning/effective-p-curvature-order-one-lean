# Effective Kronecker Theorem & Order-One p-Curvature Conjecture (`arXiv:2510.00892v4`)

Pure-Mathlib Lean 4 (`v4.35.0`) formalization of the mathematical main theorems of:

> Florian Fürnsinn and Lucas Pannier, *An Effective Version of Kronecker's Theorem on the Splitting of Polynomials and the $p$-Curvature Conjecture for First-Order Differential Equations*, [`arXiv:2510.00892v4`](https://arxiv.org/abs/2510.00892v4).

## Main Formalized Theorems (11/11 in `Challenge.lean` / `Solution.lean`)

1. **`EffectivePCurvature.effective_kronecker_of_lcm_bound`** (`arXiv:2510.00892v4`, Theorem 1):
   For any $C_0 \ge 2.826$ with $\operatorname{lcm}(1,\dots,N) \le C_0^N$ (specializing verbatim to Rosser–Schoenfeld's $C_0 = 2.826$), any $R \in \mathbb{Z}[w]$ with leading coefficient $r_n > 0$, square-free divisor $R_0 \mid R$ having the same complex roots, $\Delta_{R_0} = |\operatorname{res}(R_0, R_0')| \ne 0$, complex root radius bound $B \ge 1$, $M = \lceil C_0 r_n^3 \delta(\Delta_{R_0})^3 \rceil$, $N = \lceil 6.076 B M \rceil$, and $\sigma = (2M+1)N + 2M$:
   $$R \text{ splits in } \mathbb{Q}[w] \iff \forall p \le \sigma \text{ prime with } p \nmid r_n,\; R \bmod p \text{ splits in } \mathbb{F}_p[w].$$
2. **`EffectivePCurvature.effective_kronecker_unconditional`**:
   100% unconditional pure-Mathlib Effective Kronecker with $C_0 = 18$, proved directly from Mathlib's `Chebyshev.psi_le`.
3. **`EffectivePCurvature.kronecker_splitting_theorem`**:
   Classical Kronecker splitting theorem as an unconditional corollary using Cauchy's root radius bound.
4. **`EffectivePCurvature.splits_rat_roots_imp_rat_coeffs`** (`prop:Qb`):
   If a nonzero polynomial $R \in K[w]$ ($\operatorname{char} K = 0$) splits with all roots in $\mathbb{Q}$, then $r_n^{-1} R \in \mathbb{Q}[w]$.
5. **`EffectivePCurvature.rothsteinTragerOver_eq_prod_residues`** (`thm:RTres`):
   Exact factorization of the Rothstein–Trager resultant $R(w) = \operatorname{res}_x(b(x), a(x) - w b'(x))$ over simple-pole residues $a(\beta)/b'(\beta)$ in any characteristic.
6. **`EffectivePCurvature.rothsteinTrager_leadingCoeff`**:
   Proves $\operatorname{lc}(R) = (-1)^{\deg b}\operatorname{res}(b, b')$, so $|\operatorname{lc}(R)| = \Delta_b$.
7. **`EffectivePCurvature.pCurvatureOrderOne_eq_zero_iff_rothsteinTrager_splits`** (`prop:TFAEp` & `prop:Put`):
   For $p \nmid \Delta_b$, Jacobson's order-one $p$-curvature $u^p + u^{(p-1)}$ vanishes iff the Rothstein–Trager resultant splits mod $p$.
8. **`EffectivePCurvature.hasAlgebraicSolution_iff_rothsteinTrager_splits`** (`prop:TFAE0`):
   Genuine differential-algebraic characterization: $y' = (a/b) y$ has a nonzero algebraic solution in a differential field extension of $\mathbb{C}(x)$ iff $\deg a < \deg b$, $b$ is square-free, and the Rothstein–Trager resultant splits over $\mathbb{Q}$ (proved via Liouville's minimal-polynomial logarithmic derivative identity).
9. **`EffectivePCurvature.effective_p_curvature_order_one_of_lcm_bound`** (`arXiv:2510.00892v4`, Theorem 2, parametric in $C_0 \ge 2.826$).
10. **`EffectivePCurvature.effective_p_curvature_order_one_unconditional`** (100% unconditional Theorem 2 with $C_0 = 18$).
11. **`EffectivePCurvature.not_hasAlgebraicSolution_of_non_fuchsian`** (the "otherwise, no non-zero algebraic solution exists" branch of Theorem 2).

## Mathematical Correction Found During Formalization

In `arXiv:2510.00892v4` eqs. (4)–(5), the authors transcribed the Hermite–Padé polynomials with $z^h$ instead of $(1-z)^h$ and omitted the factor $((j-i)\alpha + N - h)$ from the $(N+1)$-term block denominator. In `EffectivePCurvature/LagrangePade.lean`, we use the exact Lagrange interpolation basis on $S = \{i\alpha + h \mid 0 \le i \le 2M,\, 0 \le h \le N\}$ (`lagrange_pade_sum` & `Omega_mul_lagrangeCoeff_eq`), which cancels cleanly against $\Omega_{M,N}(\alpha)$ and yields a strictly tighter $r_n$-exponent $6MN + 3M + N \le 6MN + 5M + N$.

## Structure

- `EffectivePCurvature/LagrangePade.lean`: Exact Lagrange–Hermite–Padé identity and signed $\Omega_{M,N}$ cancellation.
- `EffectivePCurvature/AnalyticBounds.lean`: Robbins' Stirling bound, `lem:ANMfactorialbound`, Euler sine-product bound `lem:Omegabound`, `prop:smaller1`, and pure-Mathlib `lcmUpto N ≤ 18^N`.
- `EffectivePCurvature/PadicBinomial.lean`: Elementary Legendre bound, integer Newton lifting mod $p^j$, `lem:binomred`, Kummer's $\binom{N}{h} \mid \operatorname{lcm}(1..N)$, and `prop:DNMbound`.
- `EffectivePCurvature/EffectiveKronecker.lean`: Theorem 1 (parametric + unconditional), classical Kronecker theorem, and `prop:Qb`.
- `EffectivePCurvature/OrderOneODE.lean`: Rational derivation, Jacobson order-one $p$-curvature, Liouville minimal-polynomial characterization, Rothstein–Trager resultant, and Theorem 2.
- `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, `replay.sh`.

## Verification

```bash
chmod +x replay.sh
./replay.sh
```

## License

Apache-2.0 (see `LICENSE` and `NOTICE`).
