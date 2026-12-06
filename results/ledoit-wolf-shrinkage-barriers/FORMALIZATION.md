# Statement Correspondence: `ledoit-wolf-shrinkage-barriers`

Module: `formal/Formal/Stats/LedoitWolf.lean`, namespace `Formal.Stats.LedoitWolf`.
Toolchain: Lean 4.34.1 / Mathlib (see `formal/lean-toolchain`).
Definitions: `target mu i j = if i = j then mu else 0`; `risk w S Sig mu rho = sum_omega w omega *
sum_ij (rho * target mu i j + (1-rho) * S omega i j - Sig i j)^2`; `alphaSq Sig mu = sum_ij (target
mu i j - Sig i j)^2`; `betaSq w S Sig = sum_omega w omega * sum_ij (S omega i j - Sig i j)^2`.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.LedoitWolf.risk_decomp` | For finite `Omega`, `d`, `w`, `S`, `Sig`, `mu`, `rho` with `sum w = 1` and `forall i j, sum_omega w omega * S omega i j = Sig i j`: `risk w S Sig mu rho = (1-rho)^2 * betaSq w S Sig + rho^2 * alphaSq Sig mu`. |
| 2 | `Formal.Stats.LedoitWolf.lw_oracle_shrinkage` | Same hypotheses plus `w >= 0` and `0 < alphaSq + betaSq`; with `a = alphaSq`, `b = betaSq`: `0 <= b/(a+b) <= 1`; `risk rho = a*b/(a+b) + (a+b)*(rho - b/(a+b))^2`; `a*b/(a+b) <= risk rho`; `risk rho = a*b/(a+b) -> rho = b/(a+b)`; `a*b/(a+b) <= a` and `<= b`; `risk 0 = b`, `risk 1 = a`. |
| 3 | `Formal.Stats.LedoitWolf.shrink_cond_contract` | For reals `0 < lmin < lmax`, `lmin <= mu <= lmax`, `0 < alpha < 1`: `((1-alpha) lmax + alpha mu)/((1-alpha) lmin + alpha mu) < lmax/lmin`. |
| 4 | `Formal.Stats.LedoitWolf.sample_cov_rank_wall` | For `X : Matrix (Fin p) (Fin n) R`, `n < p`: `rank (X * X^T) <= n`, `rank (X * X^T) < p`, and `not IsUnit (X * X^T)`. |
| 5 | `Formal.Stats.LedoitWolf.mp_edge_ratio_mono` | For reals `0 < g1 < g2 < 1`, `kap g = ((1+sqrt g)/(1-sqrt g))^2`: `1 < kap g1`, `kap g1 < kap g2`, `1/(1-sqrt g1)^2 < kap g1`. |
| 6 | `Formal.Stats.LedoitWolf.ridge_ratio_bounds` | For reals `delta != 0`, `lam >= 0`, `alpha > 0`: `0 < delta^2/(lam+alpha)` and `delta^2/(lam+alpha) <= delta^2/alpha`. |

## Modelling assumptions taken as hypotheses

* Results 1-2: entrywise unbiasedness of `S` and `sum w = 1` (and `w >= 0`, `alpha2 + beta2 > 0` for
  Result 2). `S` is an arbitrary random matrix on a finite probability space, not specifically the
  sample covariance matrix.
* Result 3: the two numbers are given as the extreme eigenvalues; not derived from a matrix.

## Not formalized

The plug-in estimator; unbiasedness of the sample covariance; consistency; the Marchenko-Pastur
law; spectra of shrunk matrices; linear discriminant analysis.

## Trust

Kernel-checked; no `sorry`, `axiom`, `native_decide`. The axiom audit is generated in
`formal/FormalTests/Axioms.lean` from the catalogue (integrator).
