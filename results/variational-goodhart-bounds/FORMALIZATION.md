# Formalization: variational-goodhart-bounds

- Lean module: [`formal/Formal/Stats/GoodhartBounds.lean`](../../formal/Formal/Stats/GoodhartBounds.lean),
  namespace `Solved.Stats.Goodhart`; uses `Solved.Stats.finKL`, `binKL`, `binKL_le_finKL`,
  `two_mul_sq_le_binKL` from [`Divergence.lean`](../../formal/Formal/Stats/Divergence.lean).
- Toolchain: Lean 4.34.1 with Mathlib (pinned in `formal/lake-manifest.json`).
- Status: `complete` (every numbered Result in PROOF.md has a Lean theorem below).
  Review status is unchanged (`independent-review-pending`).

| PROOF.md result | Lean theorem | Content of the Lean statement |
|---|---|---|
| 1 | `Solved.Stats.Goodhart.gibbs_variational_identity` | `p > 0`, `q >= 0`, both sum to 1, `b > 0`: the identity, the inequality, and `equality iff q = gibbsTilt p g b` |
| 1 | `Solved.Stats.Goodhart.donsker_varadhan_bound` | same hypotheses: `E_q g <= (CGF + KL)/b` |
| 2 | `Solved.Stats.Goodhart.gibbs_fluctuation_dissipation` | `p > 0`, sum 1, any real `b`: four `HasDerivAt` statements |
| 3 | `Solved.Stats.Goodhart.bounded_error_kl_bound` | `a < b`, `a <= eps <= b`, `a < E_p eps < b`: binKL bound and Pinsker corollary |
| 4 | `Solved.Stats.Goodhart.subgaussian_goodhart_gap` | `sigma >= 0`, both centred CGFs `<= sigma^2 l^2/2` for `l > 0` |
| 5 | `Solved.Stats.Goodhart.kl_le_renyi2_le_chi2` | `0 <= KL <= Renyi2 = log(1+chi2) <= chi2` |
| 6 | `Solved.Stats.Goodhart.chi2_ess_goodhart_rescue` | `p > 0`, `q` sums to 1 (no sign hypothesis needed): the bound, `chi2 = ESS^-1 - 1`, and the extremal error with equality |
| 7 | `Solved.Stats.Goodhart.renyi_lq_goodhart_rescue` | `r, s > 1`, `1/r + 1/s = 1`, `q >= 0` |
| 8 | `Solved.Stats.Goodhart.kl_two_point_variance_separation` | existence of `p, q, eps` on `Bool` for each `B, sigma, M > 0` (two-point example; not the Kwa et al. theorem) |
| 9 | `Solved.Stats.Goodhart.goodhart_phase_transition` | covariance and trap hypotheses as stated in PROOF.md: limit, `b_coll`, global maximiser `b*` over `[0, inf)` with strict gain and `Cov = 0` |
| 10 | `Solved.Stats.Goodhart.consensus_goodhart_bound` | variance of the weighted sum and the chi2 bound |
| 11 | `Solved.Stats.Goodhart.equicorrelated_consensus_floor` | `K > 0`, `sum w = 1`, equicorrelation: the variance formula, the lower bound for `rho <= 1`, the floor for `0 <= rho <= 1` |
| 11 | `Solved.Stats.Goodhart.equicorrelated_uniform_unique` | added; `rho < 1`, `sigma != 0`: minimum value attained iff `w = 1/K` |
| 12 | `Solved.Stats.Goodhart.cvar_top_alpha_div_bounds` | `a > 0`, `q <= p/a`: KL and chi2 bounds, and attainment on every event of mass `a` |
| 12 | `Solved.Stats.Goodhart.cvar_goodhart_and_chernoff` | the three bounds of Result 12 |

## Modelling assumptions taken as hypotheses

- Sub-Gaussianity of the error is a hypothesis (CGF bound) in Result 4 and in the second bound of
  Result 12.
- The trap condition `E_P0[u | g = g_max] < E_P0[u]` and `Cov_P0(u,g) > 0` are hypotheses of
  Result 9.

## Not formalized

- The heavy-tailed-error "catastrophic Goodhart" theorem of Kwa et al. (arXiv:2407.14503) is not
  formalized; `kl_two_point_variance_separation` is a different, elementary statement.
- Only finite spaces; no measure-theoretic version.
- The assertion `b* < b_coll` in Result 9 is derived in prose from the Lean conclusions and is
  not a separate Lean statement.

## Trust

Kernel-checked Lean; the axiom audit for the listed theorems is the generated file
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) (maintained separately).
