# Formalization notes: `split-leakage-barriers`

- Module: `formal/Formal/Stats/SplitLeakage.lean`, namespace `Formal.Stats.SplitLeakage`. Toolchain: as pinned in `formal/lean-toolchain`.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Stats.SplitLeakage.scaffold_leakage_floor` | `s.Nonempty`, `1 <= mNat g`, `0 < f < 1`; `R_ood - R_rand = p_coll (R_ood - R_in)` with `R_rand` defined in the `let`; `p_unif <= p_coll`; `p_unif <= 1 - (1-f)^(mbar-1)` (real power); `f (1 - 1/mbar) <= p_coll`. |
| 2(a) | `...kish_cluster_design_effect` | `0 < G, m`, `0 < sigma^2`, `0 <= rho <= 1`; bounds on the defined `deff`, `N_eff`. |
| 2(b) | `...kish_design_effect_from_covariance` | `clusterCov` as defined; `varMean = (sum_a sum_b clusterCov a b)/(G m)^2`; `varMean = (sigma^2/(G m))(1 + (m-1) rho)` and `sigma^2/varMean = G m/(1+(m-1) rho)`. |
| 3 | `...isotropic_projection_energy` | `P` symmetric, `P*P = P` entrywise, isotropy hypothesis `hiso`: `expPySq = sigma^2 tr P`, `expYSq = sigma^2 n`, ratio `tr P/n`. |
| 4 | `...mcshane_whitney_minimax` | Pseudometric space, `L >= 0`, `hcons`: all clauses listed in PROOF.md Result 4, including uniqueness of the minimax prediction and the worst case over all Lipschitz interpolants. |
| 5 | `...ridge_loo_identity` | `hdet : IsUnit (ridgeGram x lam univ).det`, `hloo` (normal equations without `i`): `(1 - h)(y_i - x_i . beta_loo) = y_i - x_i . beta_hat` and the division form for `h != 1`. |
| 6 | `...ridge_leverage_bounds` | `0 < lam`: `0 <= h_i < 1` (uses `ridgeGram_det_isUnit`). |
| 7 | `...ridge_training_mse_le_loo_mse` | `0 < lam`, `hloo` for every `i`: training SSE `<=` LOO SSE. |
| 8 | `...loo_residual_of_self_consistent_smoother` | Conditional on the hypothesis `hself` (see PROOF.md); `H_ii < 1`; pointwise identity; `0 <= H_ii` gives the SSE inequality. |

Helper lemmas: `ridgeGram_mulVec_apply`, `ridgeGram_quad`, `ridgeGram_det_isUnit`.

## Modelling assumptions taken as hypotheses

- Scaffold collision probability `1 - (1-f)^(m-1)` and the memorizer risk model `R_rand` are definitions inside Result 1; Result 1(a) is an identity by definition.
- `N_eff = G m/deff` and `deff` are definitions in Result 2(a); 2(b) derives `deff` from `clusterCov`.
- Isotropy `hiso` in Result 3; consistency `hcons` in Result 4; invertibility `hdet` in Result 5; `hself` in Result 8.

## Not formalized

- The Bernoulli-assignment derivation of `coll_g` (checked by exhaustive enumeration in Python only).
- Permutation (Y-scrambling) ensembles.
- Sherman-Morrison inverse formula itself (not needed; the proof solves the normal equations directly).

## Trust

Kernel-checked. `formal/FormalTests/Axioms.lean` is generated from the catalogue by the integrator.
