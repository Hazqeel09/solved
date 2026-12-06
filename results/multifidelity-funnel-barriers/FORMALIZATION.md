# Formalization notes: `multifidelity-funnel-barriers`

- Module: `formal/Formal/Stats/MultiFidelity.lean`, namespace `Formal.Stats.MultiFidelity`. Toolchain: as pinned in `formal/lean-toolchain`.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Stats.MultiFidelity.mitten_cascade_ordering` | (a) swap identity for all `l1 l2 a b`; (b) for `l` with all stages `Valid` (cost > 0, 0 < pass < 1), `l.Pairwise (ratio <=)` and `l.Perm l'`: `cascadeCost l <= cascadeCost l'`. |
| 2 | `...multifidelity_cv_threshold` | Hypotheses `sigma^2, c_X, c_Y, B > 0`, `rho != 0`, `rho^2 < 1`. (a) lower bound `mfMinVar` over positive allocations on the budget; (b) the stated `n_1*, n_2*` positive, on budget, attaining `mfMinVar`; (c) `mfMinVar < sigma^2 c_X/B <-> c_Y/c_X < (1-s)/(1+s)`. The variance expression is part of the statement (model). |
| 3 | `...multifidelity_cv_constrained` | Same hypotheses: `(exists n_1 n_2, 0 < n_1 /\ n_1 <= n_2 /\ n_1 c_X + n_2 c_Y = B /\ variance < sigma^2 c_X/B) <-> c_Y/c_X < (1-s)/(1+s)`. |
| 4 | `...right_censoring_distortion` | Finite weights `w >= 0`, `sum = 1`: bias identity and sign, `varYc <= varY`, strictness under a straddling pair of positive weight. |
| 5 | `...scarf_lo_expected_improvement_bound` | Hypotheses `sigma^2, tau^2 > 0`, `Delta >= 0`, finite law with `sum w Z = 0`, `sum w Z^2 = sigma^4/(sigma^2+tau^2)`. Conclusions as in PROOF.md Result 5. |
| 6 | `...gaussian_preposterior_variance` | For `sigma^2, tau^2 > 0`: `1/(1/sigma^2+1/tau^2) = sigma^2 tau^2/(sigma^2+tau^2)` and the reduction identity. |
| 7 | `...scarf_bound_attained` | For `v > 0`, `Delta >= 0`: `exists w Z : Fin 2 -> R`, nonnegative weights summing to 1, mean 0, second moment `v`, `sum w max(Z - Delta, 0) = (sqrt(Delta^2+v) - Delta)/2`. |
| 8 | `...cascade_yield_compounding` | For `p_i in (0,1]`, `q_i > 0`: the four statements of Result 8. |

## Modelling assumptions taken as hypotheses

- The two-model variance formula and the budget constraint (inside the statements of Results 2 and 3).
- Result 5: the law of `Z` has mean 0 and the stated variance (hypotheses `hmean`, `hvar`).

## Not formalized

- Derivation of the control-variate variance formula from the estimator (checked numerically in Python only).
- Normal-Normal conjugacy (precision additivity); the Gaussian expected improvement.
- Multi-model MFMC; a Bayes-optimal stopping rule (not claimed).

## Trust

Kernel-checked. `formal/FormalTests/Axioms.lean` is generated from the catalogue by the integrator.
