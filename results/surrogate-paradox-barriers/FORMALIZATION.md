# Formalization notes: `surrogate-paradox-barriers`

- Module: `formal/Formal/Stats/SurrogateParadox.lean`, namespace `Formal.Stats.SurrogateParadox`. Toolchain: Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| 1(a),(b),(c) | `Formal.Stats.SurrogateParadox.correlation_transitivity_cone` | (a) for `s : Finset iota`, `w >= 0` on `s`, `wInner T T = wInner S S = wInner Y Y = 1`: the cone inequality and the two sqrt endpoint inequalities. (b) for reals `0 < rTS <= 1`, `0 < rSY <= 1`, `1 < rTS^2 + rSY^2` and the cone inequality: `0 < rTY`. (c) for `0 < rTS, rSY < 1`, `rTS^2 + rSY^2 <= 1`: `exists T S Y : Fin 4 -> R` with uniform weights, mean zero, unit variance, the stated correlations, `wInner T Y = rTS rSY - sqrt(...) <= 0`, and `< 0` if the sum of squares is `< 1`. |
| 2 | `...mediation_prentice_decomp` | Hypotheses `0 < wInner T T`, `horth : wInner (Y - bYST S - bYTS T) T = 0`. Conclusion: decomposition, sign preservation when `bYTS = 0`, and `bYT < 0 <-> bYTS < -bYST bST`. |
| 3 | `...simpson_reversal_cone` | Hypotheses `0 < delta_1, delta_2`, `0 <= p <= 1`, `0 <= q <= 1`. Conclusions: identity; `p = q -> min <= Delta_agg /\ 0 < Delta_agg`; `Delta_agg < 0 -> b_1 != b_2 /\ min/|b_1-b_2| < |p-q|`; `delta_2 < b_1 - b_2 -> ` the `p = 0, q = 1` value is `< 0`. |
| 4 | `...manski_partial_id_bounds` | Hypotheses `a < b`, `q_j in [0,1]`, `mu_obs_j, mu_mis_j in [a,b]`. Conclusions: mean and ATE sandwiches with widths; the positivity iff; the `q_1 + q_0 >= 1` wall; attainment with fixed witnesses `(a, b)`, `(b, a)`, `a`, `b` (equalities stated explicitly with `a <= a <= b`, `a <= b <= b`).  The attainment clause is closed by `rfl`: its only content is `a, b` in `[a,b]`. |
| 5 | `...confounding_bias_threshold` | Hypothesis `|rho_TU| <= 1`; `tau_naive := tau + gamma rho_TU`; `tau_naive - tau = gamma rho_TU` and (`0 < tau_naive -> tau <= 0 -> tau_naive <= gamma rho_TU /\ tau_naive <= |gamma|`). |

## Modelling assumptions taken as hypotheses

- `horth` in the mediation theorem (the defining normal equation for `T`).
- The Manski missing-data parametrization (`mu_j` is a mixture with `mu_mis_j` in `[a,b]`), and the bias identity `tau_naive = tau + gamma rho_TU` (a definition in the Lean `let`).

## Not formalized

- The causal surrogate paradox (Chen, Geng and Jia 2007) and any potential-outcome statement.
- Positive semidefiniteness of general correlation matrices (only the 3x3 Cauchy-Schwarz form is proved).
- Sampling error for Manski bounds.

## Trust

Kernel-checked. `formal/FormalTests/Axioms.lean` is generated from the catalogue by the integrator and audits the axioms of the cited theorems.
