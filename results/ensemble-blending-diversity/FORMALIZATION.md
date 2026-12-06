# Formalization: `ensemble-blending-diversity`

Module `formal/Formal/Stats/EnsembleBlend.lean`, namespace `Formal.Stats.EnsembleBlend`, Lean 4.34.1 / Mathlib.

| PROOF.md result | Lean theorem | Exact content |
|---|---|---|
| 1a | `Formal.Stats.EnsembleBlend.krogh_vedelsby_id` | `w f : Fin M -> R`, `sum w = 1` (no sign condition), `fbar = sum w i * f i`: `(fbar - y)^2 = sum w_i (f_i - y)^2 - sum w_i (f_i - fbar)^2`. |
| 1b | `Formal.Stats.EnsembleBlend.krogh_vedelsby_le` | additionally `w i >= 0`: `(fbar - y)^2 <= sum w_i (f_i - y)^2`. |
| 2a | `Formal.Stats.EnsembleBlend.equicorr_var_from_cov` | `1 <= M`: `sum_i sum_j (1/M)(1/M) (if i = j then s else r*s) = s*(r + (1 - r)/M)`. |
| 2b | `Formal.Stats.EnsembleBlend.equicorr_var_floor` | `1 <= M`, `0 < s`, `0 <= r <= 1`, `V m = s*(r + (1-r)/m)`: `r*s <= V M <= s`, `(r < 1 -> r*s < V M)`, `V (M+1) <= V M`. |
| 3 | `Formal.Stats.EnsembleBlend.weak_uncorr_improves` | `0 < v1`, `0 < v2`, `V t = (1-t)^2 v1 + t^2 v2`, `w* = v1/(v1+v2)`: `V w* = v1 v2/(v1+v2)`, `V w = V w* + (v1+v2)(w - w*)^2`, `V w* < v1`, `V w* < v2`. |
| 4 | `Formal.Stats.EnsembleBlend.prob_blend_beats_avg` | `0 < p1`, `0 < p2`, `p1 != p2`: `-log((p1+p2)/2) < -(log p1 + log p2)/2`. |
| 5 | `Formal.Stats.EnsembleBlend.neg_weight_var_blowup` | `0 < s`, `0 < a`: `((1+a)^2 + (-a)^2) s = (1 + 2a + 2a^2) s` and `s < ((1+a)^2 + (-a)^2) s`. |

## Modelling assumptions taken as hypotheses

- The variance of a blend of independent predictors is `V(t) = (1-t)^2 v1 + t^2 v2` (definition in the Lean statement of Result 3), and `((1+a)^2 + a^2) s` for Result 5.
- Equicorrelated covariance structure for Result 2 (explicit in `equicorr_var_from_cov`; `equicorr_var_floor` takes the resulting formula as `V`).

## Not formalized

Krogh-Vedelsby's input-averaged generalization-error form; the general bias-variance-covariance decomposition of Ueda and Nakano; the limit `M -> infinity`; probability-space construction of the errors.

## Trust

Checked by the Lean kernel; no `sorry`, no added axioms. The axiom audit is generated into `formal/FormalTests/Axioms.lean` by the integrator.
