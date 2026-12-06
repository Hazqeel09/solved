# Ensemble blending: Krogh-Vedelsby ambiguity, equicorrelated variance, two-predictor blends

## Setting

- Real-valued predictors `f_1, ..., f_M` of a target `y`, weights `w_i` with `sum w_i = 1`, blend `fbar = sum w_i f_i`.
- Errors are random with a known covariance matrix; the variance of a blend with weights `w` is `w' Sigma w`. For independent predictors of variances `v_1, v_2`, a blend `(1 - t, t)` has variance `V(t) = (1 - t)^2 v_1 + t^2 v_2` (this is the definition of the variance of a weighted sum of independent errors, taken as the model for Results 3 and 5).
- Equicorrelated ensemble: `Sigma_ii = sigma^2 > 0`, `Sigma_ij = rho sigma^2` for `i != j`, equal weights `1/M`.

## Results

1. (Krogh and Vedelsby 1995.) For any real weights with `sum w_i = 1` (no sign condition): `(fbar - y)^2 = sum w_i (f_i - y)^2 - sum w_i (f_i - fbar)^2`, `Formal.Stats.EnsembleBlend.krogh_vedelsby_id`. If moreover all `w_i >= 0`: `(fbar - y)^2 <= sum w_i (f_i - y)^2`, `Formal.Stats.EnsembleBlend.krogh_vedelsby_le`.
2. (Bias-variance-covariance special case; Ueda and Nakano 1996.) For `M >= 1`: `sum_i sum_j (1/M)(1/M) Sigma_ij = sigma^2 (rho + (1 - rho)/M)` (`Formal.Stats.EnsembleBlend.equicorr_var_from_cov`). For `sigma^2 > 0`, `0 <= rho <= 1`, `V(M) = sigma^2(rho + (1 - rho)/M)`: `rho sigma^2 <= V(M) <= sigma^2`, `rho < 1 -> rho sigma^2 < V(M)`, and `V(M + 1) <= V(M)` (`Formal.Stats.EnsembleBlend.equicorr_var_floor`). The floor `rho sigma^2` is the limit as `M -> infinity`; the Lean theorem states the strict lower bound, not the limit.
3. For `v_1, v_2 > 0`: with `w* = v_1/(v_1 + v_2)`: `V(w*) = v_1 v_2/(v_1 + v_2)`, `V(w) = V(w*) + (v_1 + v_2)(w - w*)^2` for every `w`, and `V(w*) < min(v_1, v_2)`. `Formal.Stats.EnsembleBlend.weak_uncorr_improves`. (The quadratic identity shows `w*` is the unique minimizer.)
4. For `p_1, p_2 > 0`, `p_1 != p_2`: `-ln((p_1 + p_2)/2) < -(ln p_1 + ln p_2)/2` (strict AM-GM / concavity of `ln`). `Formal.Stats.EnsembleBlend.prob_blend_beats_avg`.
5. For `sigma^2 > 0`, `alpha > 0`: `((1 + alpha)^2 + alpha^2) sigma^2 = (1 + 2 alpha + 2 alpha^2) sigma^2 > sigma^2` (variance of the extrapolating blend `(1 + alpha, -alpha)` of independent equal-variance errors). `Formal.Stats.EnsembleBlend.neg_weight_var_blowup`. Elementary algebra.

## Proofs

1. Expand: `w_i (f_i - y)^2 - w_i (f_i - fbar)^2 = 2(fbar - y) w_i f_i + (y^2 - fbar^2) w_i`; summing with `sum w_i f_i = fbar`, `sum w_i = 1` gives `(fbar - y)^2`. Ambiguity `sum w_i (f_i - fbar)^2 >= 0` when `w >= 0`.
2. Per entry, `(1/M^2) Sigma_ij = rho sigma^2/M^2 + [i = j](1 - rho)sigma^2/M^2`; summing gives `rho sigma^2 + (1 - rho)sigma^2/M`. Bounds follow from `0 <= (1 - rho)/M <= 1 - rho` and monotonicity of `1/M`.
3. Complete the square.
4. `p_1 p_2 < ((p_1 + p_2)/2)^2` since the difference is `((p_1 - p_2)/2)^2 > 0`; take logs.
5. Expand `(1 + alpha)^2 + alpha^2`.

## Novelty and prior work

Known. Result 1 is Krogh and Vedelsby (1995); Result 2 is the equicorrelated case of the bias-variance-covariance decomposition (Ueda and Nakano 1996); Result 3 is inverse-variance weighting (Cochran 1937, J. R. Stat. Soc. Suppl. 4, weighted means of independent estimates; the quadratic completion is elementary); Result 4 is strict AM-GM / strict concavity of the log (Hardy, Littlewood, Polya, *Inequalities*, Ch. 2 and Ch. 3 on means and convex functions); Result 5 is direct expansion of `Var(w_1 e_1 + w_2 e_2)` for independent errors. The earlier version of this entry cited Breiman's *Random Forests* (2001), which is not the source of the ambiguity decomposition. No novelty is claimed.

## Verification

Lean module `formal/Formal/Stats/EnsembleBlend.lean`. Python (`solved/ensemble_blend.py`, `tests/test_ensemble_blend.py`): exact `Fraction` identities on random weights, including signed weights (identity holds, inequality can fail); the blend variance recomputed by enumerating the Rademacher noise law (`e_i = a Z + b X_i`) and compared with `w' Sigma w` and the closed form; unique-minimizer grid check for two independent predictors; mpmath interval arithmetic certifying Result 4 for sample pairs; boundary cases (`rho = 0, 1`, identical predictors, `p_1 = p_2`).

## Scope and limitations

Fixed-input (pointwise) decomposition: Krogh and Vedelsby's generalization-error version averages Result 1 over the input distribution, which is not formalized. Variances are taken as given, not estimated; no claim about practical ensemble gains, stacking, or log-loss beyond Result 4.
