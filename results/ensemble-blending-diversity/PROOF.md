# Ensemble Blending Diversity, Krogh–Vedelsby Ambiguity, Equicorrelated Floors, and Extrapolation

## Problem Statement

Establish five exact ensemble-learning and blending theorems:

1. **Krogh–Vedelsby Ambiguity Identity.** For any convex ensemble $\bar f = \sum w_i f_i$ ($w_i \ge 0, \sum w_i = 1$), $(\bar f - y)^2 = \sum w_i(f_i - y)^2 - \sum w_i(f_i - \bar f)^2 \le \sum w_i(f_i - y)^2$.
2. **Equicorrelated Ensemble Variance Floor.** For $M \ge 1$ equicorrelated models ($\sigma^2 > 0, \rho \in [0, 1]$), $V(M) = \sigma^2(\rho + (1 - \rho)/M)$ stays bounded in $[\rho\sigma^2, \sigma^2]$, strictly above $\rho\sigma^2$ for $\rho < 1$, and decreases monotonically in $M$.
3. **Uncorrelated Weak-Predictor Improvement.** Blending two independent predictors of variances $v_1, v_2 > 0$ at $w^* = v_1/(v_1 + v_2)$ yields exact minimum MSE $v_1 v_2/(v_1 + v_2) < \min(v_1, v_2)$.
4. **Probability Blending Beats Average Log-Loss.** For distinct $p_1, p_2 > 0$, $-\ln((p_1 + p_2)/2) < -(\ln p_1 + \ln p_2)/2$.
5. **Extrapolative Negative-Weight Variance Blow-Up.** Weights $(1 + \alpha, -\alpha)$ ($\alpha > 0$) inflate independent equal-variance noise by exact factor $1 + 2\alpha + 2\alpha^2 > 1$.

## Literature Context

- L. Breiman (2001), *Random Forests*, Machine Learning 45(1):5–32, <https://doi.org/10.1023/A:1010933404324>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [EnsembleBlend.lean](../../formal/Formal/Stats/EnsembleBlend.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [ensemble_blend.py](../../solved/ensemble_blend.py); tests: [test_ensemble_blend.py](../../tests/test_ensemble_blend.py).
