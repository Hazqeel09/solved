# Cross-Validation vs. Public Leaderboard Variance, Shake-Up Floors, and Adaptive Probing Ceilings

## Problem Statement

Establish five exact statistical-evaluation and adaptive-holdout theorems:

1. **Inverse-Variance CV vs. Public Holdout Blending.** Combining independent CV ($n_{\mathrm{cv}}$) and public holdout ($n_{\mathrm{pub}}$) estimators via $w^* = n_{\mathrm{cv}}/(n_{\mathrm{cv}} + n_{\mathrm{pub}})$ achieves unique global minimum variance $\sigma^2/(n_{\mathrm{cv}} + n_{\mathrm{pub}}) < \min(\sigma^2/n_{\mathrm{cv}}, \sigma^2/n_{\mathrm{pub}})$ with exact quadratic excess.
2. **Irreducible Public–Private Shake-Up Variance.** For disjoint public ($n_{\mathrm{pub}}$) and private ($n_{\mathrm{priv}}$) splits, discrepancy variance $\sigma^2(1/n_{\mathrm{pub}} + 1/n_{\mathrm{priv}})$ exceeds both single-split variances and obeys the sharp harmonic lower floor $4\sigma^2/(n_{\mathrm{pub}} + n_{\mathrm{priv}})$.
3. **Adaptive Probing Selection-Bias Ceiling.** Under sub-Gaussian scale $\sigma > 0$ on $n$ holdout samples across $M \ge 1$ candidates, $\sigma\sqrt{2\ln M / n} < \varepsilon \iff M < \exp(n\varepsilon^2/(2\sigma^2))$.
4. **Out-of-Fold Target-Leakage Bias Floor.** Target leakage on fraction $\rho \in (0, 1]$ of validation rows ($L_{\mathrm{leak}} < L_{\mathrm{true}}$) understates generalization loss by exact bias $\rho(L_{\mathrm{true}} - L_{\mathrm{leak}}) > 0$.
5. **Ladder Step-Threshold Update Budget.** On a $[0, B]$-bounded metric with step $\eta > 0$, $k$ strictly improving threshold updates satisfy $k \le B/\eta$.

## Literature Context

- C. Dwork, V. Feldman, M. Hardt, T. Pitassi, O. Reingold, and A. Roth (2015), *The Reusable Holdout: Preserving Validity in Adaptive Data Analysis*, Science 349(6248):636–638, <https://doi.org/10.1126/science.aaa9375>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [LeaderboardFit.lean](../../formal/Formal/Stats/LeaderboardFit.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [leaderboard_fit.py](../../solved/leaderboard_fit.py); tests: [test_leaderboard_fit.py](../../tests/test_leaderboard_fit.py).
