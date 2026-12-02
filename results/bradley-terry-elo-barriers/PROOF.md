# Bradley–Terry / Elo Pairwise Rating Transitivity, Intransitive Cycles, Convexity, and Sample Walls

## Problem Statement

Establish five exact statistical-ranking and pairwise-comparison theorems:

1. **Bradley–Terry Symmetry and Exact Log-Odds Transitivity.** The logistic win probability $p(r_1, r_2) = (1 + e^{-(r_1 - r_2)})^{-1}$ lies in $(0, 1)$, satisfies $p(r_1, r_2) + p(r_2, r_1) = 1$, and obeys additive log-odds transitivity $\mathrm{logit}\,p(r_1, r_3) = \mathrm{logit}\,p(r_1, r_2) + \mathrm{logit}\,p(r_2, r_3)$.
2. **Intransitive Cycle Impossibility Wall.** For any scalar ratings $r_1, r_2, r_3 \in \mathbb{R}$, $\min(p(r_1, r_2), p(r_2, r_3), p(r_3, r_1)) \le 1/2$, proving that no one-dimensional Bradley–Terry/Elo model can represent strict cyclic dominance.
3. **Global Strict Convexity and $1/4$-Smoothness of NLL.** Negative log-likelihood $\ell(d) = \ln(1 + e^{-d})$ has $\ell'(d) = -(1 - \sigma(d))$ and $\ell''(d) = \sigma(d)(1 - \sigma(d)) \in (0, 1/4]$.
4. **Quadratic $1/\Delta^2$ Sample-Complexity Floor.** For rating gap $\Delta > 0$, advantage satisfies $0 < \sigma(\Delta) - 1/2 \le \Delta/4$, forcing any Hoeffding-certified sample budget to obey $N \ge 8\ln(1/(2\delta))/\Delta^2$.
5. **Elo Step-Size, Unbiased Drift, and Variance Envelope.** Single-game updates $r' = r + K(y - p)$ obey $|r' - r| < K$, expected drift $K(p_{\mathrm{true}} - p)$, and variance $K^2 p_{\mathrm{true}}(1 - p_{\mathrm{true}}) \le K^2/4$.

## Literature Context

- R. A. Bradley and M. E. Terry (1952), *Rank Analysis of Incomplete Block Designs: I. The Method of Paired Comparisons*, Biometrika 39(3/4):324–345, <https://doi.org/10.1093/biomet/39.3-4.324>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [BradleyTerry.lean](../../formal/Formal/Stats/BradleyTerry.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [bradley_terry.py](../../solved/bradley_terry.py); tests: [test_bradley_terry.py](../../tests/test_bradley_terry.py).
