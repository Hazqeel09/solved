# Strictly Proper Scoring Rules, Brier Calibration Decomposition, Clipping Regret, and ECE Sandwiches

## Problem Statement

Establish five exact probabilistic-calibration and proper-scoring theorems:

1. **Murphy–Sanders Brier Calibration–Refinement Decomposition.** Across finite bins with weights $w_b \ge 0$, true rates $q_b$, and forecasts $p_b$, $\sum w_b(q_b(1 - p_b)^2 + (1 - q_b)p_b^2) = \sum w_b q_b(1 - q_b) + \sum w_b(q_b - p_b)^2$.
2. **Binary Log-Loss Strict Propriety.** For $q, p \in (0, 1)$, expected cross-entropy $H(q, p) = -(q\ln p + (1 - q)\ln(1 - p))$ satisfies $H(q, q) \le H(q, p)$ with equality if and only if $p = q$.
3. **Epsilon-Clipping Log-Loss Cap and Certainty Regret.** Clipping to $[\varepsilon, 1 - \varepsilon]$ ($0 < \varepsilon < 1/2$) caps worst-case loss at $\ln(1/\varepsilon)$ while bounding certainty-event regret by $-\ln(1 - \varepsilon) \le \varepsilon/(1 - \varepsilon)$.
4. **ECE vs. Squared Brier Calibration Sandwich.** For normalized bin weights and $e_b \in [0, 1]$, $\mathrm{ECE}^2 \le \mathrm{Cal}_2 \le \mathrm{ECE}$.
5. **Temperature Scaling Rank Invariance.** Positive temperature scaling $z \mapsto z/T$ ($T > 0$) preserves strict ordering $z_1 < z_2 \iff z_1/T < z_2/T$ and scales margins by $1/T$.

## Literature Context

- T. Gneiting and A. E. Raftery (2007), *Strictly Proper Scoring Rules, Prediction, and Estimation*, J. Amer. Statist. Assoc. 102(477):359–378, <https://doi.org/10.1198/016214506000001437>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [ProperScoring.lean](../../formal/Formal/Stats/ProperScoring.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [proper_scoring.py](../../solved/proper_scoring.py); tests: [test_proper_scoring.py](../../tests/test_proper_scoring.py).
