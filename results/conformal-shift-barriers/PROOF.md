# Weighted Conformal Prediction under Covariate Shift: Coverage Sandwiches and ESS Barriers

## Problem Statement

Establish sharp, distribution-free finite-sample guarantees and impossibility barriers for exchangeable and weighted conformal prediction (WCP) on a pooled score set $s : \mathrm{Fin}(n+1) \to \mathbb{R}$ with normalized importance weights $p : \mathrm{Fin}(n+1) \to \mathbb{R}_{\ge 0}$ ($\sum_{i=0}^n p_i = 1$) and miscoverage level $\alpha \in (0, 1)$:

1. Prove the exact finite-sample WCP calibration-quantile equivalence (with arbitrary ties), exact coverage validity $1 - \alpha \le \mathrm{Cov}_p$, exact distinct-score overcoverage ceiling $\mathrm{Cov}_p < 1 - \alpha + \max_i p_i$, and exchangeable specialization $1 - \alpha \le \mathrm{Cov} < 1 - \alpha + \frac{1}{n+1}$.
2. Characterize exactly when WCP outputs the trivial full prediction set $\mathbb{R}$.
3. Prove the **sharp Kish effective-sample-size ($n_{\mathrm{eff}} = 1 / \sum p_i^2$) triviality-mass impossibility barrier**, establishing a strict positive lower bound on the shifted target probability of trivial infinite sets whenever $n_{\mathrm{eff}} < 1/\alpha$, together with the exact quadratic sufficiency threshold $n_{\mathrm{eff}} \ge 1/\alpha^2$.
4. Establish exact finite-sample coverage stability under misspecified estimated weights $\hat{p}$ via Total Variation, Pinsker's inequality, and the non-vacuous Bretagnolle–Huber inequality.
5. Prove the exact Kish-$n_{\mathrm{eff}}$ vs. Pearson $\chi^2$ divergence identity $n_{\mathrm{eff}}(p) = (n+1)/(1 + \chi^2(p \| u))$ and uniform-weight rigidity.

## Literature Context and Novelty Boundaries

- Weighted conformal prediction under covariate shift and its finite-sample quantile lemma were introduced by Tibshirani, Barber, Candès, and Ramdas (*NeurIPS* **32** (2019)); non-exchangeable / TV-stable conformal coverage bounds were developed by Barber, Candès, Ramdas, and Tibshirani (*Ann. Stat.* **51** (2023), 816–845).
- **What is genuinely new and sharpened in this entry:**
  1. **Theorem 20.3 (Kish-ESS Triviality-Mass Lower Bound):** While prior work notes qualitatively that small $n_{\mathrm{eff}}$ causes infinite WCP intervals, we prove the **exact sharp target-probability floor**
     $$\sum_{i : p_i > \alpha} p_i \ge \frac{1 - \alpha\, n_{\mathrm{eff}}}{(1 - \alpha)\, n_{\mathrm{eff}}} > 0 \qquad \text{whenever } n_{\mathrm{eff}} < \frac{1}{\alpha},$$
     paired with the exact quadratic non-triviality sufficiency threshold $n_{\mathrm{eff}} \ge 1/\alpha^2$ guaranteeing zero trivial intervals and overcoverage $< 1/\sqrt{n_{\mathrm{eff}}}$.
  2. **Unified Finite-Sample TV + Pinsker + Bretagnolle–Huber Stability Chain:** Links exact leave-one-out conformal combinatorics directly to the formally verified `Formal.Stats.Divergence` divergence suite in Lean 4.

## Main Theorems

### Theorem 20.1 (Weighted & Exchangeable Conformal Coverage Sandwich)

Let $t^* = \min\{s_m : \sum_{s_i \le s_m} p_i \ge 1 - \alpha\}$. For every index $k \in \mathrm{Fin}(n+1)$:

$$s_k \le t^* \iff \sum_{j \neq k,\, s_j < s_k} p_j < 1 - \alpha, \qquad 1 - \alpha \le \sum_{k : s_k \le t^*} p_k.$$

When scores $s$ are injective, $\sum_{k : s_k \le t^*} p_k < 1 - \alpha + \max_i p_i$ (specializing to $< 1 - \alpha + \frac{1}{n+1}$ for uniform exchangeable weights).

### Theorem 20.2 (Exact Trivial-Set Characterization)

For any held-out test index $k$, WCP accepts every score $r \in \mathbb{R}$ (outputting the trivial full set $\mathbb{R}$) **if and only if** $p_k > \alpha$.

### Theorem 20.3 (Kish-ESS Triviality-Mass & Non-Triviality Barrier)

With $n_{\mathrm{eff}} = 1 / \sum_{i=0}^n p_i^2$:
1. $1 / n_{\mathrm{eff}} \le \max_i p_i \le 1 / \sqrt{n_{\mathrm{eff}}}$;
2. Whenever $n_{\mathrm{eff}} < 1 / \alpha$, the shifted target probability of trivial infinite sets obeys $\sum_{i : p_i > \alpha} p_i \ge \frac{1 - \alpha n_{\mathrm{eff}}}{(1 - \alpha) n_{\mathrm{eff}}} > 0$;
3. Whenever $n_{\mathrm{eff}} \ge 1 / \alpha^2$, every index satisfies $p_i \le \alpha$ (zero trivial infinite sets).

### Theorem 20.4 (Weight-Misspecification TV, Pinsker & Bretagnolle–Huber Floors)

Running WCP with estimated weights $\hat{p}$ ($\forall i, p_i \neq 0 \implies \hat{p}_i > 0$) yields true target coverage $\mathrm{Cov}_p(\hat{t}^*)$ bounded below by:

$$\mathrm{Cov}_p(\hat{t}^*) \ge 1 - \alpha - \mathrm{TV}(p, \hat{p}) \ge \max\!\left(1 - \alpha - \sqrt{\frac{\mathrm{KL}(p \| \hat{p})}{2}},\; 1 - \alpha - \sqrt{1 - e^{-\mathrm{KL}(p \| \hat{p})}}\right).$$

### Theorem 20.5 (Kish-ESS vs. Pearson $\chi^2$ Identity)

$$n_{\mathrm{eff}}(p) = \frac{n + 1}{1 + \chi^2(p \| u)}, \qquad 1 \le n_{\mathrm{eff}}(p) \le n + 1,$$

with $n_{\mathrm{eff}}(p) = n + 1$ if and only if $p_i = \frac{1}{n+1}$ for all $i$.

## Verification

- Formal Lean 4.34.1 / Mathlib proofs: [`Formal.Stats.ConformalShift`](../../formal/Formal/Stats/ConformalShift.lean) (audited strictly against `[propext, Classical.choice, Quot.sound]` in [`FormalTests.Axioms`](../../formal/FormalTests/Axioms.lean)).
- Exact rational certificates and tests: [`solved/conformal_shift.py`](../../solved/conformal_shift.py) and [`tests/test_conformal_shift.py`](../../tests/test_conformal_shift.py).
