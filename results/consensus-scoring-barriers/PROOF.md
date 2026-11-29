# Probabilistic Consensus Scoring, Log-Odds Ambiguity, and Prior-Shift Calibration

## Problem Statement

Establish exact information-geometric identities governing linear (arithmetic) and logarithmic (log-odds / geometric) opinion pools over finite outcome spaces $\alpha$, together with exact prior-shift calibration:

1. Prove strict propriety of the Brier score and the exact Krogh–Vedelsby ensemble ambiguity decomposition for linear pooling.
2. Prove the exact generalized Chernoff affinity bound $Z_w = \sum_x \prod_m P_m(x)^{w_m} \le 1$, the exact KL ambiguity decomposition $\mathrm{KL}(Q \| P_{\mathrm{log}}) = \sum_m w_m \mathrm{KL}(Q \| P_m) - C_w(P)$ (where $C_w(P) = -\ln Z_w \ge 0$), and forward-KL centroid optimality of $P_{\mathrm{log}}$.
3. Derive the **exact comparison identity** between linear and logarithmic opinion pools under arbitrary ground truth $Q$, together with universal divergence bounds and an **exact Jeffreys disagreement symmetry law**.
4. Prove reverse-KL centroid optimality of linear pooling, the exact Shannon entropy-excess identity $\mathrm{JSD}_w(P) = H(P_{\mathrm{lin}}) - \sum_m w_m H(P_m)$, and the sharp weight-entropy ceiling $\mathrm{JSD}_w(P) \le H(w)$.
5. Prove exact Bayes posterior log-odds recalibration under class-prevalence shift and strict ranking (ROC-AUC) invariance.

## Literature Context and Novelty Boundaries

- Strictly proper scoring rules (Gneiting and Raftery, *JASA* **102** (2007), 359–378), Krogh–Vedelsby ambiguity decomposition (*NeurIPS* **7** (1995)), KL-minimizing opinion pools (Abbas, *Decision Analysis* **6** (2009), 25–37; Heskes, *NeurIPS* **10** (1998)), and Bayes prior-shift adjustment (Saerens, Latinne, and Decaestecker, *Neural Comput.* **14** (2002), 21–41) are classical foundations.
- **What is new and sharpened in this entry:**
  1. **Theorem 21.3 (Exact Linear-vs.-Log-Pool Comparison & Jeffreys Disagreement Symmetry):** Expressing the pointwise AM–GM log-ratio $\delta(x) = \ln(P_{\mathrm{lin}}(x)/\prod_m P_m(x)^{w_m}) \ge 0$ yields the exact universal comparison identity
     $$\mathrm{KL}(Q \| P_{\mathrm{lin}}) - \mathrm{KL}(Q \| P_{\mathrm{log}}) = C_w(P) - \mathbb{E}_Q[\delta],$$
     giving an exact decision criterion separating log-pool dominance ($\mathbb{E}_Q[\delta] < C_w(P)$) from linear-pool dominance under single-model support veto ($\mathbb{E}_Q[\delta] > C_w(P)$), proving the universal sandwich $\mathrm{KL}(P_{\mathrm{log}} \| P_{\mathrm{lin}}) \le C_w(P) \le \mathbb{E}_{P_{\mathrm{lin}}}[\delta]$ and the **exact Jeffreys symmetry** $\mathrm{KL}(P_{\mathrm{log}} \| P_{\mathrm{lin}}) + \mathrm{KL}(P_{\mathrm{lin}} \| P_{\mathrm{log}}) = \mathbb{E}_{P_{\mathrm{lin}}}[\delta] - \mathbb{E}_{P_{\mathrm{log}}}[\delta]$.

## Main Theorems

### Theorem 21.1 (Brier Strict Propriety & Ambiguity Decomposition)

$$B(Q, R) - B(Q, Q) = \sum_x (Q(x) - R(x))^2 \ge 0, \qquad B(Q, P_{\mathrm{lin}}) = \sum_m w_m B(Q, P_m) - \sum_m w_m \sum_x (P_m(x) - P_{\mathrm{lin}}(x))^2.$$

### Theorem 21.2 (Logarithmic Pooling Exact Chernoff Ambiguity & Forward-KL Centroid)

With $Z_w = \sum_x \prod_m P_m(x)^{w_m} \in (0, 1]$ and $C_w(P) = -\ln Z_w \ge 0$:

$$\mathrm{KL}(Q \| P_{\mathrm{log}}) = \sum_m w_m\,\mathrm{KL}(Q \| P_m) - C_w(P), \qquad \sum_m w_m\,\mathrm{KL}(P_{\mathrm{log}} \| P_m) = C_w(P) \le \sum_m w_m\,\mathrm{KL}(Q \| P_m).$$

### Theorem 21.3 (Linear vs. Log-Pool Exact Comparison & Jeffreys Symmetry)

With $\delta(x) = \ln\!\bigl(P_{\mathrm{lin}}(x) / \prod_m P_m(x)^{w_m}\bigr) \ge 0$:

$$\mathrm{KL}(Q \| P_{\mathrm{lin}}) - \mathrm{KL}(Q \| P_{\mathrm{log}}) = C_w(P) - \sum_x Q(x)\,\delta(x),$$
$$\mathrm{KL}(P_{\mathrm{log}} \| P_{\mathrm{lin}}) \le C_w(P) \le \sum_x P_{\mathrm{lin}}(x)\,\delta(x),$$
$$\mathrm{KL}(P_{\mathrm{log}} \| P_{\mathrm{lin}}) + \mathrm{KL}(P_{\mathrm{lin}} \| P_{\mathrm{log}}) = \sum_x P_{\mathrm{lin}}(x)\,\delta(x) - \sum_x P_{\mathrm{log}}(x)\,\delta(x).$$

### Theorem 21.4 (Linear-Pool Jensen–Shannon Centroid & Weight-Entropy Ceiling)

$$\sum_m w_m\,\mathrm{KL}(P_m \| R) = \mathrm{JSD}_w(P) + \mathrm{KL}(P_{\mathrm{lin}} \| R), \qquad 0 \le \mathrm{JSD}_w(P) = H(P_{\mathrm{lin}}) - \sum_m w_m H(P_m) \le H(w).$$

### Theorem 21.5 (Bayes Prior-Shift Log-Odds Recalibration & Ranking Invariance)

Under prior shift $\pi_0 \to \pi_1 \in (0, 1)$ with fixed class-conditional likelihood ratios $L > 0$,

$$\mathrm{logit}\bigl(p(\pi_1, L)\bigr) = \mathrm{logit}\bigl(p(\pi_0, L)\bigr) + \ln\frac{\pi_1(1 - \pi_0)}{\pi_0(1 - \pi_1)}, \qquad p(\pi_0, L) < p(\pi_0, L') \iff p(\pi_1, L) < p(\pi_1, L').$$

## Verification

- Formal Lean 4.34.1 / Mathlib proofs: [`Formal.Stats.Consensus`](../../formal/Formal/Stats/Consensus.lean) (audited strictly against `[propext, Classical.choice, Quot.sound]` in [`FormalTests.Axioms`](../../formal/FormalTests/Axioms.lean)).
- Exact certificates and tests: [`solved/consensus_scoring.py`](../../solved/consensus_scoring.py) and [`tests/test_consensus_scoring.py`](../../tests/test_consensus_scoring.py).
