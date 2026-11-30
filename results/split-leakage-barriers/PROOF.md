# Scaffold-Split Leakage, Y-Randomization Projection Floors, and Applicability-Domain Minimax Envelopes

## Problem Statement and Prior Literature

Evaluating predictive models on clustered chemical or biological datasets requires quantifying three distinct generalization failure modes: scaffold-memorization leakage under random splits, spurious $R^2$ inflation under Y-randomization in high-dimensional spaces, and out-of-domain minimax uncertainty beyond the training applicability domain.

Primary foundations in the literature include:
- **Molecular scaffolds and clustered dataset structure:** Bemis and Murcko (1996), *The Properties of Known Drugs. 1. Molecular Frameworks*, J. Med. Chem. 39(15):2887–2893 ([DOI:10.1021/jm9602928](https://doi.org/10.1021/jm9602928)).
- **Y-randomization validation in QSAR/QSPR:** Rücker, Rücker, and Meringer (2007), *y-Randomization and its Variants in QSPR/QSAR*, J. Chem. Inf. Model. 47(6):2345–2357 ([DOI:10.1021/ci700157b](https://doi.org/10.1021/ci700157b)).
- **Lipschitz function extensions on metric spaces:** McShane (1934), *Extension of range of functions*, Bull. Am. Math. Soc. 40(12):837–842 ([DOI:10.1090/S0002-9904-1934-05978-0](https://doi.org/10.1090/S0002-9904-1934-05978-0)).

### What Is Proved Here (Exact Non-Asymptotic Leakage and Minimax Laws)

Every claim below is machine-checked from first principles in Lean 4.34.1 / Mathlib with zero `sorry`s and standard axioms only (`[propext, Classical.choice, Quot.sound]`):

1. **Exact Scaffold-Split Memorization Leakage Floor (`scaffold_leakage_floor`):**
   On a dataset of $N = \sum_{g \in G} m_g$ items partitioned into $|G|$ scaffolds of integer sizes $m_g \ge 1$ ($\bar{m} = N / |G|$) under independent train fraction $f \in (0, 1)$, a pure scaffold-memorizer with out-of-scaffold risk $R_{\mathrm{OOD}}$ and in-scaffold risk $R_{\mathrm{in}}$ enjoys spurious random-split risk reduction $R_{\mathrm{OOD}} - R_{\mathrm{rand}} = p_{\mathrm{coll}}(R_{\mathrm{OOD}} - R_{\mathrm{in}})$. By Chebyshev size-biased dominance, Jensen concavity, and non-singleton redundancy:
   $$p_{\mathrm{unif}} = \frac{1}{|G|}\sum_{g \in G}\bigl(1 - (1 - f)^{m_g - 1}\bigr) \;\le\; \min\bigl(p_{\mathrm{coll}},\; 1 - (1 - f)^{\bar{m} - 1}\bigr), \qquad p_{\mathrm{coll}} \ge f\left(1 - \frac{1}{\bar{m}}\right).$$

2. **Kish Intra-Cluster Variance Inflation & Effective Sample Size (`kish_cluster_design_effect`):**
   With $G$ clusters of size $m$ and intra-cluster correlation $\rho \in [0, 1]$, the design effect $D_{\mathrm{eff}} = 1 + (m - 1)\rho \in [1, m]$ yields effective sample size $N_{\mathrm{eff}} = Gm / D_{\mathrm{eff}} \in [G, Gm]$, collapsing to $N_{\mathrm{eff}} = G$ at $\rho = 1$.

3. **Exact Y-Randomization Linear Projection Null $R^2$ Floor (`y_randomization_null_r2`):**
   For any symmetric idempotent projection matrix $P$ ($P^\top = P, P^2 = P$) and any finite zero-mean isotropic random label ensemble ($\mathbb{E}[y_i y_j] = \sigma^2 \delta_{ij}$),
   $$\mathbb{E}[\|P y\|^2] = \sigma^2 \mathrm{tr}(P), \qquad \mathbb{E}[\|y\|^2] = n \sigma^2, \qquad \frac{\mathbb{E}[\|P y\|^2]}{\mathbb{E}[\|y\|^2]} = \frac{\mathrm{tr}(P)}{n}.$$

4. **Exact McShane–Whitney Applicability-Domain Minimax Envelope (`mcshane_whitney_minimax`):**
   On any pseudometric space $(X, d)$ with $L$-Lipschitz-consistent training data $\{(x_i, y_i)\}_{i=1}^n$, the envelopes $f_-(z) = \max_i(y_i - L d(z, x_i))$ and $f_+(z) = \min_i(y_i + L d(z, x_i))$ are both $L$-Lipschitz interpolants bracketing every $L$-Lipschitz interpolant $f$. The midpoint predictor $\hat{f}(z) = \frac{1}{2}(f_-(z) + f_+(z))$ uniquely achieves minimax pointwise error $\frac{1}{2}(f_+(z) - f_-(z)) \le L \min_i d(z, x_i)$.

5. **Exact Leave-One-Out Leverage Identity (`loo_leverage_identity`):**
   For any self-consistent linear smoother with diagonal leverages $H_{ii} < 1$, exact LOO residuals satisfy $y_i - \tilde{y}_i = \frac{y_i - \hat{y}_i}{1 - H_{ii}}$, proving training MSE never exceeds LOO-CV MSE whenever $0 \le H_{ii} < 1$.

## Verification

- **Lean 4.34.1 / Mathlib:** All five theorems are formally verified in [`Formal/Stats/SplitLeakage.lean`](../../formal/Formal/Stats/SplitLeakage.lean) and audited in [`FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
- **Exact rational certificates & unit tests:** Implemented in [`solved/split_leakage.py`](../../solved/split_leakage.py) and tested in [`tests/test_split_leakage.py`](../../tests/test_split_leakage.py).
