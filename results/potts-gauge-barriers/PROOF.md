# Potts Sequence-Model Zero-Sum Gauge Optimality, Chow–Liu Tree KL, and Multi-Information Barriers

## Problem Statement and Prior Literature

Pairwise Potts graphical models (Direct Coupling Analysis) and tree-structured dependence approximations underpin coevolutionary sequence modeling and protein contact inference. Three fundamental mathematical invariants govern them: gauge freedom in coupling norms, irreducible independent-site approximation error, and exact tree-structure KL optimality.

Primary foundations in the literature include:
- **Zero-sum (Ising) gauge for Potts contact inference:** Ekeberg, Lövkvist, Lan, Weigt, and Aurell (2013), *Improved contact prediction in proteins: Using pseudolikelihoods to infer Potts models*, Phys. Rev. E 87(1):012707 ([DOI:10.1103/PhysRevE.87.012707](https://doi.org/10.1103/PhysRevE.87.012707)).
- **Optimal tree approximation by maximum-mutual-information spanning trees:** Chow and Liu (1968), *Approximating discrete probability distributions with dependence trees*, IEEE Trans. Inf. Theory 14(3):462–467 ([DOI:10.1109/TIT.1968.1054142](https://doi.org/10.1109/TIT.1968.1054142)).

### What Is Proved Here (Exact Algebraic Orthogonality and Information-Theoretic Laws)

Every claim below is machine-checked from first principles in Lean 4.34.1 / Mathlib with zero `sorry`s and standard axioms only (`[propext, Classical.choice, Quot.sound]`):

1. **Exact Zero-Sum Gauge Pythagorean Frobenius Optimality (`zero_sum_gauge_optimality`):**
   Projecting any pairwise coupling matrix $J \in \mathbb{R}^{q_1 \times q_2}$ to $\tilde{J}(a, b) = J(a, b) - \bar{J}(a, \cdot) - \bar{J}(\cdot, b) + \bar{J}(\cdot, \cdot)$ enforces $\sum_b \tilde{J}(a, b) = 0$ and $\sum_a \tilde{J}(a, b) = 0$. Across **every** gauge-equivalent coupling $J'(a, b) = J(a, b) + f(a) + g(b)$,
   $$\|J'\|_F^2 = \|\tilde{J}\|_F^2 + \|J' - \tilde{J}\|_F^2 \ge \|\tilde{J}\|_F^2,$$
   with equality **if and only if** $J' = \tilde{J}$.

2. **Exact Boltzmann Gauge Invariance (`gauge_invariant_boltzmann`):**
   Absorbing row/column shifts into zero-sum single-site fields $(\tilde{h}_1, \tilde{h}_2)$ preserves the exact Boltzmann probability $p(a, b)$ identically across all $(a, b)$.

3. **Exact Multi-Information Independent-Site Floor (`multi_info_indep_floor`):**
   For any positive joint distribution $p(a, b)$ and product model $r_1 \otimes r_2$,
   $$D_{\mathrm{KL}}(p \| r_1 \otimes r_2) = I(X_1; X_2) + D_{\mathrm{KL}}(p_1 \| r_1) + D_{\mathrm{KL}}(p_2 \| r_2) \ge I(X_1; X_2) \ge 0.$$

4. **Exact Chow–Liu Rooted-Tree KL Decomposition (`chow_liu_tree_optimality`):**
   For any loop-free rooted dependence graph $(r, \mathrm{par})$ on $L$ sites over alphabet `Fin q`, the empirical conditional tree distribution $p_T$ satisfies
   $$D_{\mathrm{KL}}(p \| p_T) = \underbrace{D_{\mathrm{KL}}\!\left(p \,\Big\|\, \prod_i p_i\right)}_{\text{Total Correlation}} - \sum_{i \neq r} I\bigl(X_i; X_{\mathrm{par}(i)}\bigr) \;\le\; D_{\mathrm{KL}}(p \| q_T)$$
   for every alternative conditional parameterization $q_T$ on the same tree—proving simultaneously that empirical conditionals are KL-optimal on a fixed tree and that maximum-weight mutual-information spanning trees globally minimize $D_{\mathrm{KL}}(p \| q_T)$.

5. **Exact Exponential-Family Log-Partition Bregman–KL Convexity (`potts_logz_convexity`):**
   For $Z(\theta) = \sum_{x \in s} \exp(\theta \phi(x))$, $\ln Z(\theta_2) - \ln Z(\theta_1) - (\theta_2 - \theta_1)\mathbb{E}_{\theta_1}[\phi] = D_{\mathrm{KL}}(p_{\theta_1} \| p_{\theta_2}) \ge 0$, yielding the exact Jensen–Bregman convexity gap $\lambda \ln Z(\theta_1) + (1 - \lambda)\ln Z(\theta_2) - \ln Z(\theta_\lambda) = \lambda D_{\mathrm{KL}}(p_{\theta_\lambda} \| p_{\theta_1}) + (1 - \lambda) D_{\mathrm{KL}}(p_{\theta_\lambda} \| p_{\theta_2}) \ge 0$.

## Verification

- **Lean 4.34.1 / Mathlib:** All five theorems are formally verified in [`Formal/Physics/PottsGauge.lean`](../../formal/Formal/Physics/PottsGauge.lean) and audited in [`FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
- **Exact rational & floating-point certificates:** Implemented in [`solved/potts_gauge.py`](../../solved/potts_gauge.py) and tested in [`tests/test_potts_gauge.py`](../../tests/test_potts_gauge.py).
