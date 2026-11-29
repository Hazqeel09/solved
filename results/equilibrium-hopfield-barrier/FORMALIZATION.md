# Formal statement correspondence

All five theorems of [PROOF.md](PROOF.md) are formalized in the Lean 4.34.1 / Mathlib project
`formal/` in
[`formal/Formal/Biophysics/HopfieldBarrier.lean`](../../formal/Formal/Biophysics/HopfieldBarrier.lean).

| Mathematical object or theorem | Lean definition or theorem |
|---|---|
| 1D equilibrium rational response $r(x) = N(x)/D(x)$ and quotient-rule derivative $r'(x)$ | `Solved.Biophysics.Hopfield.polyResp`, `respDeriv`, `polyResp_hasDerivAt` |
| Theorem 1.1: exact double-sum semilog derivative identity $D(x)^2 x r'(x) = \sum_{i,j} (i-j)\alpha_i(\beta_j-\alpha_j)x^{i+j}$ | `Solved.Biophysics.Hopfield.semilog_deriv_double_sum` |
| Theorem 1.2: pointwise occupancy–sharpness Hopfield barrier $|x r'(x)| \le n r(x)(1 - r(x))$ | `Solved.Biophysics.Hopfield.pointwise_sharpness_bound` |
| Theorem 1.3: single-point Hill rigidity ($x_0 r'(x_0) = n r(x_0)(1 - r(x_0)) \implies$ Hill function of degree $n$) | `Solved.Biophysics.Hopfield.pointwise_sharpness_rigidity` |
| Corollary 1e: global Hopfield barrier $|x r'(x)| \le n/4$ | `Solved.Biophysics.Hopfield.global_hopfield_barrier` |
| Theorem 2: superselectivity–occupancy conservation law $x r'(x)/r(x) + n r(x) \le n$ | `Solved.Biophysics.Hopfield.superselectivity_tradeoff` |
| Multi-species response $r(\mathbf{x})$ and fold capacity $C(\mathbf{x}, \mathbf{x}'; \mathbf{n})$ | `Solved.Biophysics.Hopfield.multiResp`, `foldCapacity` |
| Theorem 3.1: multi-species finite-fold odds-ratio Hopfield barrier $r(\mathbf{x}')(1-r(\mathbf{x})) \le C\,r(\mathbf{x})(1-r(\mathbf{x}'))$ | `Solved.Biophysics.Hopfield.multi_odds_ratio_barrier` |
| Theorem 3.2: 1D finite-fold Hill rigidity | `Solved.Biophysics.Hopfield.finite_fold_hill_rigidity` |
| Theorem 4.1a: sharp multi-species occupancy-separation ceiling $|r(\mathbf{x}') - r(\mathbf{x})| \le (\sqrt{C} - 1)/(\sqrt{C} + 1)$ | `Solved.Biophysics.Hopfield.multi_occupancy_separation` |
| Theorem 4.1b: exact $\tanh$ representation $(\sqrt{C} - 1)/(\sqrt{C} + 1) = \tanh(\frac{1}{4}\sum_k n_k |\ln(x'_k/x_k)|)$ | `Solved.Biophysics.Hopfield.separation_ceiling_eq_tanh` |
| Theorem 4.2: explicit two-corner equilibrium logic-gate Hill witness attaining both Theorem 3.1 and Theorem 4.1 | `Solved.Biophysics.Hopfield.multi_hopfield_attained` |
| Theorem 5: minimum valency / therapeutic-window architectural lower bound | `Solved.Biophysics.Hopfield.therapeutic_window_valency` |

Every registered theorem is checked by `#guard_msgs` in
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) to depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit`, or
`native_decide`.

**Outside this formalization.** The derivation of equilibrium rational responses $0 \le \alpha_{\mathbf{i}} \le \beta_{\mathbf{i}}$ from detailed-balanced Markov graphs (the linear framework) is cited from Martinez-Corral et al. (2024). Decimal table values are verified in Python.
