# Formalization: `active-design-optimality`

- **Lean module:** [`formal/Formal/Stats/ExperimentalDesign.lean`](../../formal/Formal/Stats/ExperimentalDesign.lean)
- **Toolchain:** Lean 4.34.1 + Mathlib (exact commit pinned in `formal/lake-manifest.json`)
- **Axiom audit:** Registered in `formal/FormalTests/Axioms.lean` and `docs/formalization-mathlib.json`; all nine theorems depend only on `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `admit`, or `native_decide`.

## Verified Theorem Map

| Theorem | Lean declaration (`Solved.Stats.Design.*`) | Summary |
|---|---|---|
| Theorem 1 | `sherman_morrison_update` | Exact rank-1 inverse update $(A + v v^\top)^{-1}$ and predictive variance drop $(u^\top A^{-1} v)^2/(1 + v^\top A^{-1} v) \ge 0$ |
| Theorem 2 | `matrix_det_lemma` | Schur-complement proof of $\det(I + u v^\top) = 1 + v^\top u$, $\det(A + v v^\top) = \det(A)(1 + v^\top A^{-1} v)$, and rank-1 MI gain |
| Theorem 3 | `mi_monotone_submodular` | Monotonicity, submodularity of Gaussian MI, and equality iff $v^\top A^{-1} w = 0$ |
| Theorem 4 | `two_candidate_corr_loss` | Exact 2-candidate ratio $(1 + s_1)(1 + s_2) - c^2$ and correlation subadditivity |
| Theorem 5 | `batch_mi_subadditive` | Induction over $k$-batches proving $\Delta I(A \to A + \sum v_i v_i^\top) \le \frac{1}{2}\sum \ln(1 + v_i^\top A^{-1} v_i)$ |
| Theorem 6 | `equicorrelated_batch_mi` | Exact closed-form $\det(I_k + K(s, \rho))$ and strict monotonicity on $\rho \in [0, 1]$ for $k \ge 2$ |
| Theorem 7 | `kiefer_wolfowitz_equiv` | Complete Kiefer–Wolfowitz Equivalence Theorem: trace identity $= d$, minimax floor $\ge d$, exact directional derivative $q(x) - d$, and D-opt $\iff$ G-opt |
| Theorem 8 | `a_opt_d_opt_trace_chain` | Spectral A-opt / D-opt / Fisher-trace chain $(\operatorname{tr}(\Lambda)/d)^{-1} \le (\det\Lambda)^{-1/d} \le \operatorname{tr}(\Lambda^{-1})/d$ |
| Theorem 9 | `greedy_submodular_ratio` | Nemhauser–Wolsey–Fisher one-step contraction, exact finite-$k$ ratio $1 - (1 - 1/k)^m$, and universal $1 - e^{-1}$ lower bound |
