# Formalization: `distribution-shift-barriers`

- **Lean module:** [`formal/Formal/Stats/DistributionShift.lean`](../../formal/Formal/Stats/DistributionShift.lean) (building on `Formal.Stats.Divergence` and `Formal.Stats.GoodhartBounds`)
- **Toolchain:** Lean 4.34.1 + Mathlib (exact commit pinned in `formal/lake-manifest.json`)
- **Axiom audit:** Registered in `formal/FormalTests/Axioms.lean` and `docs/formalization-mathlib.json`; all eight theorems depend only on `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `admit`, or `native_decide`.

## Verified Theorem Map

| Theorem | Lean declaration (`Solved.Stats.Shift.*`) | Summary |
|---|---|---|
| Theorem 1 | `tv_risk_shift_envelope` | Sharp oscillation TV risk-shift bound $|\mathbb{E}_Q[\ell] - \mathbb{E}_P[\ell]| \le (b - a)\,\mathrm{TV}(P, Q)$ and two-level attainment witness |
| Theorem 2 | `iw_variance_explosion` | Exact IW unbiasedness, second-moment identity, variance decomposition $\mathbb{E}_Q[(w - 1)\ell^2] + \mathrm{Var}_Q(\ell)$, lower bounds for $\ell \ge c \ge 0$, and $\mathrm{Var}_P(w) = \chi^2(Q \| P)$ |
| Theorem 3 | `ben_david_domain_adapt_bound` | Sharp constant-1 Ben-David domain adaptation bound, covariate-shift specialization, and concept-drift floor $\sum \min(P, Q)|f_P - f_Q|$ with attainment |
| Theorem 4 | `wasserstein1_risk_shift` | General Kantorovich–Rubinstein coupling shift bound for $L$-Lipschitz losses and explicit optimal $0$-$1$ coupling attaining $\mathrm{TV}(P, Q)$ |
| Theorem 5 | `multi_target_bayes_conflict` | Multi-target Pythagorean risk decomposition, mixture and minimax worst-target floor $\mathcal{C}(\pi, P, y)$, and shared-marginal pairwise formula |
| Theorem 6 | `active_anchoring_chi2_collapse` | Universal support-independent cap $\chi^2(Q \| P_\lambda) \le (1 - \lambda)/\lambda$, disjoint-support equality characterization, exact linear contraction in $\lambda$, and $(1 - \lambda)\chi^2(Q \| P)$ bound |
| Theorem 7 | `clipped_iw_bias_variance_tradeoff` | Sharp clipped-IW bias bound $0 \le \mathrm{bias} \le \frac{B}{4M}(1 + \chi^2(Q \| P))$ and distribution-free variance cap $\mathrm{Var}_P(w_M \ell) \le B^2 M$ |
| Theorem 8 | `shift_envelope_hierarchy` | Unified TV / Pinsker / Popoviciu / $\chi^2$ shift-envelope hierarchy |
