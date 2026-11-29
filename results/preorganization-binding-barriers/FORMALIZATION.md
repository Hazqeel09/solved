# Formalization: `preorganization-binding-barriers`

- **Lean module:** [`formal/Formal/Biophysics/Preorganization.lean`](../../formal/Formal/Biophysics/Preorganization.lean) (building on `Formal.Stats.Divergence` and `Formal.Stats.GoodhartBounds`)
- **Toolchain:** Lean 4.34.1 + Mathlib (pinned in `formal/lake-manifest.json`)
- **Axiom audit:** Registered in `formal/FormalTests/Axioms.lean` and `docs/formalization-mathlib.json`; all five theorems depend only on `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `admit`, or `native_decide`.

## Verified Theorem Map

| Theorem | Lean declaration (`Solved.Biophysics.Preorg.*`) | Summary |
|---|---|---|
| Theorem 1 | `reorganization_kl_decomp` | Exact binding free-energy KL decomposition and strain–entropy conservation identity |
| Theorem 2 | `rigidification_gain_and_penalty` | Exact rigidification shift $\beta^{-1}\ln(p_A/q_A)$, gain/over-rigidification iff $p_A < q_A$, ideal conservation, and binary-KL ceiling |
| Theorem 3 | `cs_relaxation_tricotomy` | Exact global tricotomy for 3-state Conformational Selection $k_{\mathrm{obs}}(c)$ (invariance, kinetic reversal for $k_{\mathrm{off}} < k_1$, decrease for $k_1 < k_{\mathrm{off}}$) |
| Theorem 4 | `cs_if_flux_crossover_law` | Exact unique CS/IF crossover concentration $c^*$ and strict pathway-dominance regions |
| Theorem 5 | `reorganization_variance_ceiling` | Quadratic interaction-variance ceiling $\Delta F_{\mathrm{reorg}} \le \frac{1}{2}\beta \sigma_V^2$ |
