# Formalization: `wyman-ph-switch-barriers`

- **Lean module:** [`formal/Formal/Biophysics/WymanLinkage.lean`](../../formal/Formal/Biophysics/WymanLinkage.lean)
- **Toolchain:** Lean 4.34.1 + Mathlib (pinned in `formal/lake-manifest.json`)
- **Axiom audit:** Registered in `formal/FormalTests/Axioms.lean` and `docs/formalization-mathlib.json`; all six theorems depend only on `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `admit`, or `native_decide`.

## Verified Theorem Map

| Theorem | Lean declaration (`Solved.Biophysics.Wyman.*`) | Summary |
|---|---|---|
| Theorem 1 | `wyman_linkage_deriv` | Exact Wyman derivative $\frac{d}{dx}\ln K_{\mathrm{app}}(e^x) = \nu_B - \nu_U \in [-k, k]$ and proton-uptake monotonicity $\frac{d}{dx}\nu_B = \mathrm{Var}_B(J) \ge 0$ |
| Theorem 2 | `ph_switch_global_ceiling` | Universal coupled $k$-site switch ceiling $|\ln(K_{\mathrm{app}}(h_1)/K_{\mathrm{app}}(h_2))| \le k\ln(h_2/h_1)$ |
| Theorem 3 | `single_site_optimal_pka_ceiling` | Exact remainder identity for $S^*(r, \rho) = ((1 + \sqrt{\rho r})/(\sqrt{r} + \sqrt{\rho}))^2 < \min(r, \rho)$ and unique midpoint attainment |
| Theorem 4 | `ph_switch_affinity_pareto_law` | Exact single-site linear conservation identity $S + (r - 1) R(h_1) \le r$ |
| Theorem 5 | `multisite_ph_pareto_conservation` | Exact $k$-site Pareto conservation law $S_{\mathrm{tot}}^{1/k} + (r - 1) R_{\mathrm{tot}}^{1/k} \le r$ |
| Theorem 6 | `solubility_permeability_law` | Exact Henderson–Hasselbalch solubility–permeability product conservation and pH-ratio ceiling |
