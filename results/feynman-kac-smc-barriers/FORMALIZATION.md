# Formalization: `feynman-kac-smc-barriers`

- **Lean module:** [`formal/Formal/Physics/FeynmanKacSMC.lean`](../../formal/Formal/Physics/FeynmanKacSMC.lean) (building on `Formal.Stats.Divergence` and `Formal.Stats.GoodhartBounds`)
- **Toolchain:** Lean 4.34.1 + Mathlib (exact commit pinned in `formal/lake-manifest.json`)
- **Axiom audit:** Registered in `formal/FormalTests/Axioms.lean` and `docs/formalization-mathlib.json`; all eight theorems depend only on `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `admit`, or `native_decide`.

## Verified Theorem Map

| Theorem | Lean declaration (`Solved.Physics.SMC.*`) | Summary |
|---|---|---|
| Theorem 1 | `fk_telescoping_normalizer` | Discrete-time Feynman–Kac unnormalized/normalized recursion and exact telescoping identity $\sum_x \gamma_T(x) = \prod_{k < T} Z_k$ |
| Theorem 2 | `empirical_ess_bounds` | Kish ESS sandwich $1 \le \mathrm{ESS}(w) \le N$, exact $\mathrm{ESS} = N / (1 + \mathrm{CV}^2)$, and exact uniformity / single-survivor rigidity |
| Theorem 3 | `sis_exponential_ess_collapse` | Exact product-law factorization $1 + \chi^2 = \prod (1 + \chi^2_t)$, additive $D_2 = \sum D_{2,t}$, and exponential relESS collapse $\le e^{-\delta T}$ |
| Theorem 4 | `chatterjee_diaconis_kl_barrier` | Non-asymptotic Chatterjee–Diaconis KL + varentropy $L^1$ error lower bound on $N$ i.i.d. importance-sampling draws |
| Theorem 5 | `smc_annealing_bridge_collapse` | Sharp Gaussian-tight tempering bound $D_2(P_{\gamma+\Delta}\|P_\gamma) \le V\Delta^2$, $O(V\beta^2/T)$ $T$-step bridge collapse, and Cauchy–Schwarz optimal schedule |
| Theorem 6 | `multinomial_resampling_variance` | Exact multinomial resampling unbiasedness and conditional variance penalty $\mathrm{Var}_w(f)/M \ge 0$ |
| Theorem 7 | `rao_blackwell_variance_drop` | Exact finite-space Law of Total Variance $\mathrm{Var}_p(f) = \mathrm{Var}_p(\hat{f}) + \mathbb{E}_p[(f - \hat{f})^2]$ and Rao–Blackwell dominance |
| Theorem 8 | `is_normalizer_variance_identity` | Exact $N$-sample IS normalizer unbiasedness $\mathbb{E}[\hat{Z}_N] = Z$ and exact relative variance $\mathrm{Var}(\hat{Z}_N)/Z^2 = \chi^2(Q \| P)/N$ |
