# Statement Correspondence — `noisy-bisect-eprocess-power`

Formalized in [NoisyBisect.lean](../../formal/Formal/Stats/NoisyBisect.lean) under namespace `Formal.Stats.NoisyBisect`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Bisection query wall) | `Formal.Stats.NoisyBisect.bisect_query_lower` | Interval halving and $2^k < N$ query insufficiency. |
| Theorem 2 (Noisy bisect union) | `Formal.Stats.NoisyBisect.noisy_bisect_union` | Per-step $\delta / k$ budget controls $k$-step union error $\le \delta$. |
| Theorem 3 (Log-wealth quadratic) | `Formal.Stats.NoisyBisect.log_wealth_quad_lb` | Exact $\ln(1 + u) \ge u - u^2$ for all $u \ge -1/2$ via monotonicity. |
| Theorem 4 (E-process sample floor) | `Formal.Stats.NoisyBisect.eprocess_sample_lb` | Exact $\ln(1/\alpha)/g$ sample floor for rejection. |
| Theorem 5 (Exposure Bonferroni) | `Formal.Stats.NoisyBisect.exposure_bonferroni` | Exact $M/\alpha$ e-value barrier inflation across $M$ peeks. |
