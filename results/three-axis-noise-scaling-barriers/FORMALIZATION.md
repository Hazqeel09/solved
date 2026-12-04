# Statement Correspondence — `three-axis-noise-scaling-barriers`

Formalized in [NoiseScaling.lean](../../formal/Formal/Stats/NoiseScaling.lean) under namespace `Formal.Stats.NoiseScaling`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Three-axis floor) | `Formal.Stats.NoiseScaling.three_axis_err_floor` | Strict noise floor and monotonic parameter scaling. |
| Theorem 2 (Ridge DoF monotonicity) | `Formal.Stats.NoiseScaling.ridge_df_monotone` | Spectral effective DoF rank cap and strict shrinkage decay. |
| Theorem 3 (Mallows $C_p$ identity) | `Formal.Stats.NoiseScaling.mallows_cp_identity` | Exact $p + B^2/\sigma^2 \ge p$ identity with unbiasedness iff $B = 0$. |
| Theorem 4 (Chinchilla AM-GM floor) | `Formal.Stats.NoiseScaling.chinchilla_amgm_opt` | Sharp compute-constrained power-law lower floor. |
| Theorem 5 (Noise overfitting) | `Formal.Stats.NoiseScaling.noise_overfit_regime` | Exact excess risk $\sigma^2(\mathrm{df}_2 - \mathrm{df}_1)/N > 0$. |
