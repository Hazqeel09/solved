# Statement Correspondence — `proper-scoring-calibration`

Formalized in [ProperScoring.lean](../../formal/Formal/Stats/ProperScoring.lean) under namespace `Formal.Stats.ProperScoring`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Brier decomposition) | `Formal.Stats.ProperScoring.brier_calib_refine` | Exact refinement + calibration decomposition and nonnegativity of calibration penalty. |
| Theorem 2 (Log-loss propriety) | `Formal.Stats.ProperScoring.log_loss_strict_prop` | Exact Gibbs inequality $H(q, q) \le H(q, p)$ and uniqueness $H(q, p) = H(q, q) \iff p = q$. |
| Theorem 3 (Clipping regret) | `Formal.Stats.ProperScoring.eps_clip_regret_ceil` | Worst-case cap $\ln(1/\varepsilon)$ and certainty regret bound $-\ln(1 - \varepsilon) \le \varepsilon/(1 - \varepsilon)$. |
| Theorem 4 (ECE–Brier sandwich) | `Formal.Stats.ProperScoring.ece_brier_sandwich` | Sharp two-sided sandwich $\mathrm{ECE}^2 \le \mathrm{Cal}_2 \le \mathrm{ECE}$. |
| Theorem 5 (Temperature scaling) | `Formal.Stats.ProperScoring.temp_scale_rank_invar` | Strict rank preservation and $1/T$ margin scaling for $T > 0$. |
