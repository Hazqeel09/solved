# Statement Correspondence — `turing-fisher-reaction-diffusion`

Formalized in [TuringFisher.lean](../../formal/Formal/Biophysics/TuringFisher.lean) under namespace `Formal.Biophysics.TuringFisher`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Homogeneous stability) | `Formal.Biophysics.TuringFisher.homog_stab_trace_det` | Positive characteristic polynomial for all $\lambda \ge 0$. |
| Theorem 2 (Equal diffusivity) | `Formal.Biophysics.TuringFisher.equal_diff_no_turing` | Impossibility of Turing instability when $D_u = D_v$. |
| Theorem 3 (Turing onset threshold) | `Formal.Biophysics.TuringFisher.turing_onset_thresh` | Exact iff condition $D_v a + D_u d > 2\sqrt{D_u D_v \det J}$. |
| Theorem 4 (Critical wavenumber) | `Formal.Biophysics.TuringFisher.turing_crit_wavenum` | Exact completing-the-square global minimizer $q_c$. |
| Theorem 5 (Fisher-KPP wave speed) | `Formal.Biophysics.TuringFisher.fisher_kpp_min_speed` | Exact $c \ge 2\sqrt{Dr}$ threshold, double root, and monotonicity. |
