# Statement Correspondence — `loop-closure-thermostability`

Formalized in [LoopEntropy.lean](../../formal/Formal/Biophysics/LoopEntropy.lean) under namespace `Formal.Biophysics.LoopEntropy`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Jacobson-Stockmayer) | `Formal.Biophysics.LoopEntropy.jacobson_loop_mono` | Strict loop-entropy monotonicity and logarithmic difference identity. |
| Theorem 2 (Cyclization $\Delta\Delta G$) | `Formal.Biophysics.LoopEntropy.cyclize_ddg_gain` | Positivity and strict monotonicity in temperature and loop length. |
| Theorem 3 (Max stability $T_s$) | `Formal.Biophysics.LoopEntropy.gibbs_helm_max_temp` | Unique global maximizer $T_s$ of Gibbs-Helmholtz $\Delta G(T)$ over $T > 0$. |
| Theorem 4 (Cold denaturation) | `Formal.Biophysics.LoopEntropy.cold_denat_concavity` | Exact second derivative $-\Delta C_p / T < 0$ and strictly decreasing $\Delta G'$. |
| Theorem 5 (Linear $T_m$ shift) | `Formal.Biophysics.LoopEntropy.tm_linear_shift` | Exact linear shift $\Delta T_m = \Delta\Delta G / \Delta S_m > 0$. |
