# Statement Correspondence — `superposition-welch-barriers`

Formalized in [WelchSuperpos.lean](../../formal/Formal/Geometry/WelchSuperpos.lean) under namespace `Formal.Geometry.WelchSuperpos`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Welch bound) | `Formal.Geometry.WelchSuperpos.welch_coherence_lb` | Frame-operator Gram-sum floor $n^2/d$, off-diagonal floor $n(n - d)/d$, and coherence floor $(n - d)/(d(n - 1))$. |
| Theorem 2 (Spark coherence wall) | `Formal.Geometry.WelchSuperpos.spark_coherence_wall` | Exact lower frame bound $(1 - (k - 1)\mu)\sum x_i^2 \le \|\sum x_i v_i\|_2^2$. |
| Theorem 3 (Readout interference) | `Formal.Geometry.WelchSuperpos.superpos_readout_err` | Sharp cross-talk readout error ceiling $(k - 1)\mu$. |
| Theorem 4 (Simplex tightness) | `Formal.Geometry.WelchSuperpos.simplex_welch_tight` | Exact Welch bound equality $(-1/d)^2 = ((d + 1) - d)/(d((d + 1) - 1))$. |
| Theorem 5 (Dictionary capacity) | `Formal.Geometry.WelchSuperpos.sae_coherence_cap` | Overcomplete feature count cap $n \le d(1 - \mu^2)/(1 - d\mu^2)$ when $d\mu^2 < 1$. |
