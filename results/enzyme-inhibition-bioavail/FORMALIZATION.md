# Statement Correspondence — `enzyme-inhibition-bioavail`

Formalized in [EnzymeBioavail.lean](../../formal/Formal/Biophysics/EnzymeBioavail.lean) under namespace `Formal.Biophysics.EnzymeBioavail`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Cheng–Prusoff) | `Formal.Biophysics.EnzymeBioavail.cheng_prusoff_comp` | Strict $K_i$ excess and substrate monotonicity for competitive inhibition. |
| Theorem 2 (Uncompetitive shift) | `Formal.Biophysics.EnzymeBioavail.uncomp_ic50_shift` | Strict inverse substrate monotonicity for uncompetitive inhibition. |
| Theorem 3 ($[S] = K_m$ crossover) | `Formal.Biophysics.EnzymeBioavail.comp_uncomp_cross` | Exact potency crossover equivalence and $2 K$ parity at $[S] = K_m$. |
| Theorem 4 (Bioavailability cap) | `Formal.Biophysics.EnzymeBioavail.oral_bioavail_cap` | Multiplicative bottleneck ceiling $F \le \min(F_a, F_g, 1 - E_H)$. |
| Theorem 5 (Hepatic extraction) | `Formal.Biophysics.EnzymeBioavail.hepatic_extract` | Well-stirred bounds $0 < E_H < 1$, capacity ceiling, and $1 - E_H$ identity. |
