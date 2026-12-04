# Statement Correspondence — `glycan-shield-accessibility`

Formalized in [GlycanShield.lean](../../formal/Formal/Biophysics/GlycanShield.lean) under namespace `Formal.Biophysics.GlycanShield`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Probe area ratio) | `Formal.Biophysics.GlycanShield.probe_radius_area` | Exact $(1 + r_p / R)^2 > 1$ accessible sphere expansion. |
| Theorem 2 (Cone solid angle) | `Formal.Biophysics.GlycanShield.glycan_cone_solid` | Bounds $(0, 4\pi)$, hemisphere law, and strict monotonicity in $\alpha$. |
| Theorem 3 (Union-bound floor) | `Formal.Biophysics.GlycanShield.multi_glycan_floor` | Residual accessible area floor $A_{\mathrm{tot}} - \sum A_i \le A_{\mathrm{free}}$. |
| Theorem 4 (Steric cleft wall) | `Formal.Biophysics.GlycanShield.steric_probe_wall` | Exact clearance equivalence $R_1 + R_2 + 2 r_p \le D$. |
| Theorem 5 (BSA solvation) | `Formal.Biophysics.GlycanShield.solv_bsa_monotone` | Exact hydrophobic solvation transfer decrement $-\gamma(\mathrm{BSA}_2 - \mathrm{BSA}_1)$. |
