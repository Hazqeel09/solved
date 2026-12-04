# Statement Correspondence — `debye-huckel-electrostatics`

Formalized in [DebyeHuckel.lean](../../formal/Formal/Physics/DebyeHuckel.lean) under namespace `Formal.Physics.DebyeHuckel`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Yukawa screening) | `Formal.Physics.DebyeHuckel.yukawa_screen_strict` | Strict Coulomb attenuation and monotonicity in $\kappa, r$. |
| Theorem 2 (Debye length) | `Formal.Physics.DebyeHuckel.debye_len_inv_sqrt` | Exact $4\times$ halving, monotonicity, and $\lambda_D^2 I = C^2$. |
| Theorem 3 (Cutoff tail bound) | `Formal.Physics.DebyeHuckel.cutoff_trunc_bound` | Exact radial cutoff truncation ceiling for $r \ge r_c$. |
| Theorem 4 (Salt binding loss) | `Formal.Physics.DebyeHuckel.salt_binding_atten` | Strict ionic-strength weakening of attractive binding. |
| Theorem 5 (Manning wall) | `Formal.Physics.DebyeHuckel.manning_condens_wall` | Exact condensation equivalence $\xi > 1 \iff b < \ell_B$ and charge fraction $1/\xi$. |
