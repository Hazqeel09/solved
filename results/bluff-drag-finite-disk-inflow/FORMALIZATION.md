# Statement Correspondence — `bluff-drag-finite-disk-inflow`

Formalized in [BluffDisk.lean](../../formal/Formal/Physics/BluffDisk.lean) under namespace `Formal.Physics.BluffDisk`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Terminal velocity) | `Formal.Physics.BluffDisk.newton_term_velocity` | Quadratic-drag balance and strict drag-coefficient monotonicity. |
| Theorem 2 (Finite-disk decay) | `Formal.Physics.BluffDisk.finite_disk_decay` | Positivity, unit origin value, and strict axial decay of $1 - z/\sqrt{R^2+z^2}$. |
| Theorem 3 (Algebraic envelope) | `Formal.Physics.BluffDisk.finite_disk_envelope` | Strict two-sided algebraic sandwich $R^2/(2(R^2+z^2)) < f < R^2/(2z^2)$. |
| Theorem 4 (Reynolds crossover) | `Formal.Physics.BluffDisk.reynolds_crossover` | Exact Stokes-vs-Newtonian drag transition $\mathrm{Re}_c = 24 / C_d$. |
| Theorem 5 (Tilted aperture) | `Formal.Physics.BluffDisk.duct_tilt_aperture` | Strict cosine attenuation of projected duct aperture. |
