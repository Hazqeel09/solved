# Statement Correspondence — `symplectic-verlet-md-barriers`

Formalized in [SymplecticMD.lean](../../formal/Formal/Physics/SymplecticMD.lean) under namespace `Formal.Physics.SymplecticMD`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Euler blow-up) | `Formal.Physics.SymplecticMD.euler_energy_blowup` | Exact $(1 + \omega^2 h^2)$ stepwise energy amplification. |
| Theorem 2 (Symplectic det) | `Formal.Physics.SymplecticMD.verlet_symplectic_det` | Identical unit Jacobian determinant $\det M = 1$. |
| Theorem 3 (Shadow invariant) | `Formal.Physics.SymplecticMD.verlet_shadow_invar` | Exact single-step conservation of modified shadow Hamiltonian $\tilde H$. |
| Theorem 4 ($\omega h < 2$ wall) | `Formal.Physics.SymplecticMD.verlet_stab_cutoff` | Exact equivalences for shadow stiffness, $|\mathrm{tr}\,M| < 2$, and instability. |
| Theorem 5 (Langevin FDT) | `Formal.Physics.SymplecticMD.langevin_fdt_balance` | Exact stationary noise variance $\sigma^2 = (1 - \gamma^2) v_T > 0$. |
