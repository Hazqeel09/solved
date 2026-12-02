# Statement Correspondence — `marker-constellation-epipolar-barriers`

Formalized in [MarkerEpipolar.lean](../../formal/Formal/Geometry/MarkerEpipolar.lean) under namespace `Formal.Geometry.MarkerEpipolar`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Edge perturbation) | `Formal.Geometry.MarkerEpipolar.edge_length_perturb` | Reverse triangle inequality bound $|\|q_i - q_j\| - \|p_i - p_j\|| \le 2\varepsilon$ in any seminormed group. |
| Theorem 2 ($4\varepsilon$ identifiability) | `Formal.Geometry.MarkerEpipolar.constellation_ident` | Strict order preservation for $4\varepsilon < d_2 - d_1$ and exact swap witness for $d_2 - d_1 \le 4\varepsilon$. |
| Theorem 3 (Altitude orientation) | `Formal.Geometry.MarkerEpipolar.altitude_orient_wall` | Strict signed-altitude preservation iff $2\varepsilon < h$ and explicit collapse witness at $h \le 2\varepsilon$. |
| Theorem 4 (Epipolar ghosts) | `Formal.Geometry.MarkerEpipolar.epipolar_ghost_ceil` | Per-target and quadratic $2 K(K - 1)\delta_y/H$ expected ghost-pair ceilings. |
| Theorem 5 (Third-view parallax) | `Formal.Geometry.MarkerEpipolar.third_view_reproj_lb` | Exact third-view residual identity, universal lower bound, and strict $> 2\sigma_u$ separation criterion. |
