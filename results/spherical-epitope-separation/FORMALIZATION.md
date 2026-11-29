# Formal statement correspondence

All five theorems of [PROOF.md](PROOF.md) are formalized in the Lean 4.34.1 / Mathlib project
`formal/` in
[`formal/Formal/Geometry/SphericalSeparation.lean`](../../formal/Formal/Geometry/SphericalSeparation.lean).

| Mathematical object or theorem | Lean definition or theorem |
|---|---|
| Weighted barycenter $x_w = \sum_{i \in S} w_i r_i$ and dispersion $V_w(S, r) = \sum_{i \in S} w_i \|r_i - x_w\|^2$ | `Solved.Geometry.Spherical.barycenter`, `dispersion` |
| Theorem 1a: weighted Huygens–Steiner / parallel-axis identity $\sum w_i \|r_i - p\|^2 = \|x_w - p\|^2 + V_w(S, r)$ | `Solved.Geometry.Spherical.huygens_steiner` |
| Theorem 1b: pairwise squared-distance dispersion identity $V_w(S, r) = \frac{1}{2} \sum_{i,j} w_i w_j \|r_i - r_j\|^2$ | `Solved.Geometry.Spherical.dispersion_eq_half_pairwise` |
| Enclosing ball dispersion bound $\|x_w - p\|^2 + V_w(R, r) \le \rho^2$ | `Solved.Geometry.Spherical.enclosing_ball_dispersion_bound` |
| Theorem 2a: arbitrary-radius spherical separation dual obstruction ($x_{w_R} = x_{w_F} \land V_{w_F} \le V_{w_R}$) | `Solved.Geometry.Spherical.barycenter_dispersion_obstruction` |
| Theorem 2b: two-sided fixed-radius / asymmetric clearance dispersion obstruction | `Solved.Geometry.Spherical.two_sided_dispersion_obstruction` |
| Theorem 2c: single forbidden-point clearance trap bound $\|f - p\| \le \|f - x_w\| + \sqrt{\rho^2 - V_w(R, r)}$ | `Solved.Geometry.Spherical.forbidden_trap_clearance_bound` |
| Theorem 3a: Jung-type simplex pairwise-span obstruction $D^2 \le \frac{2(m+1)}{m} \rho^2$ | `Solved.Geometry.Spherical.simplex_pairwise_span_bound` |
| Theorem 3b: simultaneous sharp regular-simplex witness in `EuclideanSpace ℝ (Fin (m + 1))` | `Solved.Geometry.Spherical.regular_simplex_sharp_witness` |
| Theorem 4a: parallelogram midpoint radius shrinkage $\|r_i - \frac{p_1+p_2}{2}\|^2 \le \rho^2 - \frac{1}{4}\|p_1 - p_2\|^2$ | `Solved.Geometry.Spherical.enclosing_ball_midpoint_shrink` |
| Theorem 4b: uniqueness of minimum enclosing ball center for every nonempty finite set $R$ | `Solved.Geometry.Spherical.meb_center_unique` |
| Theorem 5a: weighted bipartite conflict reconciliation weak duality | `Solved.Geometry.Spherical.bipartite_reconciliation_duality` |
| Theorem 5b: exact $k$-to-$1$ suboptimality gap of one-sided constraint dropping on $K_{1, k}$ | `Solved.Geometry.Spherical.one_sided_drop_gap` |

Every registered theorem is checked by `#guard_msgs` in
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) to depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit`, or
`native_decide`.

**Outside this formalization.** Strong duality for weighted bipartite vertex cover (König–Egerváry
and total unimodularity) is cited from Schrijver (2003); weak duality and the exact $k$-to-$1$
one-sided gap are formalized directly. Decimal table values are verified in Python.
