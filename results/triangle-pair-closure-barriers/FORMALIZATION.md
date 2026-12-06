# Formalization: `triangle-pair-closure-barriers`

Module: `formal/Formal/Geometry/TriangleClosure.lean`, namespace `Formal.Geometry.TriangleClosure`. Lean 4.34.1, Mathlib (pinned in `formal/lake-manifest.json`).

| PROOF.md result | Lean theorem | Content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Geometry.TriangleClosure.cayley_menger_3pt_heron` | `a,b,c >= 0`, three triangle inequalities: the factorization identity and `0 <=` the expression. |
| 2 | `Formal.Geometry.TriangleClosure.cayley_menger_det_three_points` | All reals `x y z`: the 4x4 bordered determinant equals `-(2(xy+xz+yz) - (x^2+y^2+z^2))`. |
| 3 | `Formal.Geometry.TriangleClosure.planar_points_heron` | All reals (six coordinates): the expression equals `4 cross^2` and is `>= 0`. |
| 4 | `Formal.Geometry.TriangleClosure.gram_tetrahedron_vol_sq` | Any `3 x 3` real `M`: `det(M^T M) = (det M)^2`, `>= 0`, and zero iff `det M = 0`. |
| 5 | `Formal.Geometry.TriangleClosure.triangle_slack_closure` | True distances satisfy the triangle inequalities and lie in the boxes: `l' <= d12 <= u'` and `u' - l' <= u12 - l12`. |
| 6 | `Formal.Geometry.TriangleClosure.rank_one_frobenius_from_identity` | `a, b : Fin 2 -> R`: `det = 0`; the decomposition; `1 <= Q`; `Q = 1 <-> (a.b = 1 and a0 b1 = a1 b0)`; witness `e = ![1, 0]` gives `Q = 1`. |
| 7 | `Formal.Geometry.TriangleClosure.interface_rigidity_edge` | `k > 0`: the sum of `e` identical energies equals `e` times one; `K <= e k <-> K/k <= e`. |

Removed/renamed: `pair_mult_expressivity` is now `rank_one_frobenius_from_identity` (stronger statement, no "expressivity" claim).

## Modelling assumptions taken as hypotheses

- Result 7: the energy of a contact is *defined* as `(1/2) k |Delta|^2`; contacts are parallel and share the same shift.

## Not formalized

- Sufficiency direction of Cayley-Menger realizability (nonnegativity plus triangle inequalities implies a point set in `R^2` or `R^n`).
- General `n`-point Cayley-Menger theorem; Eckart-Young for general matrices (Result 6 is a direct computation for `I_2`).

## Trust

Kernel-checked; axiom audit in the generated `formal/FormalTests/Axioms.lean`.
