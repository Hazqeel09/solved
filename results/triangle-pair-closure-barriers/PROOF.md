# Triangle Inequality Closure, Heron / Cayley-Menger Identities, and Elementary Pair Facts

## Setting

Real numbers; edge lengths `a, b, c >= 0`; points of `R^2`; `3 x 3` real matrices. Result 5 carries a modelling assumption (parallel independent harmonic contacts, each of energy `(1/2) k |Delta|^2` by definition).

## Results

1. **Heron factorization** (Heron; Blumenthal 1953, Ch. IV). `2(a^2b^2 + a^2c^2 + b^2c^2) - (a^4 + b^4 + c^4) = (a+b+c)(a+b-c)(a-b+c)(-a+b+c)`, and it is `>= 0` when `a <= b + c`, `b <= a + c`, `c <= a + b`. `Formal.Geometry.TriangleClosure.cayley_menger_3pt_heron`.
2. **Cayley-Menger determinant, three points** (Blumenthal 1953). For `x = a^2, y = b^2, z = c^2`: `det [[0,1,1,1],[1,0,z,y],[1,z,0,x],[1,y,x,0]] = -(2(xy+xz+yz) - (x^2+y^2+z^2))` (i.e. `-16 Area^2`). `Formal.Geometry.TriangleClosure.cayley_menger_det_three_points`.
3. **Planar points satisfy the nonnegativity (necessary direction of realizability).** For `p, q, r` in `R^2` with squared sides `A, B, C`: `2(AB + AC + BC) - (A^2+B^2+C^2) = 4 cross^2 >= 0`, `cross = (q1-p1)(r2-p2) - (q2-p2)(r1-p1)`. `Formal.Geometry.TriangleClosure.planar_points_heron`. The converse (nonnegativity plus triangle inequalities implies a planar realization) is classical (Blumenthal 1953; Dokmanic et al. 2015) and is not formalized.
4. **Gram determinant is a squared volume factor** (elementary). For `M` a `3 x 3` real matrix: `det(M^T M) = (det M)^2 >= 0`, and `det(M^T M) = 0 <-> det M = 0`. `Formal.Geometry.TriangleClosure.gram_tetrahedron_vol_sq`.
5. **One-step triangle interval tightening is sound and does not widen** (standard bound smoothing, cf. Dokmanic et al. 2015). If `d12, d13, d23` satisfy the triangle inequalities and lie in their boxes, then with `u' = min(u12, u13 + u23)`, `l' = max(l12, l13 - u23, l23 - u13)`: `l' <= d12 <= u'` and `u' - l' <= u12 - l12`. `Formal.Geometry.TriangleClosure.triangle_slack_closure`.
6. **Frobenius distance from `I_2` to rank-one `a b^T`** (the `2 x 2` case of Eckart-Young-Mirsky for `I_2`; Eckart-Young 1936). `det(a b^T) = 0`; `||I_2 - a b^T||_F^2 = 1 + (1 - a.b)^2 + (a0 b1 - a1 b0)^2 >= 1`; equality iff `a.b = 1` and `a0 b1 = a1 b0`; attained at `a = b = (1, 0)`. `Formal.Geometry.TriangleClosure.rank_one_frobenius_from_identity`. (Earlier name `pair_mult_expressivity` and the "expressivity separation from multiplicative composition" claim are withdrawn: nothing about composition `AB` was proved.)
7. **Parallel contacts** (elementary, modelling assumption above). `sum_{i<e} (1/2) k |Delta|^2 = e ((1/2) k |Delta|^2)`, and for `k > 0`, `K_req <= e k <-> K_req/k <= e`. `Formal.Geometry.TriangleClosure.interface_rigidity_edge`.

## Proofs

1, 2, 3: polynomial identities (`ring`/determinant expansion); the sign follows from four nonnegative factors (1) or a square (3). 4: `det` is multiplicative and `det M^T = det M`. 5: each bound is a sum of the stated inequalities; width: `u' <= u12`, `l' >= l12`. 6: expand, then the sum of the two squares vanishes iff both do; for `a=b=e1` the matrix `a b^T = diag(1, 0)` so the distance is `1`. 7: `Finset.sum_const`; `div_le_iff`.

## Novelty and prior work

Known. Heron, Cayley-Menger, Gram determinants, bound smoothing in distance geometry (Blumenthal 1953; Dokmanic et al. 2015; Liberti et al. 2014 *Euclidean Distance Geometry and Applications*) and Eckart-Young are classical. The entry is a formalization; no novelty is claimed. Several results are elementary algebra (4, 7).

## Verification

Lean: `formal/Formal/Geometry/TriangleClosure.lean`. Python `tests/test_triangle_closure.py`: random integer planar points: squared distances computed from coordinates, then `4 cross^2` and an exact Gaussian-elimination 4x4 Cayley-Menger determinant (independent of the closed form); random `L1`-metric triples with random boxes for tightening soundness; exhaustive rational-grid check that the rank-one minimum is 1 and equality holds exactly under the stated condition; degenerate (collinear, 3-4-5) and invalid-input cases.

## Scope and limitations

No claim of sufficiency of the 3-point conditions in higher dimensions, no `n`-point Cayley-Menger realizability theorem, no statement about rank-one versus multiplicative representations in general.

Sources: Blumenthal, *Theory and Applications of Distance Geometry* (Oxford, 1953), is catalogued via Open Library.
