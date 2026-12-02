# Statement Correspondence — `triangle-pair-closure-barriers`

Formalized in [TriangleClosure.lean](../../formal/Formal/Geometry/TriangleClosure.lean) under namespace `Formal.Geometry.TriangleClosure`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) with only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Heron / Cayley–Menger 3pt) | `Formal.Geometry.TriangleClosure.cayley_menger_3pt_heron` | Exact 4-factor polynomial identity and nonnegativity under the three triangle inequalities. |
| Theorem 2 (Gram tetrahedron volume) | `Formal.Geometry.TriangleClosure.gram_tetrahedron_vol_sq` | Exact $\det(M^\top M) = (\det M)^2 \ge 0$ and coplanarity equivalence $\det(M^\top M) = 0 \iff \det M = 0$. |
| Theorem 3 (Triangle interval tightening) | `Formal.Geometry.TriangleClosure.triangle_slack_closure` | Exact containment $l' \le d_{12} \le u'$ and monotonic width contraction $u' - l' \le u_{12} - l_{12}$. |
| Theorem 4 (Rank-1 vs. multiplicative floor) | `Formal.Geometry.TriangleClosure.pair_mult_expressivity` | Zero $2 \times 2$ determinant and exact identity $\|I_2 - a b^\top\|_F^2 = 1 + (1 - a_0 b_0 - a_1 b_1)^2 + (a_0 b_1 - a_1 b_0)^2 \ge 1$. |
| Theorem 5 (Interface stiffness floor) | `Formal.Geometry.TriangleClosure.interface_rigidity_edge` | Exact $e$-contact harmonic shift energy and necessary-and-sufficient contact count $K_{\mathrm{req}}/k \le e$. |
