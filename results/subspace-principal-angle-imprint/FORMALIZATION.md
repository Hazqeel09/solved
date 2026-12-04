# Statement Correspondence — `subspace-principal-angle-imprint`

Formalized in [SubspaceAngle.lean](../../formal/Formal/Geometry/SubspaceAngle.lean) under namespace `Formal.Geometry.SubspaceAngle`, audited in [Axioms.lean](../../formal/FormalTests/Axioms.lean) on `[propext, Classical.choice, Quot.sound]`.

| Manuscript Result | Lean Theorem | Exact Statement Scope |
|---|---|---|
| Theorem 1 (Projector Frobenius) | `Formal.Geometry.SubspaceAngle.proj_frob_principal` | Exact $\|u u^\top - v v^\top\|_F^2 = 2(1 - \langle u, v \rangle^2)$. |
| Theorem 2 (Two-donor min norm) | `Formal.Geometry.SubspaceAngle.two_donor_min_norm` | Exact minimum-norm simultaneous edit and Pythagorean excess. |
| Theorem 3 (Scale invariance) | `Formal.Geometry.SubspaceAngle.mahalanobis_invar` | Exact cosine invariance under positive scaling. |
| Theorem 4 (Gram-Schmidt residual) | `Formal.Geometry.SubspaceAngle.ortho_donor_resid` | Exact orthogonality and norm conservation for $v_\perp$. |
| Theorem 5 (Collinear blow-up) | `Formal.Geometry.SubspaceAngle.collinear_blowup` | Exact $2/(1 - c)$ blow-up for opposing constraints. |
