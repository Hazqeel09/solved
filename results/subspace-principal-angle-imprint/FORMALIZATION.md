# Statement correspondence: `subspace-principal-angle-imprint`

Module: `formal/Formal/Geometry/SubspaceAngle.lean`, namespace `Formal.Geometry.SubspaceAngle`, Lean 4 with Mathlib (toolchain pinned in `formal/lean-toolchain`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Geometry.SubspaceAngle.proj_frob_principal` | `u v : ι → ℝ`, `Fintype ι`, `Σu_i²=1`, `Σv_i²=1` ⟹ `Σ_iΣ_j (u_iu_j − v_iv_j)² = 2(1 − (Σu_iv_i)²)`. |
| 2 | `Formal.Geometry.SubspaceAngle.proj_frob_frames` | `u v : κ → ι → ℝ` with `Σ_i u_a(i)u_b(i) = δ_ab` and same for `v` ⟹ `Σ_iΣ_j (Σ_a u_a(i)u_a(j) − Σ_b v_b(i)v_b(j))² = 2·card κ − 2Σ_aΣ_b(Σ_i u_a(i)v_b(i))²`. |
| 2 (helper) | `Formal.Geometry.SubspaceAngle.sum_sum_exchange` | Bilinear exchange identity used above. |
| 3 | `Formal.Geometry.SubspaceAngle.two_donor_min_norm` | Real inner product space `E`, `‖u‖=‖v‖=1`, `c=⟨u,v⟩`, `c²<1`, `⟨w,u⟩=a`, `⟨w,v⟩=b` ⟹ `w*` (as in PROOF.md) satisfies both constraints, `‖w*‖² = (a²+b²−2abc)/(1−c²)`, `‖w‖² = ‖w*‖²+‖w−w*‖²`, `‖w*‖² ≤ ‖w‖²`. |
| 4 | `Formal.Geometry.SubspaceAngle.cos_pos_scale_invariant` | `s > 0` ⟹ `⟨sx,sz⟩/(‖sx‖‖sz‖) = ⟨x,z⟩/(‖x‖‖z‖)`. |
| 5 | `Formal.Geometry.SubspaceAngle.whitenedCos_affine_invariant` | `W : E →ₗ[ℝ] E`, `A : E ≃ₗ[ℝ] E`, `Q : E →ₗᵢ[ℝ] E`, any `t x z` ⟹ `mahalSq (Q∘W∘A⁻¹) (Ax+t) (Az+t) = mahalSq W x z` and `whitenedCos (Q∘W∘A⁻¹) (Ax) (Az) = whitenedCos W x z`. Definitions: `whitenedCos`, `mahalSq`. |
| 6 | `Formal.Geometry.SubspaceAngle.ortho_donor_resid` | `‖u‖=1` ⟹ `⟨v−⟨v,u⟩u, u⟩ = 0` and `‖v‖² = ⟨v,u⟩² + ‖v−⟨v,u⟩u‖²`. |
| 7 | `Formal.Geometry.SubspaceAngle.collinear_blowup` | `0<c<1`, `0<ε`, `1−c ≤ ε` ⟹ `(1²+(−1)²−2·1·(−1)c)/(1−c²) = 2/(1−c)`, `2 < 2/(1−c)`, `2/ε ≤ 2/(1−c)`. |

## Modelling assumptions taken as hypotheses

None beyond the stated hypotheses of each theorem. In (5) the whitening map of the transformed data is taken to be `Q∘W∘A⁻¹` (definition of the transformed whitener), not derived from a covariance matrix.

## Not formalized

- Principal angles via the SVD and the identification of the right side of (2) with `2Σsin²θ_i`.
- Spectral-norm characterizations (`‖P−Q‖₂ = sin θ_max`).
- Existence and uniqueness (up to `Q`) of whitening maps for a positive-definite covariance.

## Trust

Kernel-checked by Lean. The axiom audit is `formal/FormalTests/Axioms.lean`, which is generated from the catalogue.
