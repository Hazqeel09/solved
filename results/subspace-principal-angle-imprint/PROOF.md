# Principal-angle projector distance, two-constraint minimum-norm edits, and Mahalanobis invariance

## Setting

All statements are elementary facts about real inner product spaces, stated in Lean for a real
inner product space `E` or for real vectors indexed by a finite type `ι`.

- A *k-frame* is a family `u_1..u_k` of orthonormal vectors in `ℝ^ι`; its orthogonal projector is `P = Σ_a u_a u_aᵀ`.
- `‖·‖_F` is the Frobenius norm, `⟨·,·⟩` the inner product.
- A *whitening map* is a linear `W : E → E`; for a covariance `Σ` with `Σ⁻¹ = WᵀW`, `‖W(x−z)‖²` is the squared Mahalanobis distance.
- `whitenedCos W x z = ⟨Wx,Wz⟩ / (‖Wx‖‖Wz‖)`.

## Results

1. (Principal-angle Frobenius identity, rank 1; elementary, cf. Björck–Golub 1973) For unit vectors `u, v`: `‖uuᵀ − vvᵀ‖_F² = 2(1 − ⟨u,v⟩²)`. Lean: `proj_frob_principal`.
2. (k-frame version; elementary) For orthonormal k-frames `u, v` with projectors `P, Q`: `‖P − Q‖_F² = 2k − 2 Σ_{a,b} ⟨u_a, v_b⟩²`. The right-hand side equals `2 Σ_i sin² θ_i` for the principal angles `θ_i` of the two subspaces (the `cos θ_i` are the singular values of `(⟨u_a,v_b⟩)`; this identification is not formalized). Lean: `proj_frob_frames`, with helper `sum_sum_exchange`.
3. (Two-constraint minimum-norm edit; elementary, a Gram-matrix computation) For unit `u, v` in a real inner product space with `c = ⟨u,v⟩`, `c² < 1`, the vector `w* = ((a−bc)/(1−c²))u + ((b−ac)/(1−c²))v` satisfies `⟨w*,u⟩ = a`, `⟨w*,v⟩ = b`, `‖w*‖² = (a²+b²−2abc)/(1−c²)`, and every `w` with `⟨w,u⟩=a`, `⟨w,v⟩=b` has `‖w‖² = ‖w*‖² + ‖w−w*‖² ≥ ‖w*‖²`. Lean: `two_donor_min_norm`.
4. (Positive-scale invariance of cosine similarity) For `s > 0`, `cos(sx, sz) = cos(x, z)`. This is only a scalar invariance; it is not Mahalanobis invariance. Lean: `cos_pos_scale_invariant`.
5. (Mahalanobis affine equivariance) For an invertible linear `A`, a translation `t`, a whitening map `W` and a linear isometry `Q`, with the whitening map `W' = Q ∘ W ∘ A⁻¹` of the transformed covariance `AΣAᵀ`: `‖W'((Ax+t) − (Az+t))‖² = ‖W(x−z)‖²` and `whitenedCos W' (Ax) (Az) = whitenedCos W x z`. Lean: `whitenedCos_affine_invariant`.
6. (Gram–Schmidt residual) For unit `u`, `v⊥ = v − ⟨v,u⟩u` has `⟨v⊥,u⟩ = 0` and `‖v‖² = ⟨v,u⟩² + ‖v⊥‖²`. Lean: `ortho_donor_resid`.
7. (Collinear blow-up) For opposing constraints `(a,b) = (1,−1)` and `0 < c < 1`, the minimum squared norm from (3) equals `2/(1−c) > 2`, and is `≥ 2/ε` whenever `1−c ≤ ε`. Lean: `collinear_blowup`.

## Proofs

1. Expand `(u_iu_j − v_iv_j)² = u_i²u_j² − 2(u_iv_i)(u_jv_j) + v_i²v_j²`, sum over `i, j`, and use `Σu_i²=Σv_i²=1`. This is the case `k=1` of (2).
2. Expand `‖P−Q‖_F² = ⟨P,P⟩ − 2⟨P,Q⟩ + ⟨Q,Q⟩`. By the exchange identity `Σ_{ij}(Σ_a x_a(i)y_a(j))(Σ_b z_b(i)w_b(j)) = Σ_{ab}⟨x_a,z_b⟩⟨y_a,w_b⟩`: `⟨P,P⟩ = Σ_{ab}⟨u_a,u_b⟩² = k` by orthonormality, `⟨Q,Q⟩ = k`, `⟨P,Q⟩ = Σ_{ab}⟨u_a,v_b⟩²`. Angle interpretation: Björck and Golub 1973; Edelman, Arias and Smith, SIAM J. Matrix Anal. Appl. 20 (1998), §4.3 (projection Frobenius distance equals `√2‖sin θ‖`; doi:10.1137/S0895479895290954).
3. `⟨w*,u⟩ = α + βc = a` and `⟨w*,v⟩ = αc + β = b` for `α=(a−bc)/(1−c²)`, `β=(b−ac)/(1−c²)`. Then `‖w*‖² = α⟨w*,u⟩+β⟨w*,v⟩ = αa+βb`, which simplifies to the stated quotient. For admissible `w`, `w−w*` is orthogonal to `u` and `v`, hence to `w*`, so Pythagoras gives the identity.
4. `⟨sx,sz⟩ = s²⟨x,z⟩`, `‖sx‖‖sz‖ = s²‖x‖‖z‖`; cancel `s² ≠ 0`.
5. `A x + t − (A z + t) = A(x−z)` and `A⁻¹A = id`, so `W'(…) = Q W (x−z)`; `Q` preserves norms and inner products.
6. Pythagoras for `v = ⟨v,u⟩u + v⊥` with `v⊥ ⟂ u`.
7. `(1+1+2c)/(1−c²) = 2(1+c)/((1−c)(1+c)) = 2/(1−c)`; `2/(1−c) > 2` for `0<c<1`; monotonicity of `x ↦ 2/x`.

## Novelty and prior work

Known. Every result is an elementary textbook fact (principal angles: Björck and Golub 1973; projector distances: Edelman–Arias–Smith 1998; minimum-norm solutions of linear constraints: any linear-algebra text). The entry is a Lean formalization; no new mathematics is claimed. No novelty search beyond the standard references was needed for this status.

## Verification

Lean module `formal/Formal/Geometry/SubspaceAngle.lean`. Python `solved/subspace_angle.py` with `tests/test_subspace_angle.py` (exact `Fraction` arithmetic): the direct `‖P−Q‖_F²` computed from explicit projector matrices of random Householder frames is compared with the closed form; the minimum norm is checked against explicit competitors in the null space of the constraints; affine equivariance is checked on random invertible rational matrices with Householder `Q`; a test shows that positive scaling is not general linear invariance of the Euclidean cosine.

## Scope and limitations

- No SVD or principal-angle definition is formalized; item 2 is the Frobenius identity, and the identification with `2Σ sin²θ_i` is cited, not proved.
- Spectral-norm statements (`‖P−Q‖₂ = sin θ_max`) are not claimed.
- That `Q∘W∘A⁻¹` whitens the covariance `AΣAᵀ` when `Σ⁻¹=WᵀW`, and that whitening maps of a covariance are unique up to an orthogonal `Q` (for invertible `W`), are not proved in Lean; the Python test checks `W'ᵀW' = (AΣAᵀ)⁻¹` exactly on random instances. Item 5 is elementary; it states equivariance for the whitening maps `QWA⁻¹`, and does not formalize the existence of `W` from a positive-definite `Σ` or the uniqueness up to `Q`.
