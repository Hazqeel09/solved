# Formalization notes: `kabsch-procrustes-rigidity`

- **Module:** [`formal/Formal/Geometry/KabschRigid.lean`](../../formal/Formal/Geometry/KabschRigid.lean)
- **Namespace:** `Formal.Geometry.KabschRigid`
- **Toolchain:** Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`.

## PROOF.md results and Lean statements

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Geometry.KabschRigid.kabsch_trace_equiv` | For `R : Matrix (Fin d) (Fin d) ℝ` with `Rᵀ * R = 1` and `x y : Fin N → Fin d → ℝ`: `∑ᵢ sqNorm (R *ᵥ xᵢ - yᵢ) = ∑ᵢ sqNorm xᵢ + ∑ᵢ sqNorm yᵢ - 2 ∑ᵢ (R *ᵥ xᵢ ⬝ᵥ yᵢ)`. |
| 2 | `Formal.Geometry.KabschRigid.ortho_diag_trace_cap` | For `Qᵀ * Q = 1` and `σ i ≥ 0`: `∀ i, |Q i i| ≤ 1` and `∑ σ i * Q i i ≤ ∑ σ i`. |
| 2 (attainment) | `Formal.Geometry.KabschRigid.ortho_diag_trace_attained` | `1ᵀ * 1 = 1` and `∑ σ i * 1 i i = ∑ σ i`. |
| 3 | `Formal.Geometry.KabschRigid.so3_chiral_trace_cap` | For `Qᵀ * Q = 1`, `Q * Qᵀ = 1`, `det Q = 1` (3 × 3) and `σ₂ ≤ σ₁`, `σ₃ ≤ σ₂`, `0 ≤ σ₃`: the identity (a), the bound (b) and the cap (c). |
| 3 (attainment) | `Formal.Geometry.KabschRigid.so3_chiral_trace_cap_attained` | `Q = 1` is orthogonal with determinant `1` and attains the cap. |
| 4 | `Formal.Geometry.KabschRigid.rigid_perturb_rmsd_lip` | In a real inner product space, `R` a linear map with `‖R u‖ = ‖u‖`, `‖x' - x‖ ≤ εx`, `‖y' - y‖ ≤ εy`: `|‖R x' - y'‖ - ‖R x - y‖| ≤ εx + εy`. |
| 5 | `Formal.Geometry.KabschRigid.centroid_opt_decomp` | For `0 < N`, any linear `R`, any `t`, centroids `(1/N) ∑ xᵢ`, `(1/N) ∑ yᵢ`: the Pythagorean identity of Result 5. |
| 6 (trace) | `Formal.Geometry.KabschRigid.kabsch_so3_o3_trace_gap` | For 3 × 3 `A U V` with `Uᵀ U = 1`, `Vᵀ V = 1`, `A = U * Sig σ₁ σ₂ σ₃ * Vᵀ` (`Sig` = diagonal matrix), `σ₂ ≤ σ₁`, `σ₃ ≤ σ₂`, `0 ≤ σ₃`, `det U * det V = -1`: (a) `∀ R` orthogonal, `tr (R A) ≤ σ₁+σ₂+σ₃`; (b) `∃ R`, `R = V * Uᵀ`, orthogonal, `det R = -1`, `tr (R A) = σ₁+σ₂+σ₃`; (c) `∀ R` orthogonal with `det R = 1`, `tr (R A) ≤ σ₁+σ₂-σ₃`; (d) `R = V * Dz * Uᵀ` (`Dz = diag(1,1,-1)`), orthogonal, `det R = 1`, `tr (R A) = σ₁+σ₂-σ₃`. |
| 6 (squared error) | `Formal.Geometry.KabschRigid.kabsch_so3_o3_sqerr_gap` | With `∑ᵢ vecMulVec xᵢ yᵢ = U * Sig σ * Vᵀ` and the same hypotheses: `∃ Ro Rs` with `Ro = V * Uᵀ`, `Rs = V * Dz * Uᵀ`, `Ro` orthogonal with `det = -1` minimising `∑ sqNorm (R *ᵥ xᵢ - yᵢ)` over all orthogonal `R`, `Rs` orthogonal with `det = 1` minimising it over all orthogonal `R` with `det R = 1`, and `E Rs - E Ro = 4 * σ₃`. |

Supporting definitions and lemmas: `sqNorm`, `Dz`, `Sig`, `Dz_mul_self`, `Dz_transpose`, `Dz_det`, `trace_Sig_mul`, `trace_Sig`, `trace_Dz_Sig`, `orth_comm`, `sum_dot_eq_trace`.

Renamed: `so3_chiral_4sigma_gap` is now `so3_chiral_trace_cap` (the old name claimed a gap that the theorem did not state).

## Modelling assumptions taken as hypotheses

- The singular value decomposition `A = U diag(σ) Vᵀ` of the cross-covariance is a hypothesis of Result 6 (its existence is not proved here).
- `det U * det V = -1` in Result 6. The complementary case `det U * det V = 1` (no gap) is not a Lean theorem.

## Not formalized

- Existence of the SVD, the Kabsch algorithm itself, uniqueness of the optimal rotation, the `det U det V = +1` case, scale estimation (Umeyama), dimensions other than 3 for Results 3 and 6, robustness to noise.

## Trust

Every theorem is checked by the Lean kernel (no `sorry`, `axiom`, `native_decide`; enforced by `scripts/check_catalogue.py`). The dependency audit is `formal/FormalTests/Axioms.lean`, which is generated from the catalogue. The Python tests in `tests/test_kabsch_rigid.py` are independent exact-arithmetic checks, not part of the Lean trust base.

## Reproducibility

```sh
cd formal && lake build Formal.Geometry.KabschRigid
python -m unittest tests.test_kabsch_rigid -v
```
