# Formalization Notes: `ridge-loo-capacity-barriers`

## Lean Module

- **Source:** [`formal/Formal/Stats/RidgeCapacity.lean`](../../formal/Formal/Stats/RidgeCapacity.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Stats.RidgeCapacity.ridge_normal_global_opt` | Global optimality of ridge normal-equation solutions with exact quadratic excess `‖X(w - wHat)‖₂² + λ ‖w - wHat‖₂²`. |
| `Formal.Stats.RidgeCapacity.sherman_morrison_inv_exact` | Exact two-sided Sherman–Morrison rank-one matrix inverse `(A + s u vᵀ)⁻¹` for arbitrary square real matrices. |
| `Formal.Stats.RidgeCapacity.hat_df_monotone_bounds` | Monotonicity and `[0, p]` bounds of spectral effective degrees of freedom `df(λ)` and ridge coefficient norm shrinkage. |
| `Formal.Stats.RidgeCapacity.obs_quadratic_pruning` | Exact Optimal Brain Surgeon single-weight pruning update `δ*` and global minimum quadratic loss `w_q² / (2 (H⁻¹)_{qq})`. |
| `Formal.Stats.RidgeCapacity.rank_capacity_floor` | Eckart–Young–Mirsky Frobenius rank-capacity residual floor `∑_{j ≥ r} σ_j² ≤ ∑_j ‖σ_j u_j - yHat_j‖²` in any real inner-product space. |

## Reproducibility

```sh
cd formal && lake build Formal.Stats.RidgeCapacity FormalTests.Axioms
python3 -m scripts.verify ridge-loo-capacity-barriers
python3 -m unittest tests/test_ridge_capacity.py -v
```
