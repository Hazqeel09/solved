# Formalization Notes: `shared-frame-stereo-bounds`

## Lean Module

- **Source:** [`formal/Formal/Geometry/StereoBounds.lean`](../../formal/Formal/Geometry/StereoBounds.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Geometry.StereoBounds.stereo_triang_envelope` | Exact worst-case rectified stereo depth error envelope and depth-to-lateral anisotropy ratio $z / b$. |
| `Formal.Geometry.StereoBounds.common_mode_cancel` | Identical cancellation of shared translation bias and $O(\|p_1 - p_2\|)$ calibration-error scaling under shared-frame observation. |
| `Formal.Geometry.StereoBounds.subpixel_log_contrast` | Exact bright/dark sub-pixel log-contrast thresholds and dark-target impossibility wall $\eta < 1 - e^{-\Theta}$. |
| `Formal.Geometry.StereoBounds.disparity_depth_box` | Necessary and sufficient minimum baseline $b \ge z_{\max}^2 \sigma_d / (f \varepsilon_z)$ across a depth slice. |
| `Formal.Geometry.StereoBounds.baseline_sweet_spot` | Necessary and sufficient maximum baseline $b \le d_{\max}^2 \varepsilon_z / (f \sigma_d)$ for a nonempty certified depth box. |

## Reproducibility

```sh
cd formal && lake build Formal.Geometry.StereoBounds FormalTests.Axioms
python3 -m scripts.verify shared-frame-stereo-bounds
python3 -m unittest tests/test_stereo_bounds.py -v
```
