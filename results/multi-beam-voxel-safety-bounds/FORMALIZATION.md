# Formalization Notes: `multi-beam-voxel-safety-bounds`

## Lean Module

- **Source:** [`formal/Formal/Physics/VoxelOptics.lean`](../../formal/Formal/Physics/VoxelOptics.lean)
- **Axiom Audit:** [`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) — every exported theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

## Exported Theorems

| Theorem | Summary |
| --- | --- |
| `Formal.Physics.VoxelOptics.gaussian_beam_envelope` | Exact axial peak irradiance decay, unique $|z| = z_R$ half-peak characterization, and far-field divergence bound. |
| `Formal.Physics.VoxelOptics.multibeam_voxel_ratio` | Exact $M(1 + (z/z_R)^2)$ off-focus fluence contrast and necessary/sufficient beam-count threshold $M \ge \Phi_{\mathrm{target}}/\Phi_{\mathrm{MPE}}$. |
| `Formal.Physics.VoxelOptics.aperture_separation_rad` | Exact axial beam-separation clearance $|z| \ge 2 w_0 L / D$ across aperture diameter $D$. |
| `Formal.Physics.VoxelOptics.pointing_jitter_strehl` | Exact focal fluence attenuation floor under bounded pointing jitter and retention tolerance $L \sigma_\alpha \le w\sqrt{-(\ln\eta)/2}$. |
| `Formal.Physics.VoxelOptics.eye_safe_fluence_budget` | Exact $M$-invariant total power floor $\frac{\pi w_0^2}{2}\Phi_{\mathrm{target}}$ with $P_0 = P_{\mathrm{tot}} / M$ per-beam scaling. |

## Reproducibility

```sh
cd formal && lake build Formal.Physics.VoxelOptics FormalTests.Axioms
python3 -m scripts.verify multi-beam-voxel-safety-bounds
python3 -m unittest tests/test_voxel_optics.py -v
```
