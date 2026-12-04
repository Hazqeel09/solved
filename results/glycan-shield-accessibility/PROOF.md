# Solvent-Accessible Surface Inflation, Glycan-Shield Solid Angles, and Steric Probe Exclusion

## Problem Statement

Establish five exact macromolecular surface-accessibility and glycan-shielding theorems:

1. **Lee–Richards Probe-Radius Area Inflation.** Rolling a spherical probe of radius $r_p > 0$ over radius $R > 0$ expands accessible area by exact factor $(1 + r_p / R)^2 > 1$.
2. **Glycan Cone Solid-Angle Occlusion.** A shielding cone of half-angle $\alpha \in (0, \pi)$ occludes solid angle $\Omega(\alpha) = 2\pi(1 - \cos\alpha) \in (0, 4\pi)$, strictly increasing in $\alpha$ with hemisphere fraction $1/2$ at $\alpha = \pi/2$.
3. **Multi-Glycan Union-Bound Accessible Floor.** $K$ shielding patches of areas $A_i$ leave unshielded area $A_{\mathrm{free}} \ge A_{\mathrm{tot}} - \sum_i A_i$.
4. **Steric Cleft Probe-Clearance Wall.** A spherical probe of radius $r_p$ fits between flanking spheres of radii $R_1, R_2$ at separation $D$ iff $R_1 + R_2 + 2 r_p \le D$.
5. **Hydrophobic BSA Solvation Transfer Monotonicity.** Linear transfer free energy $\Delta G = -\gamma\,\mathrm{BSA}$ ($\gamma > 0$) strictly lowers energy by $-\gamma(\mathrm{BSA}_2 - \mathrm{BSA}_1) < 0$.

## Literature Context

- B. Lee and F. M. Richards (1971), *The interpretation of protein structures: estimation of static accessibility*, J. Molecular Biology 55(3):379–400, <https://doi.org/10.1016/0022-2836(71)90324-X>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [GlycanShield.lean](../../formal/Formal/Biophysics/GlycanShield.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [glycan_shield.py](../../solved/glycan_shield.py); tests: [test_glycan_shield.py](../../tests/test_glycan_shield.py).
