# Rigid Marker-Constellation Identifiability and Epipolar Ghost Elimination Barriers

## Problem Statement

Establish five exact discrete- and projective-geometry theorems for noisy rigid point constellations and multi-view stereo correspondence:

1. **Pairwise Edge-Length Perturbation Sandwich.** Under bounded per-point localization noise $\|q_i - p_i\| \le \varepsilon$ and $\|q_j - p_j\| \le \varepsilon$, every measured pairwise edge length satisfies $|\|q_i - q_j\| - \|p_i - p_j\|| \le 2\varepsilon$.
2. **Permutation-Free Unique Constellation Identifiability.** If distinct sorted edge lengths separate by $\Delta_{\min} = d_2 - d_1 > 4\varepsilon$, measured lengths preserve strict order $e_1 < e_2$ for every admissible noise realization (zero permutation/yaw-flip ambiguity); conversely, $d_2 - d_1 \le 4\varepsilon$ admits an exact adversarial swap witness $e_2 \le e_1$.
3. **Triangle Altitude Signed-Orientation Preservation Wall.** For a triangle of signed altitude $h > 0$ above a base edge with convex foot parameter $t \in [0, 1]$, bounded vertex normal perturbations $|\delta_1|, |\delta_2|, |\delta_3| \le \varepsilon$ preserve strictly positive signed orientation $(h + \delta_3) - ((1 - t)\delta_1 + t\delta_2) > 0$ if and only if $2\varepsilon < h$; at $2\varepsilon \ge h$ an explicit witness collapses or inverts orientation.
4. **Rectified Stereo Epipolar Ghost-Pair Quadratic Ceiling.** With $K \ge 1$ targets over image height $H > 0$ and epipolar band half-width $\delta_y > 0$, per-target expected ghosts $g_1 = (K - 1)\min(1, 2\delta_y/H)$ satisfy $0 \le g_1 \le 2(K - 1)\delta_y/H$, and total expected ghost pairs satisfy $K g_1 \le 2 K(K - 1)\delta_y/H$.
5. **Third-View Parallax Ghost-Elimination Lower Bound.** A depth-offset ghost at $z + \Delta z > 0$ ($\Delta z \ne 0$) generates exact third-view parallax $|f b_3 / z - f b_3 / (z + \Delta z)| = f b_3 |\Delta z| / (z(z + \Delta z)) \ge f b_3 |\Delta z| / (z(z + |\Delta z|))$, strictly exceeding $2\sigma_u$ whenever $2\sigma_u z(z + |\Delta z|) < f b_3 |\Delta z|$.

## Literature Context

- R. Hartley and A. Zisserman (2004), *Multiple View Geometry in Computer Vision* (2nd ed.), Cambridge University Press, <https://doi.org/10.1017/CBO9780511811685>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [MarkerEpipolar.lean](../../formal/Formal/Geometry/MarkerEpipolar.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Exact rational and floating-point oracle: [marker_epipolar.py](../../solved/marker_epipolar.py); tests: [test_marker_epipolar.py](../../tests/test_marker_epipolar.py).
