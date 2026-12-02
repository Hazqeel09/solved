# Multi-Target Assignment Identity Margins, Spectral Disambiguation, and Occlusion Horizons

## Problem Statement

Establish five exact stochastic-tracking and combinatorial-assignment theorems:

1. **Zero-Swap $2 \times 2$ Hungarian Assignment Margin.** For two tracks $x_1, x_2$ in a real inner product space with bounded measurement errors $\|z_i - x_i\| \le r$, minimum-squared-distance assignment uniquely recovers true identities ($\|z_1 - x_1\|^2 + \|z_2 - x_2\|^2 < \|z_1 - x_2\|^2 + \|z_2 - x_1\|^2$) whenever $\|x_1 - x_2\| > 2r$, and ties sharply at $\|x_1 - x_2\| = 2r$.
2. **Gaussian / Mahalanobis Pairwise Swap Chernoff Threshold.** Under separation $\Delta > 0$, noise $\sigma > 0$, and target swap rate $\delta \in (0, 1/2]$, $\frac{1}{2}\exp(-\Delta^2/(8\sigma^2)) \le \delta$ holds if and only if $\Delta/\sigma \ge \sqrt{8\ln(1/(2\delta))}$.
3. **Spectral-Feature Disambiguation Margin Through Collision.** Augmenting spatial state with an orthogonal spectral feature separated by $\Delta_f > 0$ (noise $\sigma_f > 0$) preserves strictly positive joint Mahalanobis distance $\sqrt{(\Delta/\sigma)^2 + (\Delta_f/\sigma_f)^2} \ge \Delta_f/\sigma_f > 0$ even at collision $\Delta = 0$.
4. **Exact Maximum Safe Occlusion Horizon.** Under linear occlusion variance inflation $P(k) = P_0 + k Q$, the uncertainty envelope $\kappa\sqrt{P_0 + k Q} \le R_{\mathrm{cap}}$ holds if and only if $k \le ((R_{\mathrm{cap}}/\kappa)^2 - P_0)/Q$.
5. **Continue-vs.-Abort Occlusion Decision Rule.** When remaining time-to-go $k_{\mathrm{go}} > k_{\max}$, blind continuation incurs strictly positive wasted energy plus violation penalty $k_{\mathrm{go}} c_{\mathrm{step}} + C_{\mathrm{viol}} > 0$, strictly dominated by immediate abort.

## Literature Context

- H. W. Kuhn (1955), *The Hungarian method for the assignment problem*, Naval Research Logistics Quarterly 2(1–2):83–97, <https://doi.org/10.1002/nav.3800020109>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [AssignOcclusion.lean](../../formal/Formal/Stats/AssignOcclusion.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Exact rational and floating-point oracle: [assign_occlusion.py](../../solved/assign_occlusion.py); tests: [test_assign_occlusion.py](../../tests/test_assign_occlusion.py).
