# Renyi Differential Privacy Composition, Optimal Order Conversion, and Utility Floors

## Problem and Prior Work

Rényi differential privacy (Mironov 2017, [doi:10.1109/CSF.2017.11](https://doi.org/10.1109/CSF.2017.11)) yields exact additive sequential composition for Gaussian mechanisms and sharp conversion to $(\varepsilon, \delta)$-DP with $O(\sqrt{T\ln(1/\delta)})$ scaling.

## Main Theorems

1. **Gaussian Mechanism RDP Scaling**: $D_\alpha = \alpha\Delta^2/(2\sigma^2) > 0$ strictly decreases in noise scale $\sigma$.
2. **$T$-Fold Additive Composition**: Composing $T$ mechanisms bounded by $\varepsilon_0$ obeys $\sum_{t < T} \varepsilon_t \le T\varepsilon_0$.
3. **Optimal RDP-to-$(\varepsilon, \delta)$ Conversion**: For $B, L > 0$, $\alpha B + L/(\alpha - 1) \ge B + 2\sqrt{BL}$ for all $\alpha > 1$, uniquely attained at $\alpha^* = 1 + \sqrt{L/B}$.
4. **Privacy-Utility Variance Floor**: $T\alpha\Delta^2/(2\sigma^2) \le \varepsilon \iff \sigma^2 \ge T\alpha\Delta^2/(2\varepsilon)$.
5. **Post-Processing Monotonicity**: Data-processing contraction plus order monotonicity preserves $(\alpha_1, \varepsilon_{\mathrm{hi}})$-RDP.

## Verification

Formalized in [RenyiDP.lean](../../formal/Formal/Stats/RenyiDP.lean) and tested in [renyi_dp.py](../../solved/renyi_dp.py) and [test_renyi_dp.py](../../tests/test_renyi_dp.py).
