# Real-Time Lockstep Quantization, Anytime Optimal Stopping, and Clamped Scores

## Problem and Prior Work

Real-time anytime planning trades deliberation quality against latency cost (Zilberstein 1996, [doi:10.1609/aimag.v17i3.1232](https://doi.org/10.1609/aimag.v17i3.1232)), while lockstep decision grids, clamped scoring metrics, and multi-task time budgets impose sharp deterministic envelopes.

## Main Theorems

1. **Lockstep Grid Quantization Lag**: Snapping compute time $t \ge 0$ to grid period $\Delta > 0$ obeys $t \le \lceil t/\Delta \rceil \Delta < t + \Delta$.
2. **Zilberstein Exponential Anytime Stopping**: For $U(t) = Q_{\max}(1 - e^{-\lambda t}) - L t$, $t^* = \frac{1}{\lambda}\ln(\lambda Q_{\max}/L) > 0$ globally maximizes $U$ when $L < \lambda Q_{\max}$, while $t^* = 0$ is optimal over $t \ge 0$ when $\lambda Q_{\max} \le L$.
3. **Clamped Score Lipschitz Sensitivity**: $S(x) = \min(1, \max(0, (x - f)/(r - f))) \in [0, 1]$ is globally $1/(r - f)$-Lipschitz.
4. **Visible-vs-Hidden Portfolio Envelope**: Combined score $w s_{\mathrm{vis}} + (1 - w) s_{\mathrm{hid}}$ with $s_{\mathrm{hid}} \in [0, 1]$ lies in $[w s_{\mathrm{vis}}, w s_{\mathrm{vis}} + (1 - w)]$.
5. **Logarithmic Episode Time Allocation**: Under budget $\sum_i t_i = T$ and weights $w_i > 0$ ($W = \sum_i w_i$), proportional allocation $t_i^* = T w_i / W$ globally maximizes $\sum_i w_i \ln t_i$.

## Verification

Formalized in [AnytimeLockstep.lean](../../formal/Formal/Physics/AnytimeLockstep.lean) and tested in [anytime_lockstep.py](../../solved/anytime_lockstep.py) and [test_anytime_lockstep.py](../../tests/test_anytime_lockstep.py).
