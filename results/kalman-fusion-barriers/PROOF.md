# Kalman Filtering Optimality, Steady-State DARE, Information Fusion, and Delay Inflation

## 1. Statement of the Problem

Recursive linear-Gaussian state estimation and asynchronous multi-sensor fusion are governed by five exact variance and precision identities:

1. **Kalman Gain Global Variance Optimality:** For prior variance $P > 0$ and measurement variance $R > 0$, any linear estimator with gain $K$ has posterior variance $V(K) = (1 - K)^2 P + K^2 R$. At the Kalman gain $K^* = P / (P + R)$, $V(K) = \frac{P R}{P + R} + (P + R)(K - K^*)^2 \ge V(K^*)$, with strict variance reduction $V(K^*) < \min(P, R)$.
2. **Exact Closed-Form Scalar DARE Steady-State Variance:** For process noise $Q > 0$ and measurement noise $R > 0$, $P^* = \frac{Q + \sqrt{Q^2 + 4 Q R}}{2}$ satisfies $Q < P^*$, the exact discrete algebraic Riccati fixed point $P^* = \frac{P^* R}{P^* + R} + Q$, and steady-state posterior variance $0 < P^* - Q < R$.
3. **Multi-Sensor Information-Form Additivity & Strict Dominance:** For prior variance $P_0 > 0$ and $m$ independent sensors with variances $R_k > 0$, fused precision $J_{\mathrm{tot}} = 1/P_0 + \sum_{k=1}^m 1/R_k$ yields fused variance $P_{\mathrm{tot}} = 1 / J_{\mathrm{tot}} \le P_0$ strictly smaller than every individual sensor variance $R_k$.
4. **Delayed Measurement Linear Variance Inflation:** Across unmeasured delay steps $d_1 < d_2$ with process noise $Q > 0$, predicted variance $P^+ + d Q$ inflates strictly by exact increment $(d_2 - d_1) Q$.
5. **Normalized Innovation Squared (NIS) State-Update Identity:** With innovation variance $S = P + R$, state correction $\Delta \hat{x} = (P / S) \nu$, and $\mathrm{NIS} = \nu^2 / S \ge 0$, $(\Delta \hat{x})^2 = (P^2 / S)\,\mathrm{NIS}$.

## 2. Proofs

Theorem 1 completes the square at $K^* = P / (P + R)$. Theorem 2 verifies $P^{*2} - Q P^* - Q R = 0$ directly from $\sqrt{Q^2 + 4 Q R}^2 = Q^2 + 4 Q R$. Theorem 3 applies order-reversing inversion to $1/R_k < J_{\mathrm{tot}}$. Theorems 4 and 5 are direct rational algebra.

## 3. Literature Context

Optimal recursive linear filtering and discrete Riccati variance equations were introduced by Kalman (1960, *J. Basic Eng.* 82(1):35–45, [doi:10.1115/1.3662552](https://doi.org/10.1115/1.3662552)).
