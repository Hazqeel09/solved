# Online Gradient Descent Regret, AdaGrad Telescoping, and Strongly-Convex Steps

## Problem and Prior Work

Online convex optimization (Hazan, Agarwal & Kale 2007, [doi:10.1007/s10994-007-5016-8](https://doi.org/10.1007/s10994-007-5016-8)) yields exact telescoping regret bounds for online gradient descent, adaptive step-size schedules, and strongly convex $1/(\mu t)$ updates.

## Main Theorems

1. **Hilbert-Space OGD Telescoping Regret**: $\sum_{t < T} \langle g_t, x_t - u \rangle \le \frac{\|x_0 - u\|^2}{2\eta} + \frac{\eta}{2}\sum_{t < T} \|g_t\|^2$.
2. **Optimal OGD Step Size**: $\frac{D^2}{2\eta} + \frac{\eta}{2} T G^2 \ge D G \sqrt{T}$, uniquely attained at $\eta^* = D/(G\sqrt{T})$.
3. **Projected OGD Preservation**: Non-expansive convex projection preserves the exact single-step OGD inequality.
4. **AdaGrad Scalar Telescoping**: For $S_{k+1} = S_k + a_k > 0$ ($a_k \ge 0$), $\sum_{k < T} a_k / \sqrt{S_{k+1}} \le 2(\sqrt{S_T} - \sqrt{S_0}) \le 2\sqrt{S_T}$.
5. **Strongly-Convex $1/(\mu t)$ Cancellation**: With $\eta_t = 1/(\mu t)$, $1/\eta_t - 1/\eta_{t-1} - \mu = 0$ identically for all $t \ge 1$.

## Verification

Formalized in [OnlineConvex.lean](../../formal/Formal/Stats/OnlineConvex.lean) and tested in [online_convex.py](../../solved/online_convex.py) and [test_online_convex.py](../../tests/test_online_convex.py).
