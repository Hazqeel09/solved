# Discrete-Time Lyapunov Contraction, Input-to-State Stability, LQR Riccati, and Saturation Walls

## Problem Statement

Establish five exact quantitative theorems for discrete-time nonlinear stability, optimal control, and actuator-constraint limits:

1. **Discrete-Time Lyapunov Geometric and Exponential Contraction.** If $V : \mathbb{N} \to \mathbb{R}_{\ge 0}$ satisfies $V(k + 1) \le (1 - \alpha) V(k)$ with $\alpha \in (0, 1)$, then for every $k \in \mathbb{N}$,
   $$V(k) \le (1 - \alpha)^k V(0) \le e^{-\alpha k} V(0).$$
2. **Discrete-Time Input-to-State Stability (ISS) Disturbance Tube.** If $V(k + 1) \le \rho V(k) + \gamma d$ with $\rho \in [0, 1)$, $\gamma \ge 0$, $d \ge 0$, then setting $R = \gamma d / (1 - \rho)$, every trajectory satisfies $V(k + 1) - R \le \rho(V(k) - R)$ and $V(k) \le R + \rho^k(V(0) - R)$; in particular, $\{V \le R\}$ is positively invariant.
3. **Exact 1-Step Discrete LQR Bellman Optimality and Riccati Update.** For scalar dynamics $x^+ = a x + b u$, stage cost $q x^2 + r u^2$ ($q \ge 0, r > 0$), and terminal cost $p (x^+)^2$ ($p \ge 0$), setting $D = r + b^2 p > 0$, $K^* = a b p / D$, and $p^+ = q + a^2 p r / D$,
   $$q x^2 + r u^2 + p(a x + b u)^2 = p^+ x^2 + D(u + K^* x)^2 \ge p^+ x^2,$$
   uniquely minimized globally at linear state feedback $u^* = -K^* x$.
4. **Actuator Saturation Region-of-Attraction Escape Wall.** For an unstable scalar mode $x_{k+1} = a x_k + u_k$ ($a > 1$) under bounded actuation $|u_k| \le u_{\max}$ ($u_{\max} > 0$), every initial state satisfying $|x_0| > R = u_{\max} / (a - 1)$ with margin $\delta = |x_0| - R > 0$ escapes strictly monotonically and exponentially,
   $$|x_k| \ge R + a^k \delta \quad \text{and} \quad |x_k| < |x_{k+1}| \qquad \forall k \in \mathbb{N},$$
   under every admissible control sequence.
5. **Discrete Deadzone Chattering Threshold.** For deadzone radius $\varepsilon > 0$ and quantized feedback step $\eta > 0$: stepping inward from the deadzone boundary $x = \varepsilon$ remains inside $[-\varepsilon, \varepsilon]$ if and only if $\eta \le 2\varepsilon$; stepping inward from any $x \in [-\varepsilon, \varepsilon]$ stays inside when $\eta \le \varepsilon$; and whenever $\eta > 2\varepsilon$, stepping from $x = \varepsilon$ overshoots strictly below $-\varepsilon$ ($\varepsilon - \eta < -\varepsilon$).

## Proof Summary

- **Theorem 1.** Induction yields $V(k) \le (1 - \alpha)^k V(0)$; combining $0 \le 1 - \alpha \le e^{-\alpha}$ with monotonicity of $t \mapsto t^k$ yields $(1 - \alpha)^k \le e^{-\alpha k}$.
- **Theorem 2.** Using $(1 - \rho) R = \gamma d$, subtracting $R$ from both sides of $V(k + 1) \le \rho V(k) + \gamma d$ yields $V(k + 1) - R \le \rho(V(k) - R)$; induction gives the closed-form trajectory tube and positive invariance.
- **Theorem 3.** Clearing $D = r + b^2 p > 0$ reduces the Bellman completion-of-squares identity to a polynomial identity; nonnegativity of $D(u + K^* x)^2$ proves global optimality.
- **Theorem 4.** Reverse triangle inequality gives $|x_{k+1}| \ge a |x_k| - |u_k| \ge a |x_k| - u_{\max}$; subtracting $R = u_{\max}/(a - 1)$ gives $|x_{k+1}| - R \ge a(|x_k| - R)$, and induction proves $|x_k| \ge R + a^k \delta$ and $|x_{k+1}| > |x_k|$.
- **Theorem 5.** Direct case analysis on $|\varepsilon - \eta| \le \varepsilon \iff -\varepsilon \le \varepsilon - \eta \le \varepsilon \iff \eta \le 2\varepsilon$.

## Literature Context

- E. D. Sontag (1989), *Smooth stabilization implies coprime factorization*, IEEE Trans. Automatic Control 34(4):435–443, <https://doi.org/10.1109/9.28018>.
- R. E. Kalman (1960), *Contributions to the theory of optimal control*, Boletín de la Sociedad Matemática Mexicana 5:102–119.

## Verification

- Lean 4.34.1 / Mathlib formalization: [LyapunovCtrl.lean](../../formal/Formal/Physics/LyapunovCtrl.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Exact rational oracle: [lyapunov_ctrl.py](../../solved/lyapunov_ctrl.py); tests: [test_lyapunov_ctrl.py](../../tests/test_lyapunov_ctrl.py).
