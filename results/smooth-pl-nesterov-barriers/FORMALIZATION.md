# Statement Correspondence: `smooth-pl-nesterov-barriers`

Module: [SmoothPLOpt.lean](../../formal/Formal/Stats/SmoothPLOpt.lean), namespace `Formal.Stats.SmoothPLOpt`, Lean 4.34.1 with Mathlib. "Gradient" means `∀ x, HasFDerivAt f (innerSL ℝ (g x)) x` on a real inner product space `E`; "$L$-smooth" means `∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖`.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1. Descent lemma | `Formal.Stats.SmoothPLOpt.smooth_upper_bound` | gradient `g`, $L$-smooth: $f(y)\le f(x)+\langle g(x),y-x\rangle+\frac L2\|y-x\|^2$. |
| 1 | `Formal.Stats.SmoothPLOpt.smooth_descent_step` | same hypotheses: $f(x-\eta g(x))\le f(x)-(\eta-\frac L2\eta^2)\|g(x)\|^2$ for every real $\eta$. |
| 1 | `Formal.Stats.SmoothPLOpt.smooth_descent_step_inv` | $L>0$: $f(x-\frac1Lg(x))\le f(x)-\|g(x)\|^2/(2L)$. |
| 2. Optimal step factor | `Formal.Stats.SmoothPLOpt.descent_factor_max` | $L>0$: $\eta-\frac L2\eta^2=\frac1{2L}-\frac L2(\eta-\frac1L)^2$, $\le\frac1{2L}$, with equality iff $\eta=1/L$ (pure real-function statement). |
| 3. GD under PL | `Formal.Stats.SmoothPLOpt.gd_pl_step` | $L>0$, $L$-smooth, PL as `∀ x, 2*μ*(f x - fstar) ≤ ‖g x‖^2`: $f(x-g(x)/L)-f_*\le(1-\mu/L)(f(x)-f_*)$. (No lower bound `fstar ≤ f` needed for this step.) |
| 3 | `Formal.Stats.SmoothPLOpt.gd_pl_linear_convergence` | additionally `fstar ≤ f x` for all $x$, $0<\mu\le L$, iterates `x (k+1) = x k - (1/L) • g (x k)`: $f(x_k)-f_*\le(1-\mu/L)^k(f(x_0)-f_*)\le e^{-k\mu/L}(f(x_0)-f_*)$. |
| 3 (scalar) | `Formal.Stats.SmoothPLOpt.geom_exp_bound` | $e_{n+1}\le(1-\mu/L)e_n$, $0<\mu\le L$, $e_0\ge0$ implies the geometric and exponential bounds. |
| 4. Step wall | `Formal.Stats.SmoothPLOpt.quad_step_instab` | $L>0$: $|1-\eta L|<1\iff0<\eta<2/L$; $2/L<\eta$, $x\ne0$ imply $|x|<|(1-\eta L)x|$. A statement about the scalar factor; gradient descent on $\frac L2x^2$ is not formalized as a sequence. |
| 5. Iteration count | `Formal.Stats.SmoothPLOpt.cond_iter_floor` | $\kappa>0$, $0<\varepsilon<1$: $\kappa\ln(1/\varepsilon)>0$ and $(e^{-k/\kappa}\le\varepsilon\iff\kappa\ln(1/\varepsilon)\le k)$. |
| 6. Nesterov | `Formal.Stats.SmoothPLOpt.nesterov_lyapunov_step` | $L$-smooth, strongly convex in the first-order form `f x + ⟪g x, z-x⟫ + μ/2‖z-x‖^2 ≤ f z`, $0<\mu\le L$, $\tau=\sqrt{\mu/L}$, scheme hypotheses `hy`, `hx`, `hv`, any `xs`: $\Phi_{k+1}\le(1-\tau)\Phi_k$. |
| 6 | `Formal.Stats.SmoothPLOpt.nesterov_strongly_convex_rate` | additionally `v 0 = x 0`: $f(x_k)-f(x_s)\le(1-\sqrt{\mu/L})^k(f(x_0)-f(x_s)+\frac\mu2\|x_0-x_s\|^2)$. |
| 6 (core) | `Formal.Stats.SmoothPLOpt.nesterov_core` | the algebraic inequality behind the Lyapunov step, with the three inequalities as hypotheses. |
| 7. Rate formulas | `Formal.Stats.SmoothPLOpt.sqrt_rate_lt_rate` | $\kappa>1$: $0<r_N<1$, $r_N<r_{GD}$ (with $r_N=\frac{\sqrt\kappa-1}{\sqrt\kappa+1}$, $r_{GD}=\frac{\kappa-1}{\kappa+1}$) and $1-1/\sqrt\kappa<1-1/\kappa$. |

## Modelling assumptions taken as hypotheses

- Strong convexity is the first-order inequality stated above (the usual definition for differentiable functions; the equivalence is not proved).
- The PL inequality, $f\ge f_*$, $\mu\le L$, and the recursions defining the iterates are hypotheses of the corresponding theorems. The *descent lemma* and the *Lyapunov decrease* are proved, not assumed.

## Not formalized

- The convex (non-strongly-convex) accelerated rate $O(1/k^2)$ and estimate sequences in general.
- Lower bounds for first-order methods (optimality of Nesterov's rate).
- Equivalence of the first-order strong-convexity inequality with Mathlib's `StrongConvexOn`.
- Gradient descent on the scalar quadratic as an iteration (only the factor $1-\eta L$ is treated).

## Trust

Checked by the Lean kernel. The axiom audit in [Axioms.lean](../../formal/FormalTests/Axioms.lean) is generated from the catalogue; the theorems above depend only on `propext`, `Classical.choice` and `Quot.sound`.
