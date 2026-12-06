# Gradient Descent under Smoothness and Polyak-Lojasiewicz, and Nesterov Acceleration for Strongly Convex Functions

## Setting

$E$ is a real inner product space. A function $f:E\to\mathbb R$ has **gradient** $g:E\to E$ if for every $x$ the Fréchet derivative of $f$ at $x$ is $z\mapsto\langle g(x),z\rangle$. It is **$L$-smooth** if $\|g(x)-g(y)\|\le L\|x-y\|$. The inequality $\|g(x)\|^2\ge2\mu(f(x)-f_*)$ with $f\ge f_*$ is the **PL inequality**. **$\mu$-strong convexity** is *encoded* by the first-order inequality $f(x)+\langle g(x),z-x\rangle+\frac\mu2\|z-x\|^2\le f(z)$ for all $x,z$ (equivalent to strong convexity for differentiable $f$; the equivalence is not formalized). The constants satisfy $0<\mu\le L$. $\kappa=L/\mu$.

## Results

1. **Descent lemma** (Nesterov 2004, Lemma 1.2.3 and Thm 2.1.5). For $L$-smooth $f$: $f(y)\le f(x)+\langle g(x),y-x\rangle+\frac L2\|y-x\|^2$, hence $f(x-\eta g(x))\le f(x)-(\eta-\frac L2\eta^2)\|g(x)\|^2$ and $f(x-g(x)/L)\le f(x)-\|g(x)\|^2/(2L)$. Lean: `smooth_upper_bound`, `smooth_descent_step`, `smooth_descent_step_inv`.
2. **Optimal step factor.** For $L>0$, $\eta-\frac L2\eta^2=\frac1{2L}-\frac L2(\eta-\frac1L)^2\le\frac1{2L}$ with equality iff $\eta=1/L$. This is a statement about a real function of $\eta$; combined with 1 it says $1/L$ gives the largest guaranteed decrease from the bound in 1. Lean: `descent_factor_max`.
3. **Gradient descent under PL** (Polyak 1963; Karimi, Nutini and Schmidt 2016, Thm 1). If $f$ is $L$-smooth, $f\ge f_*$, PL holds with $0<\mu\le L$, and $x_{k+1}=x_k-g(x_k)/L$, then $f(x_{k+1})-f_*\le(1-\mu/L)(f(x_k)-f_*)$ and $f(x_k)-f_*\le(1-\mu/L)^k(f(x_0)-f_*)\le e^{-k\mu/L}(f(x_0)-f_*)$. Lean: `gd_pl_step`, `gd_pl_linear_convergence`; scalar recursion lemma `geom_exp_bound`.
4. **Step-size wall on the scalar quadratic.** For $f(x)=\frac L2x^2$, gradient descent multiplies the iterate by $1-\eta L$; $|1-\eta L|<1\iff0<\eta<2/L$, and for $\eta>2/L$ every nonzero $x$ satisfies $|x|<|(1-\eta L)x|$. Lean: `quad_step_instab` (a statement about the factor $1-\eta L$).
5. **Iteration count.** For $\kappa>0$, $\varepsilon\in(0,1)$: $e^{-k/\kappa}\le\varepsilon\iff k\ge\kappa\ln(1/\varepsilon)$. Lean: `cond_iter_floor` (a statement about the real function $e^{-k/\kappa}$).
6. **Nesterov's accelerated rate for strongly convex smooth functions** (Nesterov 2004, Thm 2.2.3; Lyapunov form: Wilson, Recht and Jordan 2021). Let $f$ be $L$-smooth and $\mu$-strongly convex (first-order encoding), $0<\mu\le L$, $\tau=\sqrt{\mu/L}$, $x_*\in E$ arbitrary. If $(1+\tau)y_k=x_k+\tau v_k$, $x_{k+1}=y_k-g(y_k)/L$, $v_{k+1}=(1-\tau)v_k+\tau y_k-(\tau/\mu)g(y_k)$, $v_0=x_0$, then $\Phi_{k+1}\le(1-\tau)\Phi_k$ for $\Phi_k=f(x_k)-f(x_*)+\frac\mu2\|v_k-x_*\|^2$, and $f(x_k)-f(x_*)\le(1-\sqrt{\mu/L})^k\big(f(x_0)-f(x_*)+\frac\mu2\|x_0-x_*\|^2\big)$. When $x_*$ is the minimizer this is the classical accelerated bound. Lean: `nesterov_lyapunov_step`, `nesterov_strongly_convex_rate` (algebraic core `nesterov_core`).
7. **Comparison of rate formulas.** For $\kappa>1$: $0<\frac{\sqrt\kappa-1}{\sqrt\kappa+1}<1$, $\frac{\sqrt\kappa-1}{\sqrt\kappa+1}<\frac{\kappa-1}{\kappa+1}$, and $1-\frac1{\sqrt\kappa}<1-\frac1\kappa$. This compares two formulas; it is *not* itself a convergence theorem. Together, 3 and 6 give contraction factors $1-1/\kappa$ (gradient descent under PL) and $1-1/\sqrt\kappa$ (Nesterov), and the last inequality orders them. Lean: `sqrt_rate_lt_rate`.

## Proofs

**1.** Let $v=y-x$ and $h(t)=f(x+tv)-t\langle g(x),v\rangle-\frac L2t^2\|v\|^2$. By the chain rule $h'(t)=\langle g(x+tv)-g(x),v\rangle-Lt\|v\|^2\le\|g(x+tv)-g(x)\|\|v\|-Lt\|v\|^2\le Lt\|v\|^2-Lt\|v\|^2=0$ for $t\in(0,1)$ (Cauchy-Schwarz and Lipschitz). So $h$ is nonincreasing on $[0,1]$ and $h(1)\le h(0)$, which is the first inequality. Put $y=x-\eta g(x)$: $\langle g,-\eta g\rangle=-\eta\|g\|^2$ and $\frac L2\eta^2\|g\|^2$. For $\eta=1/L$, $\frac1L-\frac L2\frac1{L^2}=\frac1{2L}$.

**2.** Expand the square; if the factor equals $\frac1{2L}$ then $(\eta-\frac1L)^2=0$.

**3.** By 1 and PL, $f(x^+)\le f(x)-\frac{\|g\|^2}{2L}\le f(x)-\frac\mu L(f(x)-f_*)$. Induction with $0\le1-\mu/L$ gives the geometric bound; $1-s\le e^{-s}$ gives the exponential one.

**4, 5.** Direct computation with absolute values and logarithms.

**6.** Write $\sigma=\tau/\mu$, so $\mu\sigma^2=1/L$ and $\mu\sigma=\tau$. Set $f_x,f_y,f_*,f^+$ for the values at $x_k,y_k,x_*,x_{k+1}$ and $g=g(y_k)$. From $(1+\tau)y=x+\tau v$ we get $x-y=\tau(y-v)$. Strong convexity based at $y$ gives $f_x\ge f_y+\langle g,x-y\rangle+\frac\mu2\|x-y\|^2$ and $f_*\ge f_y+\langle g,x_*-y\rangle+\frac\mu2\|x_*-y\|^2$; part 1 gives $f^+\le f_y-\|g\|^2/(2L)$. Multiply the first by $1-\tau\ge0$, the second by $\tau\ge0$, add the third, and expand $\|v_{k+1}-x_*\|^2$ with $v_{k+1}-x_*=(1-\tau)(v-y)+(y-x_*)-\sigma g$. All cross terms with $g$ cancel because $\mu\sigma=\tau$, the $\|g\|^2$ terms cancel because $\mu\sigma^2=1/L$, and what remains is
$$\Phi_{k+1}-(1-\tau)\Phi_k\le-\tfrac\mu2\tau(1-\tau)(1+\tau)\|v-y\|^2\le0.$$
Induction gives $\Phi_k\le(1-\tau)^k\Phi_0$ with $v_0=x_0$, and $f(x_k)-f(x_*)\le\Phi_k$.

**7.** With $s=\sqrt\kappa$: $\frac{s-1}{s+1}<\frac{s^2-1}{s^2+1}\iff(s-1)(s^2+1)<(s^2-1)(s+1)\iff0<2s(s-1)$; and $1/\kappa<1/s$ for $s>1$.

## Novelty and prior work

Known. All results are textbook: Polyak 1963; Nesterov 2004 (Lemma 1.2.3, Thm 2.1.5, Thm 2.2.3); Karimi, Nutini and Schmidt 2016; Wilson, Recht and Jordan 2021. The entry is a formalization. Checked on 2026-12-06: Mathlib contains none of these (text search for the descent lemma, Polyak-Lojasiewicz and Nesterov finds nothing relevant).

## Verification

Lean: [SmoothPLOpt.lean](../../formal/Formal/Stats/SmoothPLOpt.lean). Python: [smooth_pl_opt.py](../../solved/smooth_pl_opt.py) with [test_smooth_pl_opt.py](../../tests/test_smooth_pl_opt.py) runs gradient descent and Nesterov's scheme in exact rational arithmetic on diagonal quadratics (random spectra, fixed seeds) and checks the descent lemma for steps in $[0,2/L]$, the PL inequality, the PL contraction, the exact Lyapunov decrease $\Phi_{k+1}\le(1-\tau)\Phi_k$ (needs rational $\sqrt{\mu/L}$), the bound against gradient descent at $\kappa=100$, divergence beyond $2/L$, and degenerate cases ($\kappa=1$, starting at the minimizer). The iteration-count helper uses floating point and is not a certificate.

## Scope and limitations

- Strong convexity is the first-order inequality above; the standard definition and the equivalence are not formalized.
- The PL theorem is gradient descent with step exactly $1/L$ and needs $\mu\le L$ as a hypothesis.
- Nesterov: only the constant-momentum scheme for strongly convex functions. No convex (non-strongly-convex) $O(1/k^2)$ rate and no lower-bound (optimality) theorem for first-order methods is claimed.
- Nothing is claimed to be sharp. On a quadratic the exact gradient-descent factor on $f$ is $(1-\mu/L)^2$ in the worst eigendirection, so result 3 is not tight there.
