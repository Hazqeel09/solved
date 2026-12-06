# Turing onset conditions and the linear Fisher-KPP spreading speed

## Setting

* `J = [[a, b], [c, d]]` is a real 2x2 Jacobian of a two-species reaction system at a homogeneous steady state; `tr J = a + d`, `det J = ad - bc`.
* `Du, Dv` are diffusivities. For a Fourier mode with squared wavenumber `q = k^2 >= 0` the linearization of `u_t = D u_xx + f(u)` is the matrix `M_q = J - q diag(Du, Dv)` with trace `tr J - (Du + Dv) q` and determinant
  `h(q) = turingDet(q) = Du Dv q^2 - (Dv a + Du d) q + (ad - bc)`.
* **Modelling assumption (taken as a definition, not derived).** A "Turing instability" means: the homogeneous state is stable (`tr J < 0`, `det J > 0`) while for some `q > 0` the matrix `M_q` has a positive real eigenvalue. The reduction of a PDE to the matrices `M_q` is the standard Fourier-mode linearization and is not formalized.
* For the Fisher-KPP part: the linearization at the unstable state `u = 0` of `u_t = D u_xx + r u (1 - u)` is `u_t = D u_xx + r u` with `D > 0`, `r > 0`. A travelling profile is `u(t, x) = U(x - c t)`. Only **exponential profiles** `U(xi) = exp(-lam xi)` with real `lam > 0` are treated. Existence or uniqueness of nonlinear travelling fronts, and their stability, are not treated.

## Results

1. (Textbook; Murray 2003, Ch. 2.) If `a + d < 0` and `ad - bc > 0`, then `lam^2 - (a + d) lam + (ad - bc) > 0` for every real `lam >= 0`: `J` has no nonnegative real eigenvalue. Lean: `homog_stab_trace_det`.
2. (Textbook; Turing 1952; Murray 2003, Ch. 2.) If `Du = Dv = D >= 0`, `a + d < 0` and `ad - bc > 0`, then for every `q >= 0`: `tr M_q < 0` and `h(q) > 0`. Lean: `equal_diff_no_turing`.
3. (Textbook; Murray 2003, Ch. 2.) For `Du, Dv > 0` and `det J > 0`: there is `q > 0` with `h(q) < 0` if and only if `Dv a + Du d > 2 sqrt(Du Dv det J)`. Lean: `turing_onset_thresh`.
4. (Textbook.) If `Du, Dv > 0` and `S = Dv a + Du d > 0`, then `q_c = S / (2 Du Dv) > 0` and for all real `q`: `h(q) = h(q_c) + Du Dv (q - q_c)^2`; hence `h(q_c) <= h(q)`, with strict inequality for every `q != q_c`, so `q_c` is the unique minimizer. Lean: `turing_crit_wavenum`.
5. (Textbook.) If `h(q) < 0` then `(a - Du q)(d - Dv q) - bc = h(q)` and the characteristic polynomial `lam^2 - tr(M_q) lam + h(q)` has a real root `lam > 0`: a growing mode exists. Lean: `turing_negative_det_positive_eigenvalue`.
6. (Elementary calculus.) For real `lam, c, D, r, t, x` and `u(t, x) = exp(-lam (x - c t))`: `u_t = lam c u`, `u_x = -lam u`, `u_xx = lam^2 u`, and `u_t - D u_xx - r u = (lam c - D lam^2 - r) u`. Since `u > 0`, `u` solves the linearized equation iff `D lam^2 - c lam + r = 0`. Lean: `kpp_exp_profile_residual` (derivatives and the residual identity).
7. (Linear spreading-speed criterion; Fisher 1937; Kolmogorov-Petrovsky-Piskunov 1937; Aronson-Weinberger 1978; Murray 2002 (Vol. I), Ch. 13.) For `D > 0`, `r > 0` and every real `c`: there is a real `lam > 0` with `D lam^2 - c lam + r = 0` if and only if `c >= 2 sqrt(D r)`. Lean: `kpp_positive_decay_rate_iff`.
8. (Linear-determinacy computation.) For `D > 0`, `r > 0`, `lam > 0`: the speed `c(lam) = (D lam^2 + r) / lam` satisfies `c(lam) >= 2 sqrt(D r)`, with equality if and only if `lam = sqrt(r / D)`. So `2 sqrt(D r)` is the minimum over positive decay rates of the speed at which a positive exponential profile exists, attained at exactly one rate. Lean: `kpp_speed_min_over_decay_rates`.
9. (Algebra of the quadratic.) For `D < D2`, `r < r2`, `c > 0`: `c^2 - 4 D r >= 0` iff `2 sqrt(D r) <= c`; `lam* = -sqrt(r / D) < 0` solves `D lam^2 + 2 sqrt(D r) lam + r = 0`; and `2 sqrt(D r) < 2 sqrt(D2 r)`, `2 sqrt(D r) < 2 sqrt(D r2)`. Lean: `kpp_discriminant_double_root`. (This was previously presented as "the Fisher-KPP minimum speed"; it is only the discriminant.)

## Proofs

Write `S = Dv a + Du d`, `P = Du Dv`, `Delta = det J`.

1. `lam^2 - (a + d) lam + Delta = lam^2 + |a + d| lam + Delta > 0` because each term is nonnegative and `Delta > 0`.
2. With `Du = Dv = D`: `tr M_q = (a + d) - 2 D q < 0`, and `h(q) = (D q)^2 - (a + d)(D q) + Delta` is, with `x = D q >= 0`, `x^2 + |a + d| x + Delta > 0`.
3. `4 P h(q) = (2 P q - S)^2 - (S^2 - 4 P Delta)`. If `h(q) < 0` for some `q > 0` then `S q > P q^2 + Delta > 0` so `S > 0`, and `S^2 - 4 P Delta > (2Pq - S)^2 >= 0`, so `S > 2 sqrt(P Delta)`. Conversely if `S > 2 sqrt(P Delta)` then `S > 0` and `S^2 > 4 P Delta`; at `q = S / (2P) > 0` we get `h(q) = Delta - S^2 / (4P) < 0`.
4. Expand `P (q - q_c)^2 + h(q_c)` with `q_c = S / (2P)` and `h(q_c) = Delta - S^2 / (4P)`: it equals `h(q)`. `P > 0` and `(q - q_c)^2 > 0` for `q != q_c` give the strict inequality.
5. The first claim is a polynomial identity. If `det < 0` then `tr^2 - 4 det > tr^2`, so `w = sqrt(tr^2 - 4 det) > |tr|`, and `lam = (tr + w) / 2 > 0` satisfies `lam^2 - tr lam + det = 0`.
6. `exp(-lam (x - c t))` is a composition of `exp` with an affine function of `t` (resp. `x`); apply the chain rule. The residual is arithmetic.
7. (=>) From `D lam^2 - c lam + r = 0`: `c lam = D lam^2 + r`, and `D (D lam^2 + r - 2 sqrt(D r) lam) = (D lam - sqrt(D r))^2 >= 0`, so `c lam >= 2 sqrt(D r) lam`; divide by `lam > 0`. (<=) If `c >= 2 sqrt(D r) > 0`, then `c^2 - 4 D r >= 0` and `lam = (c + sqrt(c^2 - 4 D r)) / (2 D) > 0` is a root. For `c < 2 sqrt(D r)` the discriminant is negative (if `c >= 0`) or every root has the wrong sign (if `c < 0`, all terms `D lam^2 - c lam + r` are positive for `lam > 0`), which is the (=>) direction.
8. `(D lam^2 + r) / lam - 2 sqrt(D r) = D (lam - sqrt(r / D))^2 / lam`, using `sqrt(D r) = D sqrt(r / D)`; the right side is `>= 0` and is `0` iff `lam = sqrt(r / D)`.
9. Monotonicity of `sqrt`; at `c* = 2 sqrt(D r)` the double root `-c* / (2D) = -sqrt(r / D)`.

## Novelty and prior work

Everything above is classical. Sources: Turing (1952, Phil. Trans. R. Soc. B 237:37-72); Fisher (1937, Ann. Eugenics 7:355-369); Kolmogorov-Petrovsky-Piskunov (1937, Bull. Univ. Moscow A 1(6)); Aronson-Weinberger (1978, Adv. Math. 30:33-76) for the nonlinear spreading-speed theory; Murray, *Mathematical Biology I-II* (Springer 2002-2003; KPP in Vol. I Ch. 13, Turing in Vol. II Ch. 2) for textbook derivations. Novelty: **known**. The contribution is a kernel-checked re-derivation of the algebraic and linear-analysis steps. Search record (2026-12-06): grep of the pinned Mathlib tree for "turing instab", "Fisher-KPP", "reaction-diffusion" found nothing; a GitHub code search for Lean files on "Fisher-KPP" and "Turing instability" could not be completed (API rate limit), so earlier formalizations may exist.

## Verification

Lean module `formal/Formal/Biophysics/TuringFisher.lean`. Python (`solved/turing_fisher.py`, `tests/test_turing_fisher.py`) checks, independently of the closed forms: onset criterion against sympy real-root isolation of the determinant polynomial on a grid of 100+ rational systems; the diffused matrix eigenvalues via sympy; the PDE residual identity by symbolic differentiation; the minimum of `c(lam)` by sympy calculus; and exact rational comparison `c^2 >= 4 D r` against sympy root counting, plus interval enclosures with `mpmath.iv`.

## Scope and limitations

* Nothing is claimed about nonlinear Fisher-KPP fronts: existence of a front of `u_t = D u_xx + r u (1 - u)` for `c >= 2 sqrt(D r)`, nonexistence for smaller `c`, and selection of the minimal speed from compactly supported initial data are known theorems (KPP 1937, Aronson-Weinberger 1978) that are **not formalized or proved here**. Result 7 is the linear criterion only.
* Only real positive eigenvalues are certified in Result 5. That `tr J < 0`, `det M_q > 0` implies stability of both eigenvalues (including complex pairs) is standard but not formalized beyond Results 1 and 2.
* Pattern selection beyond the onset (nonlinear amplitudes, boundary conditions, domain size) is not treated.
