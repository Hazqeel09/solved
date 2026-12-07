# A computable certificate for approximate leave-one-out in L2-penalised multinomial logistic regression

**Status: proof draft; independent mathematical review pending; Lemmas 1-3 and Results 1-3 formalized in Lean 4 / Mathlib (see [FORMALIZATION.md](FORMALIZATION.md)).**
The theorems below are proved on paper in exact real arithmetic. The implementation in
`solved/certified_alo.py` computes every certificate quantity in interval arithmetic
(`mpmath.iv`), and the finite verification compares the resulting bounds with exact refits in
50-digit arithmetic. The finite verification is evidence about the implementation on the grid
below, not a proof of the theorems and not a statement about other problems.

## Setting

Fix `n, m, K >= 2`, matrices `A_j in R^{K x m}` (`j = 1..n`), labels `y_j in {1..K}`, and a
diagonal `Lam >= 0` (entries `>= 0`). Logits are `z_j(phi) = A_j phi`. The loss of sample `j` is
`l_j(z) = lse(z) - z_{y_j}` with `lse(z) = log sum_c exp(z_c)`, and

    F(phi) = sum_j l_j(A_j phi) + (1/2) phi' Lam phi.

Two instances are used.

* **Unpenalised zero-sum intercept** (the model of `multinomial_logistic_map_fit` in the arah
  project): `phi = (W, beta)`, `z_j = W' x_j + C beta` where `W` is `p x K` (coordinate `c p + a`
  for feature `a`, class `c`), `C` is any `K x (K-1)` matrix whose columns span `{v : sum v = 0}`,
  and `Lam = diag(lam I_{pK}, 0)`. Penalising only `W` and letting `b = C beta` range over the
  zero-sum subspace is the same model as the solver's, because at the optimum for `lam > 0` the
  columns of `W` sum to zero automatically (the gradient in `W` sums over classes to
  `lam sum_c W_{a,c} = 0`). Every quantity below that is a function of the logits is invariant
  under the choice of `C`.
* **All coordinates penalised** (`intercept = "none"`; a constant feature, if wanted, is a column of
  `x`): `phi = W`, `Lam = lam I`.

Let `phi_hat` be any point at which `H := Hess F(phi_hat)` is positive definite (an optimiser
output; it need not be exact). For a sample `i` write `G := F - l_i(A_i .)`, the leave-`i`-out
objective, and

* `pi_j = softmax(A_j phi_hat)`, `g_j = pi_j - e_{y_j}`, `S_j = diag(pi_j) - pi_j pi_j'`;
* `Gamma_j = A_j H^{-1} A_j'` (a `K x K` block of the hat matrix), and
  `q_j = max_{c<c'} ((e_c - e_c')' Gamma_j (e_c - e_c'))^{1/2}`;
* `eta_i = lambda_max(S_i Gamma_i)` (real, in `[0,infinity)`; the multinomial analogue of the
  leverage `h_ii`);
* `N := Hess G(phi_hat) = H - A_i' S_i A_i`;
* `range(w) = max_c w_c - min_c w_c` for `w in R^K`.

The **one-step (ALO) point** is `phi~ = phi_hat + d`, with `d = N^{-1} A_i' g_i` (one Newton step on
`G`), and the **ALO logits** are `z~_i = A_i phi~`. The **exact leave-one-out minimiser** is the
minimiser `phi*` of `G` when it exists; `z*_i = A_i phi*`.

## Results

1. **(Theorem 1; proved below; new in this form, see Novelty.)** Suppose `H` is positive definite
   and `eta_i < 1`. Let `g^ := grad G(phi~)` (computed exactly), `gamma := (g^' N^{-1} g^)^{1/2}`
   (the Newton decrement in the leave-`i`-out Hessian norm), `rho := max_{j != i} range(A_j d)`,
   `q := max_{j != i} q_j / sqrt(1 - eta_i)`, and assume `a := q gamma e^{rho} < 1`. Put
   `tau := -ln(1 - a)/q` (`tau := gamma e^{rho}` if `q = 0`) and `kappa := rho + q tau`. Then:
   * (i) `G` is strictly convex, has a unique minimiser `phi*`, and `||phi* - phi~||_N <= tau`.
   * (ii) With `c := A_i N^{-1} g^` and `M := A_i N^{-1} A_i'`,
     `||z*_i - (z~_i - c)||_2 <= r2 := sqrt(lambda_max(M)) (e^kappa - 1) gamma`
     (the second Newton step `z~_i - c` is accurate to `r2`), and therefore
     `||c|| - r2 <= ||z*_i - z~_i||_2 <= ||c|| + r2`.
   * (iii) (Loss.) Let `z2 = z~_i - c`, `g2 = softmax(z2) - e_{y_i}`,
     `L = min(1/2, max_c softmax(z2)_c e^{sqrt2 r2})`, `D0 = l_i(z2) - l_i(z~_i)`. Then
     `|l_i(z*_i) - l_i(z2)| <= ||g2|| r2 + L r2^2/2` and
     `|l_i(z*_i) - l_i(z~_i)| <= max(D0 + ||g2|| r2 + L r2^2/2, -D0 + ||g2|| r2)`.
2. **(Corollary; a-posteriori sharpness.)** If `r2 < ||c||` then
   `(||c|| + r2)/(||c|| - r2)` bounds the ratio of the certified logit bound `||c|| + r2` to the
   true error `||z*_i - z~_i||`. Every quantity in it is computable from the fit and the data.
   If `gamma = 0` then `phi~` is the exact minimiser.
3. **(Formulas; proved below.)** `z~_i = z_i + Gamma_i h` with `h = (I - S_i Gamma_i)^{-1} g_i`;
   `d = H^{-1} A_i' h`; `M = Gamma_i (I - S_i Gamma_i)^{-1}`. With `s = H^{-1} g^` and `a_v = A_i s`:
   `c = (I - Gamma_i S_i)^{-1} a_v` and `gamma^2 = g^' s + a_v' S_i (I - Gamma_i S_i)^{-1} a_v`.
   Hence after one factorisation of `H` the certificate for sample `i` costs one `O(n m K)` pass
   (the gradient `g^`) plus `K x K` algebra.
4. **(Finite verification; not a theorem.)** See Verification: 1258 certified (sample, fit)
   pairs in a 144-configuration edge-case grid, 0 violations against exact refits; median
   bound/true-error ratio 2.0 for the ALO logits (median 22 for the second step); the first draft
   of this certificate had a median ratio of about 120 on the same grid.
5. **(Implementation statement; evidence only.)** `certify` in `solved/certified_alo.py` returns
   enclosures: each reported bound is an upward-rounded float of an interval upper endpoint, and
   positive definiteness of `H` is proved by interval Cholesky. The code was tested, not
   verified; "enclosure" is a property of the algorithm, assuming `mpmath.iv` rounds outward.

Results 4 and 5 are not formalized; Lemmas 1-3 and Results 1-3 are (see [FORMALIZATION.md](FORMALIZATION.md)).

## Proofs

**Lemma 1 (softmax derivatives).** For `z in R^K`, `pi = softmax(z)` and `u, w in R^K`,
`D^2 lse(z)[u,u] = Var_pi(u) = u' S u` and `D^3 lse(z)[u,u,w] = E_pi[(u - ubar)^2 (w - wbar)]`
(`ubar = E_pi u`). Hence `|D^3 lse(z)[u,u,w]| <= range(w) Var_pi(u)`, `S <= diag(pi) <= (max_c pi_c) I`
and `S <= I/2` in the Loewner order.
*Proof.* `lse` is the cumulant generating function of the law `pi` on the coordinates, so the
second and third derivatives along a direction are the second and third central moments
(for two directions, the central cross-moments). Writing `D^3[u,u,w] = d/ds Var_{pi_s}(u)` with
`pi_s ∝ pi e^{s w}` gives `Cov(u^2, w) - 2 E[u] Cov(u, w) = E[(u-ubar)^2 (w-wbar)]`. Since `wbar` lies
in `[min w, max w]`, `|w_c - wbar| <= range(w)`. For `S <= diag(pi)`: `x'(diag(pi) - S)x = (pi'x)^2 >= 0`. For `S <= I/2`: `Var_pi(u) <= range(u)^2/4 <= ||u||_2^2/2`. ∎

**Lemma 2 (Hessian sandwich).** For `phi_0, u in R^m`, `w in R^m` and `s in [0,1]`,
`e^{-s r} D^2G(phi_0)[w,w] <= D^2G(phi_0 + s u)[w,w] <= e^{s r} D^2G(phi_0)[w,w]` with
`r = max_{j != i} range(A_j u)`.
*Proof.* `f(s) = D^2G(phi_0 + s u)[w,w] = sum_{j != i} Var_{pi_j(s)}(A_j w) + w' Lam w`. By Lemma 1
each variance term has `|d/ds| <= range(A_j u) Var <= r Var`, the penalty term is constant and
non-negative, so `|f'| <= r f`; Gronwall gives the claim. ∎

**Lemma 3 (the leave-`i`-out Hessian).** Assume `H > 0`. (a) `N >= (1 - eta_i) H`; so `eta_i < 1`
implies `N > 0`. (b) If `eta_i < 1` then `I - Gamma_i S_i` and `I - S_i Gamma_i` are invertible and
`N^{-1} = H^{-1} + H^{-1} A_i' S_i T A_i H^{-1}` with `T = (I - Gamma_i S_i)^{-1}`. (c) `N^{-1} A_i' =
H^{-1} A_i' (I - S_i Gamma_i)^{-1}` and `M = A_i N^{-1} A_i' = Gamma_i (I - S_i Gamma_i)^{-1}`
(symmetric, positive semidefinite). (d) For `j != i` and `u in R^m`,
`range(A_j u) <= q_j (1 - eta_i)^{-1/2} ||u||_N`.
*Proof.* (a) For `v` put `u = H^{1/2} v`. Then `v' A' S A v = ||S^{1/2} A H^{-1/2} u||^2 <=
lambda_max(S^{1/2} Gamma S^{1/2}) ||u||^2`, and the nonzero spectrum of `S^{1/2} Gamma S^{1/2}` is that of
`Gamma S` (spectra of `XY` and `YX` agree off zero), so `= eta_i ||v||_H^2`. (b) The eigenvalues of
`Gamma S` are real and in `[0, eta_i]`, so `I - Gamma S` is invertible; same for `S Gamma`. Multiply out
`(H - A'SA)(H^{-1} + H^{-1}A'STAH^{-1}) = I + A'S[T - I - Gamma S T] A H^{-1}` and note
`T - Gamma S T = (I - Gamma S) T = I`. (c) `I + S T Gamma = (I - S Gamma)^{-1}` (push-through),
so `N^{-1}A' = H^{-1}A'(I + S T Gamma)`; multiply by `A` on the left. (d) For a pair `c, c'`,
`|(e_c - e_c')' A_j u| <= ((e_c - e_c')' A_j N^{-1} A_j' (e_c - e_c'))^{1/2} ||u||_N` by Cauchy-Schwarz
in the `N` geometry, and `N^{-1} <= H^{-1}/(1 - eta_i)` by (a). ∎

**Proof of Result 3.** From Lemma 3: `N^{-1} A_i' g_i = H^{-1} A_i' (I - S_i Gamma_i)^{-1} g_i`, so
`d = H^{-1} A_i' h` and `z~_i = z_i + A_i d = z_i + Gamma_i h`. With `M = Gamma_i (I - S_i Gamma_i)^{-1}`
from (c). `g^' N^{-1} g^` and `A_i N^{-1} g^` follow by inserting (b), using `A_i H^{-1} A_i' = Gamma_i`
and `Gamma_i S_i T + I = T`. ∎

**Proof of Theorem 1.** *(i) Strict convexity.* For any `phi`, Lemma 2 with `phi_0 = phi_hat`,
`u = phi - phi_hat` gives `D^2G(phi) >= e^{-r(u)} N > 0`, so `G` is strictly convex with positive
definite Hessian everywhere; a minimiser, if it exists, is unique.
*Existence and localisation.* Fix a unit vector `e` in the `N` norm and let `psi(t) = G(phi~ + t e)`.
Then `psi'(0) = g^' e >= -gamma` (Cauchy-Schwarz in the `N^{-1}`/`N` pairing). For `t >= 0`,
`phi~ + t e = phi_hat + (d + t e)`; by Lemma 2 with `u = d + t e` and Lemma 3(d),
`psi''(t) >= e^{-r(u)} >= e^{-rho - q t}` because `range(A_j(d+te)) <= range(A_j d) + t range(A_j e)`.
Integrating, `psi'(t) >= -gamma + e^{-rho} (1 - e^{-q t})/q`. For `t' > tau` we have
`1 - e^{-q t'} > a = q gamma e^{rho}`, so `psi'(t') > 0`; by convexity `psi(t) > psi(t')` for every
`t > t'`. Therefore every point outside the `N`-ball of radius `t'` about `phi~` has a larger value of `G`
than some point of that ball; the continuous `G` attains its minimum on the compact ball, and that
point is the global minimiser. Letting `t' downarrow tau` and using uniqueness gives
`||phi* - phi~||_N <= tau`.

*(ii) Second step.* Let `u = phi* - phi~`. Then `0 = grad G(phi*) = g^ + Hbar u` with
`Hbar = int_0^1 D^2G(phi~ + s u) ds`. By Lemma 2 (applied at `phi_hat` with direction `d + s u`,
`range(A_j (d + s u)) <= rho + q tau = kappa` by Lemma 3(d)) the matrix `T0 := N^{-1/2} Hbar N^{-1/2}` is symmetric with
spectrum in `[e^{-kappa}, e^{kappa}]`. Then `u = -N^{-1/2} T0^{-1} N^{-1/2} g^`. Put `B = A_i N^{-1/2}` and
`h = N^{-1/2} g^` (so `||h|| = gamma`, `B h = c`, `B B' = M`). Then `A_i u + c = B (I - T0^{-1}) h`, whose
norm is at most `sqrt(lambda_max(M)) (e^kappa - 1) gamma`, since `||I - T0^{-1}|| <= max(e^kappa - 1, 1 - e^{-kappa}) = e^kappa - 1`.
As `z*_i - z~_i = A_i u`, this is (ii); the two-sided bound on `||z*_i - z~_i||` is the triangle inequality.

*(iii) Loss.* `l_i` is convex with gradient `g2 = softmax(z2) - e_{y_i}` at `z2` and Hessian `S(z) <= (max_c softmax(z)_c) I`
(Lemma 1). For `delta` with `||delta|| <= r2`, `softmax(z2 + delta)_c <= softmax(z2)_c e^{range(delta)}` (the normaliser is
at least `e^{min delta}`) and `range(delta) <= sqrt2 ||delta||`, so the Hessian along the segment is at most `L I`. Taylor
with remainder gives `l_i(z2 + delta) - l_i(z2) <= g2' delta + L ||delta||^2/2`, and convexity gives `>= g2' delta`;
`|g2' delta| <= ||g2|| r2`. Since `z*_i` lies within `r2` of `z2` by (ii), the first inequality of (iii) follows, and the second by
adding `D0` and taking the larger of the two signed bounds. ∎

**Proof of Result 2.** Immediate from (ii): `||z*-z~|| >= ||c|| - r2`. If `gamma = 0`, `g^ = 0` and `phi~` minimises `G`. ∎

**Remark (weights, offsets).** If sample `j` carries a weight `v_j >= 0` (objective `sum v_j l_j`), replace `S_j, g_j` by
`v_j S_j, v_j g_j` throughout; Lemmas 1-3 hold verbatim (they only use `Var` terms with non-negative coefficients). A fixed
per-sample offset `o_j` added to the logits changes nothing. The arah implementation covers both.

**Where the first draft lost its factors (measured, not proved).** The first draft of this certificate bounded `g^` by a
Taylor remainder `nu psi(omega)` with `omega = q nu` instead of evaluating it, took the worst-case `q nu` for the range
of every other sample's logit move instead of the actual `rho`, integrated the curvature bound to a quadratic (which makes the
localisation radius twice the decrement), and used `sqrt(lambda_max(M)) tau` for every direction instead of the actual
direction `c`. On `n = 40..60`, `p = 3`, `K = 3`, `lam in {0.2, 1, 3}` problems the median ratio of the first draft's
`gamma` to the exact decrement was 11 to 12.5, of its `q nu` to the measured `rho` 1.7 to 1.9, and of its `tau` to the
new `tau` 32 to 37; the remaining factor is the direction.

## Verification

Reproduce: `python -m checks.certified_alo` (stored in `checks/expected/certified-alo.json`; four fixed
instances, `K = 2, 3, 4`, one with `p > n`), `python -m pytest tests/test_certified_alo.py -q`.

*Oracle.* `fit_map` (damped Newton in `mpmath`, 40 to 50 digits, gradient tolerance `1e-30` to `1e-40`, independent
of the certificate code) computes the full fit and every exact leave-one-out refit.

*Grid (a one-off run, not stored in the repository).* Model variants `intercept = "zero_sum"` and `"none"`;
`(n, p, K) in {(8,3,2), (9,3,3), (10,2,4), (6,9,3), (5,8,2), (12,4,3)}` (two have `p > n`);
`lam in {10, 0.1, 0.001}`; data: Gaussian, one sample scaled by 8 (high leverage), linearly separable, a class with a single
sample. Each configuration is certified from (a) the exact fit rounded to float64 and (b) the fit perturbed by `N(0, 1) * 10^{-4}` in each
coordinate (inexact fit, `g_hat != 0`). Of 2400 (sample, fit) records, 1258 were certified, 1084 failed `a < 1`
and 58 had a Hessian whose positive definiteness the interval Cholesky could not prove. **Violations among the 1258
certified records: 0** (all four bounds: ALO-1 logits and loss, ALO-2 logits and loss, each compared with the exact refit;
no certified record lacked a leave-one-out minimiser). In 12 certified records the true ALO-1 error was below `10^{-12}`
(below the oracle resolution; they are counted for violations, excluded from the ratios).

Tightness = bound / true error, over the 1246 ALO-1 records with error above `10^{-12}`:

| quantity | min | 10% | 25% | median | 75% | 90% | max |
|---|---|---|---|---|---|---|---|
| ALO-1 logit bound | 1.00 | 1.19 | 1.43 | 2.02 | 5.58 | 27 | 1.3e4 |
| ALO-1 loss bound | 1.00 | 1.25 | 1.50 | 2.22 | 7.46 | 109 | 5.9e6 |
| ALO-2 logit bound | 1.97 | 7.3 | 12 | 22 | 53 | 191 | 6.6e4 |
| ALO-2 loss bound | 2.09 | 9.1 | 14 | 27 | 72 | 442 | 1.7e7 |

48.6% of ALO-1 logit bounds are within a factor 2 of the true error, 73.4% within 5 and 82.9% within 10. The first draft on
the same grid had a median logit ratio of 120 (minimum 3.9) and a median loss ratio of 266 (minimum 6.1). The grid is dominated by
`n <= 12` problems with very high leverage, where the certified fraction is also low.

*Moderate regime* (Gaussian features, labels uniform, 40-digit oracle; `n`, `p`, `K`, `lam`; certified count;
ALO-1 logit ratio quartiles; violations): `pen`: 40,3,2,1: 40/40, 1.8 / 2.0 / 2.9, 0; 40,3,3,1: 40/40, 2.0 / 2.5 / 3.1, 0; 60,3,3,3: 60/60,
1.4 / 1.6 / 2.0, 0; 40,3,3,0.2: 39/40, 3.4 / 4.2 / 7.6, 0; 60,6,3,1: 60/60, 2.4 / 3.3 / 4.9, 0; 80,5,4,2: 80/80, 1.7 / 2.1 / 2.6, 0;
30,10,3,1: 21/30, 8.6 / 15 / 26, 0 (`pen` = all coordinates penalised). Unpenalised zero-sum intercept: 40,3,2,1: 40/40, 1.6 / 2.2 / 3.6, 0;
40,3,3,1: 2.0 / 2.5 / 3.1; 60,3,3,3: 1.4 / 1.6 / 2.0; 40,3,3,0.2: 40/40, 3.3 / 4.5 / 11, 0; 60,6,3,1: 2.5 / 3.2 / 4.6, 0; 80,5,4,2: 80/80, 1.9 / 2.1 / 2.9, 0; 30,10,3,1: 17/30, 1.8 / 3.9 / 10, 0.
ALO-2 medians in the same runs were 15 to 55.
So the target "within a small factor" is met for ALO-1 when leverage is moderate, and is not met for high leverage or `p` close to `n`.

*Cost.* One dense Hessian and inverse (`O(n m^2 K + m^3)`) plus `O(n m K + m^2)` per sample for the gradient `g^` and the solve with
`H^{-1}`: `O(n^2 p K + n m^2)`. Exact refits cost `n` times (Newton iterations) times a Hessian assembly and factorisation. The saving
is a factor of order `min(m, pK)` times the iteration count; it is not an asymptotic saving in `n`.

*Float64 reference.* The arah project's float64 implementation (not part of this repository) was checked on 60 random problems
(`n` 6 to 25, `p` 1 to 7, `K` 2 to 4, `lam in {10, 1, 0.1, 0.001}`, separable and scaled features) against the 32-digit oracle: 941 samples, 618
certified, 0 violations, logit ratio quartiles 1.6 / 2.8 / 11.

## Novelty and prior work

Search date 2026-12-07 (arXiv abstract and full-text reading of the papers below; recorded sources in the catalogue). The relevant
theorem statements were read in the full text unless marked otherwise; extracted equations were partly garbled, so constants are
quoted as best read.

*Approximate leave-one-out and its error.*
* Rahnama Rad and Maleki (JRSSB 2020, arXiv 1801.10243), Thm 3: for Gaussian design in the proportional regime, with high probability
  `max_i |x_i' beta_{/i} - x_i' beta - (l'_i/l''_i) H_ii/(1 - H_ii)| <= C/sqrt(p)`. Asymptotic, random design, scalar linear predictor. Rahnama Rad, Zhou and Maleki (arXiv 2003.01770):
  `E(LO - Err)^2 <= C/n`; no certificate.
* Wilson, Kasy and Mackey (AISTATS 2020, arXiv 2003.00617), Theorem 2 and Appendix B Thm 14: deterministic and non-asymptotic; per-sample
  `||beta~_{-i} - beta_{-i}||_2 <= kappa ||beta_{-i} - beta||_2^2`, giving about `c^2 ||grad l_i||^2/(c_m^2 n^2)`; needs the strong-convexity constant `c_m`, the gradient
  growth and the Hessian-Lipschitz constant. Not a-posteriori in the strict sense; no softmax, self-concordance or decrement.
* Giordano et al. (AISTATS 2019, arXiv 1806.00550), Thm 1 and Cor 1: for the infinitesimal jackknife, `||theta_IJ - theta||_2 <= 2 C_op C_IJ delta^2` under a Lipschitz Hessian and a bound `C_op` on `H^{-1}`;
  constants computable in principle from the data; worst-case over a weight set.
* Luo, Ren and Barber (ICML 2023, arXiv 2303.02732), Thm 1: for gradient descent iterates, `||theta~_{-i} - theta_{-i}|| <= 4 gamma eta_i^2/(lambda_0 (2 lambda_0 - gamma)^2 n^2)`; needs `lambda_0`, `gamma`, `eta_i`.
* Koh, Ang, Teo and Liang (NeurIPS 2019, arXiv 1905.13289), Prop 1: group Newton error `<= n ||w||_1^2 C_f C_H C_l^2/(sigma_min + lambda)^3`; needs Lipschitz constants.
* Stephenson and Broderick (AISTATS 2020, arXiv 1905.13657): L1; random design, high-probability support recovery; their extension of Giordano's Cor 1 has constants that "depend on D in an unknown way".
* Auddy, Zou, Rahnama Rad and Maleki (AISTATS 2024, arXiv 2310.17629), Thm 3.2: L1, with high probability, random design, active-set stability. Bellec, arXiv 2501.02624 (abstract only): ALO consistency under Gaussian covariates; Lin et al., arXiv 2610.27502 (abstract only): `O(log^{3/2}(en)/sqrt n)` for block-sparse penalties. Bellec arXiv 2008.11840 estimates the out-of-sample risk; it does not bound ALO against exact leave-one-out.
* Guo, Goldstein, Hannun and van der Maaten (ICML 2020, arXiv 1911.03030), Thm 1 and Cor 1: for L2 logistic regression after a one-step Newton removal,
  `||grad L(w^-; D')||_2 <= gamma (n-1) ||H^{-1} Delta||^2 <= 4 gamma C^2/(lambda^2 (n-1))`, with a data-computable form (Cor 1) that still needs the Lipschitz constant `gamma` of `l''`. It is a gradient-residual bound, not a parameter bound; a parameter bound would need strong convexity (not stated there).
* Not read in detail: Obuchi and Kabashima (JMLR 2018, arXiv 1711.05420; multinomial L1 ALO, heuristic as far as the abstract shows); Rubinstein and Hopkins (arXiv 2506.06656, abstract only); Zou et al. (arXiv 2505.07640) and arXiv 2601.06967 on certified removal; Stephenson and Broderick "low-rank data" (arXiv 2008.10547).

*Self-concordance.* Bach (EJS 2010, arXiv 0910.4627), Section 2: `|g'''(t)| <= R ||v||_2 g''(t)` for logistic regression; Hessian sandwich `e^{-R||v||} F''(w) <= F''(w+v) <= e^{R||v||} F''(w)`; Prop 2: if the Newton
decrement `nu(F,w) <= lambda_min^{1/2}/(2R)` then the minimiser exists and `(w-w*)' F''(w) (w-w*) <= 16 nu^2`. Marteau-Ferey, Ostrovskii, Bach and Rudi (COLT 2019, arXiv 1902.03046), Assumption 2 and Example 2: generalised
self-concordance `D^3 l[k,h,h] <= sup_{g in phi(z)} |k.g| D^2 l[h,h]`, stated for softmax regression with `phi(z) = {2 Phi(x,y')}` (constant 2 sup |k.Phi|). Sun and Tran-Dinh (Math. Programming, arXiv 1703.04599): definitions `(M, nu)`, logistic loss is `(1,2)`; I found no statement for softmax there.

**What is known.** One Newton step as an estimate of leave-one-out (Rahnama Rad and Maleki; Wilson, Kasy and Mackey); deterministic per-sample error bounds of order `1/n^2` with problem constants (Wilson et al., Giordano et al., Luo et al.);
the Newton-decrement distance-to-minimiser theorem for self-concordant functions (Bach; Boyd and Vandenberghe); softmax as a generalised self-concordant loss (Marteau-Ferey et al.); a gradient residual after a Newton removal (Guo et al.). Lemma 1(a) is the
third-cumulant inequality behind Marteau-Ferey et al.'s Example 2; it is sharper than their constant (`range(w) <= 2 max_c |w_c|`) and I use the exact `range`, which is invariant to adding a constant to the logits.

**What I did not find, and claim as new in this form (a literature gap, not a proof of priority).** A per-sample certificate for ALO versus exact leave-one-out for softmax regression that (1) evaluates the exact gradient of the leave-`i`-out
objective at the ALO point, (2) measures it in the leave-`i`-out Hessian norm obtained by a rank-`K` downdate of one factorisation, (3) converts it to a bound with the generalised self-concordance sandwich using the actual `range` of the other samples'
logit moves, with no Lipschitz or strong-convexity constant, and (4) states the a-posteriori sharpness `(||c|| + r2)/(||c|| - r2)` and the second-step bound. The mathematical validity of the theorem does not depend on this. The search was not exhaustive (Google Scholar and Semantic Scholar citation lists were not consulted; the 2026 arXiv items were read at abstract level), so a prior statement may exist.

## Scope and limitations

* Proved in exact arithmetic for weights `v_j >= 0`, diagonal `Lam >= 0`, and the two model instances; the proof needs `H > 0` at `phi_hat` and `eta_i < 1` and the condition `a < 1`; otherwise nothing is certified (the implementation returns "uncertified" with a reason, never a number).
  Examples of uncertified cases: a class that occurs once with an unpenalised intercept (the leave-out problem has no minimiser); very high leverage; `lam` small.
* The bound for ALO-2 is 15 to 55 times the true error in the experiments; it is second-order but not sharp. The bound for the loss uses a second-order Taylor bound, not the exact maximum of the convex loss over the logit ball
  (a K-dimensional convex maximisation that was not solved); the gap to that maximum is `O(r2^2)`.
* `q` uses `q_j/sqrt(1 - eta_i)` rather than the exact `A_j N^{-1} A_j'` blocks; a per-sample refinement of `kappa` (maximum over `j` of `rho_j + q_j tau`, instead of the sum of the two maxima) changed `kappa` by about 0.2% (median) on three moderate problems, so little is lost there.
* Interval arithmetic assumes `mpmath.iv` implements outward rounding; the eigenvalue bounds use Gershgorin discs in an approximate eigenbasis (rigorous) with an infinity-norm fallback. The float64 arah implementation is not outward-rounded; it inflates bounds by a conditioning margin and is therefore a heuristic in floating point.
* The finite verification covers `n <= 12` in the edge grid and `n <= 80` in the moderate runs; it does not cover `p >> n` at scale, mean-reduced or weighted objectives in the interval code, or non-Gaussian designs.
* The data model is the one of `multinomial_logistic_map_fit`; no claim is made for other penalties (L1, elastic net) or losses.

## Disclosure

Drafted with AI assistance (Claude). The theorems, proofs, code and finite checks were written and run by the assistant; the literature
reading was done by a delegated assistant agent from extracted PDF text. No independent human or tool review of the proofs has taken place.
