# Online gradient descent regret bounds, strongly convex logarithmic regret, and a scalar AdaGrad lemma

## Setting

- `E` is a real inner product space; `x_t, g_t in E`, `f_t : E -> R` for rounds `t = 0, 1, ...`.
  The iterate is `x_{t+1} = x_t - eta_t g_t` (unprojected) or its metric projection onto a convex
  set `K` (projected). `u` is a fixed comparator (in `K` in the projected case).
- **Modelling hypotheses, stated explicitly in every result that uses them.**
  - (SG) subgradient inequality at the comparator: `f_t(x_t) + <g_t, u - x_t> <= f_t(u)`. It holds
    when `f_t` is convex and `g_t` is a subgradient of `f_t` at `x_t`; convexity is *not* assumed
    beyond this inequality.
  - (SC) `mu`-strong convexity in the same form:
    `f_t(x_t) + <g_t, u - x_t> + (mu/2) ||u - x_t||^2 <= f_t(u)`, `mu > 0`.
  - (ST) step contraction: `||x_{t+1} - u||^2 <= ||(x_t - eta_t g_t) - u||^2`. It is an equality for
    the unprojected step and follows from Result 2 for a projected step with `u in K`.
  - `G` bounds `||g_t||` and `D` bounds `||x_0 - u||` where stated.
- Regret over `T` rounds: `sum_{t<T} (f_t(x_t) - f_t(u))`.

## Results

1. **Linearized OGD regret** (Zinkevich 2003, proof of Thm 1, constant-step case). If `x_{t+1} = x_t - eta g_t`,
   `eta > 0`, then for every `T`:
   `sum_{t<T} <g_t, x_t - u> <= ||x_0 - u||^2/(2 eta) + (eta/2) sum_{t<T} ||g_t||^2`.
   Lean: `Formal.Stats.OnlineConvex.ogd_regret_telescope`.
2. **Projection step** (standard). If `K` is convex, `y in K` is the metric projection of `z`
   (`||z - y|| = inf_{w in K} ||z - w||`) and `u in K`, then `||y - u||^2 <= ||z - u||^2`; and for
   any (ST)-step the one-step inequality
   `<g, x - u> <= (||x - u||^2 - ||x' - u||^2)/(2 eta) + (eta/2)||g||^2` holds.
   Lean: `Formal.Stats.OnlineConvex.proj_step_contracts`, `Formal.Stats.OnlineConvex.ogd_step_inequality`.
3. **OGD loss regret** (Zinkevich 2003, proof of Thm 1, constant-step case). Under (SG) and (ST) with constant `eta > 0`,
   `sum_{t<T} (f_t(x_t) - f_t(u)) <= ||x_0 - u||^2/(2 eta) + (eta/2) sum_{t<T} ||g_t||^2`.
   For projected OGD (`K` convex, `u, x_t in K`, `x_{t+1}` the projection of `x_t - eta g_t`) the
   same bound holds. Lean: `Formal.Stats.OnlineConvex.ogd_convex_regret`,
   `Formal.Stats.OnlineConvex.projected_ogd_regret`.
4. **Step size and `D G sqrt(T)` regret.** For `D, G, T > 0`, the ceiling
   `B(eta) = D^2/(2 eta) + (eta/2) T G^2` satisfies `B(eta) >= D G sqrt(T)` with equality iff
   `eta = D/(G sqrt T)`. Under Result 3's hypotheses with `||x_0 - u|| <= D`, `||g_t|| <= G`,
   `T >= 1` and `eta = D/(G sqrt T)`, the regret is `<= D G sqrt T`. Lean:
   `Formal.Stats.OnlineConvex.ogd_opt_stepsize`, `Formal.Stats.OnlineConvex.ogd_regret_sqrtT`. (The
   minimization is of the *ceiling* `B`, not of the regret.)
5. **Strongly convex, logarithmic regret** (Hazan, Agarwal and Kale 2007, Thm 1, for plain OGD
   with `eta_t = 1/(mu (t+1))`). Under (SC) and (ST) with these steps,
   `sum_{t<T} (f_t(x_t) - f_t(u)) <= sum_{t<T} ||g_t||^2 / (2 mu (t+1))`; if `||g_t|| <= G`,
   this is `<= G^2 (1 + log T)/(2 mu)`. Lean: `Formal.Stats.OnlineConvex.ogd_strongly_convex_regret`,
   `Formal.Stats.OnlineConvex.ogd_strongly_convex_log_regret`.
6. **Scalar telescoping inequality used in the AdaGrad analysis** (cf. Duchi, Hazan and Singer
   2011, Lemma 4 in its scalar form). If `a_k >= 0`, `S_0 >= 0`, `S_{k+1} = S_k + a_k > 0` for
   `k < T`, then `sum_{k<T} a_k/sqrt(S_{k+1}) <= 2 (sqrt(S_T) - sqrt(S_0)) <= 2 sqrt(S_T)`.
   Lean: `Formal.Stats.OnlineConvex.sum_div_sqrt_cumsum_le`. This is not the AdaGrad regret
   theorem.

## Proofs

1. For `x' = x - eta g`: `||x' - u||^2 = ||x - u||^2 - 2 eta <g, x - u> + eta^2 ||g||^2`, so
   `<g, x - u> = (||x-u||^2 - ||x'-u||^2)/(2 eta) + (eta/2)||g||^2`. Sum over `t < T`; the first
   terms telescope to `(||x_0-u||^2 - ||x_T-u||^2)/(2 eta) <= ||x_0-u||^2/(2 eta)`.
2. Variational characterization of the projection (Mathlib
   `norm_eq_iInf_iff_real_inner_le_zero`): `<z - y, w - y> <= 0` for `w in K`. With
   `z - u = (z - y) + (y - u)`: `||z - u||^2 = ||z-y||^2 + 2<z-y, y-u> + ||y-u||^2 >= ||y-u||^2` since
   `<z-y, y-u> = -<z-y, u-y> >= 0`. The one-step inequality is the identity in Result 1 with
   `||x'-u||^2 <= ||(x - eta g) - u||^2`.
3. (SG) gives `f_t(x_t) - f_t(u) <= <g_t, x_t - u>`; apply the one-step inequality and telescope as
   in Result 1. The projected statement is Result 2 with `z = x_t - eta g_t`.
4. `B(eta) - D G sqrt T = (D - eta G sqrt T)^2/(2 eta) >= 0` (using `(sqrt T)^2 = T`), which
   vanishes iff `eta = D/(G sqrt T)`, and then `B = D G sqrt T`. Insert `||x_0-u|| <= D`,
   `sum ||g_t||^2 <= T G^2` into Result 3.
5. With `a_t = ||x_t - u||^2` and `eta_t = 1/(mu(t+1))`, the one-step inequality and (SC) give
   `f_t(x_t) - f_t(u) <= (mu(t+1)/2)(a_t - a_{t+1}) - (mu/2) a_t + ||g_t||^2/(2 mu (t+1))`. With
   `b_t = (mu t/2) a_t` the first two terms equal `b_t - b_{t+1}`. Summing, the sum of the
   `b`-terms is `b_0 - b_T = -b_T <= 0` (note `b_0 = 0`, so no division by `eta_0` occurs).
   Finally `sum_{t<T} 1/(t+1) = H_T <= 1 + log T` (Mathlib `harmonic_le_one_add_log`).
6. Let `s_k = sqrt(S_k)`. Then `a_k = (s_{k+1} - s_k)(s_{k+1} + s_k)` and `s_{k+1} + s_k <=
   2 s_{k+1}`, so `a_k/s_{k+1} <= 2 (s_{k+1} - s_k)`; sum and telescope.

## Novelty and prior work

Known. Result 1 and 3: Zinkevich, *Online Convex Programming and Generalized Infinitesimal Gradient
Ascent*, ICML 2003. Result 5: Hazan, Agarwal and Kale, *Logarithmic regret algorithms for online
convex optimization*, Machine Learning 69 (2007), Thm 1 (their step is `1/(H t)`, indexed from
`t = 1`; the Lean index is shifted to `t = 0`). Result 6: Duchi, Hazan and Singer, *Adaptive
Subgradient Methods for Online Learning and Stochastic Optimization*, JMLR 12 (2011) (who credit the scalar inequality to Auer and Gentile 2000 and also cite McMahan and Streeter
2010; Lemma 4 of DHS, applied per coordinate). Citation pinpoints (lemma numbers) were
not re-verified against the papers' text. Literature check (2026-12-06): titles and DOIs/URLs of the
three papers verified (Crossref, aaai.org PDF first page, jmlr.org page); the pinned Mathlib has no
online-learning regret development (grep for "regret" and "OGD"); no GitHub tracker search was
performed, so the search may be incomplete. No novelty is claimed.

## Verification

- Lean: `formal/Formal/Stats/OnlineConvex.lean` (kernel-checked, standard axioms only).
- Python (`tests/test_online_convex.py`): exact `Fraction` OGD runs (projection onto a box is exact
  clipping) on explicit rational quadratic losses `f_t(x) = (mu/2)||x - c_t||^2` in dimensions 1-3,
  checking the regret against every bound above for the best fixed comparator and random box
  comparators, the projection step contraction, the unprojected telescoping identity as an
  equality, the `D G sqrt T` bound with rational `eta` (`T` a perfect square), `H_T <= 1 + ln T`
  with `mpmath.iv`, the AdaGrad scalar lemma with interval arithmetic on random sequences, and the
  uniqueness of the step minimizing the ceiling on a grid. Slack and degenerate cases (zero
  gradients, constant losses) are included.

## Scope and limitations

- Full-information, deterministic gradients; no stochastic or bandit feedback. `E` real inner
  product space (not general Banach); the metric projection is Mathlib's, characterised through
  its variational inequality.
- The regret bounds are against a fixed comparator `u` supplied with (SG) or (SC); the supremum over
  `u in K` is obtained by applying the theorem to each `u` and is not a separate statement.
- The AdaGrad regret bound itself and the diagonal/full-matrix variants are not formalized.
- No lower bounds (that `sqrt T` or `log T` is unimprovable) are claimed.
