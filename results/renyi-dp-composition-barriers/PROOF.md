# Renyi divergence on finite spaces: composition, post-processing, order monotonicity, and the Gaussian mechanism

## Setting

- `p, q` are mass functions on finite types. Where a divergence is taken, `p >= 0`, `sum p = 1`
  and the reference law `q` has full support (`q > 0`); Result 4 allows the pushed-forward
  reference law to have zeros (Lean handles them). Absolutely continuous reference laws with
  zeros are otherwise not covered.
- For order `a > 1` (write `beta = a - 1`):
  `S_a(p||q) = sum_x p_x (p_x/q_x)^beta (= sum p_x^a q_x^(1-a))` and
  `D_a(p||q) = log S_a(p||q)/(a - 1)` (Mironov 2017, Def. 3). A mechanism is `(a, eps)`-RDP if
  `D_a(M(d) || M(d')) <= eps` for neighbouring `d, d'`.
- A Markov kernel `K` has `K x y >= 0` and `sum_y K x y = 1`; `(K p)_y = sum_x p_x K x y`.
- Gaussian: `phi_{m,v}` is Mathlib's density `gaussianPDFReal m v` (mean `m`, variance `v > 0`).
  The Gaussian divergence is defined by the same formula with the sum replaced by `integral dx`.
- Modelling: the Gaussian mechanism releases `f(d) + N(0, v)`; the sensitivity hypothesis
  `|f(d) - f(d')| <= Delta` is an assumption on `f`.

## Results

1. **Gaussian RDP** (Mironov 2017). For `a > 1`, `v != 0`, all `mu1, mu2`:
   `integral phi_{mu1,v}(x) (phi_{mu1,v}(x)/phi_{mu2,v}(x))^(a-1) dx = exp(a(a-1)(mu1-mu2)^2/(2v))`
   and hence `D_a(N(mu1,v) || N(mu2,v)) = a (mu1-mu2)^2/(2v)`.
   Lean: `Formal.Stats.RenyiDP.gaussian_rdp_exact`. Corollary: if `|mu1 - mu2| <= Delta` then
   `D_a <= a Delta^2/(2v)`, with equality when `|mu1 - mu2| = Delta` (the `=` case is the first
   statement). Lean: `Formal.Stats.RenyiDP.gaussian_mechanism_rdp_le`.
2. **Non-adaptive composition (tensorization)** (Mironov 2017 for independent
   mechanisms). `S_a` of a product law is the product of the `S_a`, so
   `D_a(p1 x p2 || q1 x q2) = D_a(p1||q1) + D_a(p2||q2)` and
   `D_a(p^n || q^n) = n D_a(p||q)`. Lean: `Formal.Stats.RenyiDP.renyiSum_prod`,
   `Formal.Stats.RenyiDP.renyiDiv_prod`, `Formal.Stats.RenyiDP.renyiSum_iid`,
   `Formal.Stats.RenyiDP.renyiDiv_iid`.
3. **Two-fold adaptive composition** (Mironov 2017). If `D_a(p1||q1) <= eps1` and
   `D_a(p2(x,.)||q2(x,.)) <= eps2` for every first output `x`, the joint laws
   `p1(x) p2(x,y)` and `q1(x) q2(x,y)` satisfy `D_a <= eps1 + eps2`. Lean:
   `Formal.Stats.RenyiDP.rdp_adaptive_composition` (via
   `Formal.Stats.RenyiDP.renyiSum_adaptive_le`). `T`-fold adaptive composition follows by induction
   (not formalized).
4. **Post-processing (data processing)** (Mironov 2017). For a Markov kernel `K`,
   `S_a(Kp||Kq) <= S_a(p||q)` and `D_a(Kp||Kq) <= D_a(p||q)`. Lean:
   `Formal.Stats.RenyiDP.rdp_postprocessing` (via `Formal.Stats.RenyiDP.renyiSum_postprocess_le`).
5. **Order monotonicity** (van Erven and Harremoes 2014, Thm 3, theorem number not re-verified). For `1 < a1 <= a2`,
   `D_{a1}(p||q) <= D_{a2}(p||q)`. Lean: `Formal.Stats.RenyiDP.rdp_order_monotone`.
6. **Arithmetic about the formulas** (not statements about divergences):
   - `a Delta^2/(2 sigma^2)` is positive and strictly decreasing in `sigma`
     (`Formal.Stats.RenyiDP.gaussian_rdp_formula_strictAnti`);
   - per-step bounds `eps_t <= eps0` give `sum_{t<T} eps_t <= T eps0`
     (`Formal.Stats.RenyiDP.rdp_budget_sum_le`);
   - for `B, L > 0`, `a > 1`: `a B + L/(a-1) >= B + 2 sqrt(B L)` with equality at
     `a = 1 + sqrt(L/B)` (`Formal.Stats.RenyiDP.conversion_bound_min`);
   - for `T, eps, sigma > 0`: `T a Delta^2/(2 sigma^2) <= eps <-> T a Delta^2/(2 eps) <= sigma^2`
     (`Formal.Stats.RenyiDP.noise_variance_floor_iff`).

## Proofs

1. Pointwise, with `m = a mu1 + (1-a) mu2` and `c = (2 pi v)^(-1/2)`:
   `phi_{mu1}/phi_{mu2} = exp(-((x-mu1)^2 - (x-mu2)^2)/(2v))`, so
   `phi_{mu1} (phi_{mu1}/phi_{mu2})^(a-1) = c exp(-(a(x-mu1)^2 + (1-a)(x-mu2)^2)/(2v))`. Completing
   the square, `a(x-mu1)^2 + (1-a)(x-mu2)^2 = (x-m)^2 + a(1-a)(mu1-mu2)^2`, so the integrand is
   `exp(a(a-1)(mu1-mu2)^2/(2v)) phi_{m,v}(x)`. The density integrates to 1 (Mathlib
   `integral_gaussianPDFReal_eq_one`), giving the integral; taking `log` and dividing by `a - 1`
   gives `a (mu1-mu2)^2/(2v)`. The corollary uses `(mu1-mu2)^2 <= Delta^2`.
2. `(p1 p2)(p1 p2/(q1 q2))^beta = [p1 (p1/q1)^beta][p2 (p2/q2)^beta]` (`(xy)^beta = x^beta y^beta` for
   `x, y >= 0`); sum over pairs factorizes. `S_a > 0` for pmfs with `q > 0`, so `log` of a product
   is the sum of logs. The `n`-fold case is induction using `Fin (n+1) -> A ~ A x (Fin n -> A)`.
3. The joint term factorizes as in 2, so `S(joint) = sum_x [p1 (p1/q1)^beta](x) S(p2(x)||q2(x))`.
   From `D_a(p2(x)||q2(x)) <= eps2` and `S > 0`: `S(p2(x)||q2(x)) <= exp(beta eps2)`; hence
   `S(joint) <= S(p1||q1) exp(beta eps2)`. Take logs and divide by `beta`.
4. Fix an output `y` with `Q = (Kq)_y > 0`. With weights `w_x = q_x K x y/Q` (sum 1) and
   `r_x = p_x/q_x`: `(Kp)_y/Q = sum w_x r_x`. Jensen for the convex `t |-> t^a` gives
   `(Kp)_y ((Kp)_y/Q)^beta = Q (sum w r)^a <= Q sum w r^a = sum_x K x y p_x (p_x/q_x)^beta`.
   If `Q = 0`, then `K x y = 0` for all `x` (as `q > 0`), so `(Kp)_y = 0` and the term vanishes.
   Summing over `y` and using `sum_y K x y = 1` gives `S(Kp||Kq) <= S(p||q)`. Monotonicity of `log`
   (with `S(Kp||Kq) > 0`) gives the divergence statement.
5. Let `b_i = a_i - 1`, `s = b2/b1 >= 1`, `r = p/q`. Jensen (power mean) under the weights `p`:
   `(sum p r^{b1})^s <= sum p (r^{b1})^s = sum p r^{b2}`, i.e. `S_{a1}^s <= S_{a2}`.
   Taking `log`: `s log S_{a1} <= log S_{a2}`; divide by `b2`.
6. Direct calculus. For the AM-GM statement:
   `a B + L/(a-1) - (B + 2 sqrt(BL)) = ((a-1)B - sqrt(BL))^2/((a-1)B) >= 0`.

## Novelty and prior work

Known. Results 1-4: Mironov, *Renyi Differential Privacy*, IEEE CSF 2017 (composition, post-processing and the Gaussian mechanism are treated there;
proposition numbers are deliberately not cited because they were not re-checked against the text). Result 5: van Erven and Harremoes, *Renyi Divergence and
Kullback-Leibler Divergence*, IEEE Trans. Inf. Theory 60 (2014). The proofs here (Jensen for data
processing, product factorization) are the standard ones. Literature check (2026-12-06): titles
verified (Crossref for both DOIs, arXiv 1702.07476 and 1206.2459). A grep of the pinned Mathlib
found no Renyi divergence; the repository's `Formal.Stats.Divergence` provides `iidLaw` (reused) and
KL, not Renyi. No GitHub tracker search was performed, so the search may be incomplete. No
novelty is claimed. The earlier version of this entry assumed composition and post-processing and
never connected `a Delta^2/(2 sigma^2)` to a divergence; those gaps are what Results 1-4 fill.

## Verification

- Lean: `formal/Formal/Stats/RenyiDP.lean` (imports `Formal.Stats.Divergence` for `iidLaw`;
  kernel-checked, standard axioms only).
- Python (`tests/test_renyi_dp.py`): exact `Fraction` Renyi sums `sum p^a/q^(a-1)` for integer
  orders on random finite mechanisms: `a = 2` against `1 + chi^2` (independent formula);
  multiplicativity on products and on the enumerated i.i.d. law; the adaptive-composition inequality
  and the budget statement `D(joint) <= eps1 + eps2` by interval arithmetic; data processing on random
  kernels including kernels with dead outputs, identity and constant kernels, an exactly lossless and a
  strictly lossy merge; order monotonicity in the exact form `S_{a1}^(a2-1) <= S_{a2}^(a1-1)`; the
  Gaussian closed form against numerical quadrature of the integral (mpmath, labelled as a sanity
  check); grid check of the conversion minimum; validation cases.

## Scope and limitations

- Finite output spaces for Results 2-5; reference laws with full support (Results 2, 3, 5) or
  with zeros produced only by post-processing (Result 4). The orders are real `a > 1`; the exact
  Python oracle uses integer `a >= 2`.
- Adaptive composition is proved for two stages; `T`-fold adaptive composition by induction and
  mixtures of discrete and continuous stages are not formalized. Results 2-5 are finite-space
  statements and do not apply to the Gaussian mechanism; composition and post-processing of
  continuous (including Gaussian) laws are not formalized, and Result 1 is only the single-release
  divergence.
- The conversion `(a, eps)`-RDP `=>` `(eps + log(1/delta)/(a-1), delta)`-DP (Mironov 2017)
  is not formalized; Result 6 only optimizes the conversion expression.
- No claim about utility beyond the elementary variance-floor equivalence.
