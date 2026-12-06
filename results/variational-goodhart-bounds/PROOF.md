# Finite-space KL, chi-squared and Gibbs bounds for proxy over-optimization (Goodhart)

## Setting

All objects live on a finite set `X` with a base law `P0` with `P0(x) > 0` and `sum P0 = 1`
(strict positivity of `P0` is assumed in every Lean theorem below except where the Lean statement
requires only the hypotheses listed in FORMALIZATION.md). `Q` is any probability vector on `X`.

- `E_Q[f] = sum Q f`, `Var`, `Cov` are the finite-space moments under the stated law.
- `KL(Q||P0) = sum Q ln(Q/P0)`; `chi2(Q||P0) = sum P0 (Q/P0 - 1)^2`;
  `D_r(Q||P0) = (1/(r-1)) ln sum P0 (Q/P0)^r` for `r > 1`; `ESS_rel = (sum Q^2/P0)^(-1)`.
- `Lambda_g(b) = ln sum P0 e^{b g}` and the Gibbs tilt `P_b = P0 e^{b g - Lambda_g(b)}`.
- `eps = g - u` is the proxy error (modelling vocabulary only; no claim depends on the
  interpretation of `g` and `u`).

Nothing here is a statement about reinforcement learning, language models or any application.
Those are motivation only.

## Results

1. **Gibbs variational identity (Donsker and Varadhan 1975; Gibbs variational principle).**
   For `b > 0` (for `b < 0` the inequality reverses): `E_Q[g] - KL(Q||P0)/b = Lambda_g(b)/b - KL(Q||P_b)/b <= Lambda_g(b)/b`, with
   equality iff `Q = P_b`; hence `E_Q[g] <= (Lambda_g(b) + KL(Q||P0))/b`.
   Lean: `gibbs_variational_identity`, `donsker_varadhan_bound`.
2. **Tilting-curve derivatives (standard exponential-family identities).** For all real `b`
   and observable `u`: `Lambda_g' = E_{P_b}[g]`, `d/db E_{P_b}[u] = Cov_{P_b}(u,g)`,
   `d/db E_{P_b}[g] = Var_{P_b}(g)`, `d/db KL(P_b||P0) = b Var_{P_b}(g)`.
   Lean: `gibbs_fluctuation_dissipation`.
3. **Bounded error (data processing for the Bernoulli image; Pinsker 1964; not Sanov's theorem).** If `a <= eps <= b`,
   `a < b`, `a < E_P0[eps] < b`: `binKL((E_Q eps - a)/(b-a) || (E_P0 eps - a)/(b-a)) <= KL(Q||P0)`
   and `|E_Q eps - E_P0 eps| <= (b-a) sqrt(KL/2)`.
   Lean: `bounded_error_kl_bound`.
4. **Sub-Gaussian error (transportation / Donsker-Varadhan argument; see Boucheron, Lugosi,
   Massart 2013, Concentration Inequalities, Ch. 4).** If the centred CGFs of `+-eps` are
   `<= sigma^2 l^2/2` for all `l > 0`, then `|E_Q eps - E_P0 eps| <= sigma sqrt(2 KL)`.
   Lean: `subgaussian_goodhart_gap`.
5. **Divergence chain.** `0 <= KL <= D_2 = ln(1+chi2) <= chi2`.
   Lean: `kl_le_renyi2_le_chi2`.
6. **chi-squared / Kish-ESS bound (Cauchy-Schwarz).** `|E_Q eps - E_P0 eps| <=
   sqrt(Var_P0 eps) sqrt(chi2(Q||P0))` and `chi2 = 1/ESS_rel - 1`; the centred error
   `eps*(x) = Q(x)/P0(x) - 1` has mean 0, variance `chi2`, and attains equality.
   Lean: `chi2_ess_goodhart_rescue`.
7. **Holder / Renyi bound.** For `1/r + 1/s = 1`, `r,s > 1`:
   `|E_Q eps| <= (E_P0 |eps|^s)^(1/s) exp(D_r(Q||P0)/s)`. Lean: `renyi_lq_goodhart_rescue`.
8. **Two-point KL-versus-variance separation** (elementary construction; see "Relation to
   Kwa et al."). For every `B, sigma, M > 0` there are `p, q` on `Bool` and `eps` with
   `E_p eps = 0`, `Var_p eps = sigma^2`, `KL(q||p) <= B`, `E_q eps >= M`, and
   `E_q eps = sigma sqrt(chi2(q||p))`. Lean: `kl_two_point_variance_separation`.
9. **Phase transition along the tilting curve (elementary analysis, finite space).** Assume
   `Cov_P0(u,g) > 0` and `E_P0[u | g = g_max] < E_P0[u]`. Then `E_{P_b}[u] -> E_P0[u | g = g_max]`
   as `b -> infinity`; there is `b_coll > 0` with `E_{P_b}[u] < E_P0[u]` for all `b >= b_coll`;
   and there is `b* > 0` maximising `E_{P_b}[u]` over `b >= 0`, with `E_{P_b*}[u] > E_P0[u]` and
   `Cov_{P_b*}(u,g) = 0`. (The Lean statement gives `b*` as a global maximiser over `[0, inf)`;
   that `b* < b_coll` follows because `E_{P_b}[u] < E_P0[u] < E_{P_b*}[u]` for `b >= b_coll`.)
   Lean: `goodhart_phase_transition`.
10. **Several proxies.** For arbitrary real weights `w`, `eps_w = sum w_k eps_k`:
    `Var_P0(eps_w) = sum_{j,k} w_j w_k Cov(eps_j, eps_k)` and
    `|E_Q eps_w - E_P0 eps_w| <= sqrt(Var_P0 eps_w) sqrt(chi2)`. Lean: `consensus_goodhart_bound`.
11. **Equicorrelated proxies.** If `Var eps_k = sigma^2`, `Cov(eps_j,eps_k) = rho sigma^2`
    (`j != k`), `sum w = 1`: `V = sigma^2 (rho + (1-rho) sum w^2)`; for `rho <= 1`,
    `V >= sigma^2 (rho + (1-rho)/K)`; for `0 <= rho <= 1`, `V >= rho sigma^2`. For `rho < 1`,
    `sigma != 0` (and `K >= 1`): `V = sigma^2(rho + (1-rho)/K)` iff `w_k = 1/K` for all `k`. All of
    Result 11 requires `sum w = 1` (with `w = 0` the variance is 0, not `>= rho sigma^2`).
    Lean: `equicorrelated_consensus_floor`, `equicorrelated_uniform_unique` (new in this revision).
12. **alpha-bounded tilts (CVaR; Rockafellar and Uryasev 2000).** If `0 < a` and `Q <= P0/a`:
    `KL <= ln(1/a)`, `chi2 <= 1/a - 1`; for every event `E` with `P0(E) = a` the conditional law
    `Q_E` satisfies `Q_E <= P0/a` and attains both bounds with equality. Under the extra
    hypotheses: `|E_Q eps - E_P0 eps| <= sqrt(Var eps) sqrt(1/a - 1)`, and for sub-Gaussian `eps`
    `<= sigma sqrt(2 ln(1/a))`, and `E_Q[L] <= (Lambda_L(b) + ln(1/a))/b` for `b > 0` only.
    Lean: `cvar_top_alpha_div_bounds`, `cvar_goodhart_and_chernoff`.

## Proofs

1. Expanding `KL(Q||P_b) = KL(Q||P0) - b E_Q[g] + Lambda_g(b)` and using `KL(Q||P_b) >= 0`
   (Gibbs' inequality) gives the identity and inequality; equality iff `Q = P_b` is the
   equality case of Gibbs' inequality.
2. Differentiate the finite sums `sum P0 e^{bg}` and `sum P0 u e^{bg}`; the quotient rule gives
   the covariance and variance; `KL(P_b||P0) = b E_{P_b}[g] - Lambda_g(b)` gives the last.
3. Apply the finite data-processing inequality to `phi = (eps-a)/(b-a) in [0,1]`; then binary
   Pinsker `2(x-y)^2 <= binKL(x||y)`.
4. Donsker-Varadhan with `lambda eps` and the sub-Gaussian bound gives
   `l (E_Q eps - mu) <= sigma^2 l^2/2 + KL`; optimise `l = sqrt(2KL)/sigma` (separate cases
   `sigma = 0`, `KL = 0`); repeat for `-eps`.
5. `ln t <= t - 1` applied to `(Q/P0)/sum(Q^2/P0)` gives `KL <= D_2`; `D_2 = ln(1+chi2)` is the
   definition together with `sum Q^2/P0 = 1 + chi2`; `ln(1+x) <= x`.
6. `E_Q eps - E_P0 eps = sum (sqrt P0 (eps - mu))(sqrt P0 (Q/P0 - 1))`; Cauchy-Schwarz.
   For `eps*`: the sum equals `sum P0 (Q/P0-1)^2 = chi2 = sqrt(chi2) sqrt(chi2)`.
7. Holder for `(P0^{1/r} Q/P0)(P0^{1/s}|eps|)`, then identify the first factor with
   `exp(D_r/s)`.
8. Take `T = max(4, 2B, 64M/(sigma B) + 4, 8/B)`, `p1 = e^{-T}`, `q1 = B/(2T)`, `p = Bern(p1)`,
   `q = Bern(q1)`, `eps = (sigma sqrt((1-p1)/p1), -sigma sqrt(p1/(1-p1)))`. Then `E_p eps = 0`,
   `Var_p eps = sigma^2`, `KL <= q1 T = B/2`, and `e^{T/2} >= T^2/8` yields `E_q eps >= M`. The
   formula `E_q eps = sigma sqrt(chi2)` is a computation.
9. Factor `e^{b g_max}`: non-maximal weights vanish, giving the limit and `b_coll`.
   `d/db E_{P_b}[u] |_0 = Cov_P0(u,g) > 0` gives some `b1` with `E_{P_b1}[u] > E_P0[u]`; the
   continuous function on a compact interval attains a maximum, interior because both endpoints
   are strictly worse, and Fermat's rule gives `Cov = 0` (Result 2).
10. Expand the variance of a linear combination and apply Result 6.
11. `Cov(eps_j,eps_k) = rho sigma^2 + [j=k](1-rho)sigma^2`, so `V` is as stated; `sum w^2 >= 1/K`
    and `sum w^2 >= 0`. For uniqueness: `sum (w_k - 1/K)^2 = sum w^2 - 1/K`, which vanishes iff
    `w = 1/K`, and `(1-rho) sigma^2 > 0`.
12. `Q <= P0/a` gives `ln(Q/P0) <= ln(1/a)` pointwise and `Q^2/P0 <= Q/a`; on `Q_E`, `KL =
    ln(1/a)` and `chi2 = sum_E P0/a^2 - 1 = 1/a - 1` by direct evaluation. The rest follows from
    Results 6, 4 and 1.

## Novelty and prior work

Status: **mixed**, with almost everything known.
- Known, with where each appears: Results 1-2 (Donsker and Varadhan 1975; the Gibbs variational
  principle and exponential-family cumulant identities, Brown 1986, Fundamentals of Statistical Exponential Families, Ch. 2; chapter not re-checked); Result 3
  (data processing and Pinsker 1964); Result 4 (transportation/Donsker-Varadhan argument,
  Boucheron, Lugosi and Massart 2013, Ch. 4, Section 4.9 area, pinpoint not re-checked); Result 5,
  6, 7 (Renyi 1961 ("On Measures of Entropy and Information"); Cauchy-Schwarz and Holder; the chi-squared bound is the standard
  importance-weight second-moment argument, cf. Kish 1965); Result 10-11 (variance of a linear
  combination; textbook); Result 12 (Rockafellar and Uryasev 2000, with the standard bound
  `Q <= P0/a`).
- Possibly new as stated: the combination in Result 9 (an interior optimum with `Cov = 0` along the
  tilting curve under the trap condition) and the specific two-point example of Result 8. Both
  are elementary. Search record (2026-12-06): arXiv API title queries (combinations of Goodhart, exponential
  tilting, KL) returned no matching paper; two web searches (standard mode) on "Gibbs tilting ...
  interior optimum zero covariance proxy over-optimization" found only related, not identical,
  work: Kwa et al. arXiv:2407.14503 and Khalaf et al., "Inference-Time Reward Hacking in Large
  Language Models", arXiv:2506.19248, which observe qualitatively that the true reward under
  exponential tilting peaks and then collapses, and El-Mhamdi and Hoang arXiv:2410.09638. So the
  qualitative phenomenon is known; only the finite-space statement with the stationarity
  condition `Cov = 0` and the trap condition is not located in prior work. The search may be
  incomplete.

### Relation to Kwa et al. (arXiv:2407.14503)

Kwa, Thomas and Garriga-Alonso, "Catastrophic Goodhart: regularizing RLHF with KL divergence
does not mitigate heavy-tailed reward misspecification" (arXiv:2407.14503, NeurIPS 2024) call
"catastrophic Goodhart" the situation where, for a heavy-tailed error distribution, some
policies obtain arbitrarily high proxy reward with KL to the base model going to zero while the
true utility stays no higher than the base model. Result 8 is different: the base law, tilt and
error are chosen after the budget `B` and target `M`, the error has fixed finite variance (so it
is not heavy-tailed in that paper's sense), and it states only that `E_q[eps]` is unbounded under
a fixed KL budget. It is consistent with Result 6 (a `chi2` bound is the right control under a
variance assumption) but does not formalize the paper's theorem. The earlier statement that
Result 8 is "the Catastrophic Goodhart impossibility theorem" is withdrawn.
The paper by El-Mhamdi and Hoang (arXiv:2410.09638) concerns tail conditions for the correlation
between goal and measure under optimisation; none of its results is formalized here.

## Verification

Lean: `formal/Formal/Stats/GoodhartBounds.lean` (imports `Formal.Stats.Divergence`); see
FORMALIZATION.md. Python (`solved/goodhart_bounds.py`, `tests/test_goodhart_bounds.py`) checks
the formulas against independent brute-force enumeration on small finite spaces (see tests).

## Scope and limitations

- Finite spaces only; no continuous or infinite-support statement.
- No heavy-tailed-error theorem of the Kwa et al. type is proved.
- Result 8 is an existence statement for a two-point example.
- Phase-transition numbers in earlier drafts were illustrative and are not part of the result.
- No claim about RLHF, drug design or any application.

## References

- Donsker and Varadhan, doi:10.1002/cpa.3160280102.
- Rockafellar and Uryasev, doi:10.21314/JOR.2000.038.
- Kwa, Thomas, Garriga-Alonso, arXiv:2407.14503. El-Mhamdi and Hoang, arXiv:2410.09638.
- Boucheron, Lugosi, Massart, "Concentration Inequalities", OUP 2013, doi:10.1093/acprof:oso/9780199535255.001.0001.
- Pinsker 1964, https://openlibrary.org/works/OL160665W; Kish, "Survey sampling" (1965), https://openlibrary.org/works/OL2512606W.
