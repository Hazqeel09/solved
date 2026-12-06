# Zero-violation sample sizes, two-point detection lower bounds, and the bounding-versus-detecting gap

## Setting

`X_1, ..., X_n` are i.i.d. Bernoulli(p) with `p in [0,1]`; `0 < alpha < 1`, `0 < delta < 1`
(the Python implementation accepts `p in [0,1]`).
The *zero-violation rule* certifies "p <= alpha" when `sum X_i = 0`.
`P_p(0 violations) = (1-p)^n`. `kl(a||b) = a ln(a/b) + (1-a) ln((1-a)/(1-b))`.
A (possibly randomized) test `phi : {0,1}^n -> [0,1]` is `(p1, p2, delta)`-detecting if
`E_{p1}[1-phi] + E_{p2}[phi] <= 2 delta`. In Result 3, `p1, p2 in (0,1)` and `delta` is restricted as stated there (`delta <= 1/2` for Pinsker, `0 < delta < 1/2` for Bretagnolle-Huber; the bounds are false for larger `delta`, e.g. `delta = 0.9`, `p1 = p2`, `phi = 1/2`).
Probabilities are computed on `{0,1}^n` (finite; no measure theory).

## Results

1. **Worst case and threshold of the zero-violation rule (Hanley and Lippman-Hand 1983, the
   "rule of three" folklore; the computation is elementary).**
   (a) `sup_{p in [alpha,1]} P_p(0 violations) = (1-alpha)^n`, attained at `p = alpha`.
   (b) `(1-alpha)^n <= delta  iff  n >= ln(delta)/ln(1-alpha)`.
   (c) With `n* = ceil(ln(delta)/ln(1-alpha))`: `(1-alpha)^{n*} <= delta` and
   `(1-alpha)^m > delta` for every integer `0 <= m < n*`.
   Lean: (a) `zero_violation_sup` (and `zero_violation_prob_eq`, which ties `(1-p)^n` to the
   product law); (b) `zero_violation_iff`; (c) `minTrials_spec`.
2. **Worst-case sample-size specification.** With `n = n*(alpha, delta)`: every `p in [alpha,1]`
   has `P_p(0 violations) <= delta`, and for every `m < n` the value `p = alpha` has
   `P_p(0 violations) > delta`. So `n*` is the least sample size for the zero-violation rule whose
   worst case over `p >= alpha` is `<= delta`. This concerns the zero-violation rule only: a rule
   that never certifies needs no samples; no claim is made that no other test does better.
   Lean: `zero_violation_minimal_sample`.
3. **Two-point detection lower bounds (Le Cam 1973; Tsybakov 2009, Section 2.4; Pinsker 1964;
   Bretagnolle and Huber 1979; in the form `exp(-KL) <= 1 - TV^2`, Canonne 2022).**
   If `p1, p2 in (0,1)`, `0 < delta <= 1/2` and `phi` is `(p1,p2,delta)`-detecting then
   `n kl(p1||p2) >= 2(1-2 delta)^2` (Pinsker); if `0 < delta < 1/2` then also
   `n kl(p1||p2) >= ln(1/(4 delta (1-delta)))` (Bretagnolle-Huber).
   Lean: `detection_lower_bound_pinsker`, `detection_lower_bound_bh`.
4. **Bounding is not detecting.** Let `n = n*(alpha, delta)`.
   (a) For `0 < alpha < 1/2`: `ln(1-2alpha)/ln(1-alpha) > 2`, `(1-2alpha)^n < delta^2`, and
   `|(1-alpha)^n - (1-2alpha)^n| < delta`.
   (b) For `0 < alpha <= 1/2`: `(1-alpha/2)^n <= delta^c < delta^{2/5}` with
   `c = ln(3/4)/ln(1/2) in (2/5, 1)`.
   Lean: `log_ratio_doubled_gt_two`, `zero_violation_doubled_lt_sq`, `zero_violation_halved_le`.

## Proofs

1(a). For `p >= alpha`, `0 <= 1-p <= 1-alpha`, so `(1-p)^n <= (1-alpha)^n`; equality at `p = alpha`.
The identity `P_p(0 violations) = prod_i P(X_i = 0) = (1-p)^n` is the definition of the product law.
1(b). `1-alpha in (0,1)`, so `ln(1-alpha) < 0`. `(1-alpha)^n <= delta` iff
`n ln(1-alpha) <= ln delta` iff `n >= ln(delta)/ln(1-alpha)`.
1(c). The ceiling is the least integer satisfying the inequality of 1(b).
2. By 1(a) and 1(c) with `p = alpha` for the lower statement.
3. Let `P, Q` be the laws of `X^n` under `p1, p2`. Le Cam's two-point inequality
(`sum min(P,Q) = 1 - TV <= E_P[1-phi] + E_Q[phi]`) gives `TV >= 1 - 2 delta`. KL tensorizes:
`KL(P||Q) = n kl(p1||p2)`. Pinsker: `2 TV^2 <= KL`. For BH: with `S = sum sqrt(PQ)`, Gibbs'
inequality for `P` against `sqrt(PQ)/S` gives `e^{-KL} <= S^2`, and Cauchy-Schwarz with
`sqrt(min)`, `sqrt(max)` gives `S^2 <= (1-TV)(1+TV)`. So
`e^{-n kl} <= 1 - (1-2delta)^2 = 4 delta (1-delta)`; take logarithms.
4(a). `(1-alpha)^2 - (1-2alpha) = alpha^2 > 0`; take logs and divide by `ln(1-alpha) < 0`. Then
`(1-2alpha)^n < ((1-alpha)^n)^2 <= delta^2` for `n >= 1` (`n* >= 1` since `delta < 1`), and
`0 < (1-2alpha)^n <= (1-alpha)^n <= delta` gives the difference bound.
4(b). `(1/2)^c = 3/4`; `x -> x^c` is concave on `[0, inf)`, so on `[1/2, 1]` it lies above the
chord through `(1/2, 3/4)` and `(1, 1)`; at `x = 1-alpha` this reads `1 - alpha/2 <= (1-alpha)^c`.
Raise to `n`, use `(1-alpha)^n <= delta`. Finally `(3/4)^5 = 243/1024 < 256/1024 = (1/2)^2`
gives `c > 2/5`.

## Novelty and prior work

Status: **known**. The rule of three and the exact Clopper-Pearson-type zero-failure bound
(Hanley and Lippman-Hand 1983), Le Cam's two-point method (Le Cam 1973), Pinsker's inequality (Pinsker 1964) and the
Bretagnolle-Huber inequality (Bretagnolle and Huber 1979; Tsybakov 2009, Section 2.4;
Canonne 2022) are classical. Results 4(a), 4(b) are elementary consequences; no earlier
statement of exactly these two inequalities was searched for beyond the sources above, and no
priority claim is made. The earlier text calling the bound "sharp" referred to the
Bretagnolle-Huber inequality being stronger than Pinsker for small `delta`; sharpness of the
detection bounds is not claimed.

## Verification

Lean: `formal/Formal/Stats/Certification.lean`, using `formal/Formal/Stats/Divergence.lean`
(finite TV, KL, Le Cam, log-sum, data processing, KL tensorization, Pinsker,
Bretagnolle-Huber); see FORMALIZATION.md. Python (`solved/certification.py`,
`tests/test_certification_samples.py`): exact `Fraction` thresholds, and independent oracles
that enumerate `{0,1}^n` to compute `P_p(0 violations)`, scan `p` on a grid to confirm the
supremum is attained at `alpha`, and compute the exact best-test error `sum min(P1,P2)` to
confirm Results 3 on enumerated laws.

## Scope and limitations

- Minimality (Result 2) is within the zero-violation rule only.
- Results 3 are lower bounds, not sharp: no matching test is exhibited.
- The decimal values in earlier worked tables (for `alpha = 0.05` etc.) were illustrative
  floating-point values; they are not part of the results.
- Bayesian or other-confidence-interval alternatives are not discussed.

## References

- Hanley and Lippman-Hand, "If Nothing Goes Wrong, Is Everything All Right?", JAMA 249 (1983), doi:10.1001/jama.1983.03330370053031.
- Le Cam, "Convergence of Estimates Under Dimensionality Restrictions", Ann. Statist. 1 (1973), doi:10.1214/aos/1193342380.
- Pinsker, "Information and information stability of random variables and processes" (1964), https://openlibrary.org/works/OL160665W.
- Bretagnolle and Huber, "Estimation des densités: risque minimax", Z. Wahrsch. verw. Gebiete 47 (1979), doi:10.1007/BF00535278.
- Tsybakov, "Introduction to Nonparametric Estimation", Springer 2009, doi:10.1007/b13794 (Section 2.4; lemma numbers not re-verified).
- Canonne, "A short note on an inequality between KL and TV", arXiv:2202.07198.
