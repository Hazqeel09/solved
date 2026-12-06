# Screening cascades, two-model control variates, right-censoring and the Scarf/Lo bound

## Setting

- Stage: cost `c > 0`, pass rate `r in (0,1)`. A cascade is a list of stages; stage `k` is run only on items that passed all earlier stages. `cost(c_1..c_K) = c_1 + r_1 (c_2 + r_2 (...))`.
- Two-model control variate (modelling assumption, from Peherstorfer, Willcox and Gunzburger 2016): with `n_1` high-fidelity and `n_2 >= n_1` low-fidelity samples and the optimal coefficient, the estimator variance is `sigma^2 ((1-rho^2)/n_1 + rho^2/n_2)`; cost `n_1 c_X + n_2 c_Y = B`; pure high-fidelity Monte Carlo has variance `sigma^2 c_X / B`. This variance formula is taken as the model in Lean; it is checked independently in Python by expanding the actual estimator.
- Finite law `(w, Z)`, `w >= 0`, `sum w = 1`.

## Results

1. (Cost-ratio rule; Mitten 1960; cf. Simon and Kadane 1975, Garey 1973) `Formal.Stats.MultiFidelity.mitten_cascade_ordering`. (a) For lists `l1, l2` and stages `a, b`: `cost(l1 ++ b :: a :: l2) - cost(l1 ++ a :: b :: l2) = P(l1) (c_b (1-r_a) - c_a (1-r_b))`. (b) If all stages are valid and `l` is sorted by nondecreasing `c/(1-r)`, then `cost(l) <= cost(l')` for every permutation `l'` of `l`.
2. (Peherstorfer, Willcox and Gunzburger 2016, two-model case; allocation without the constraint) `multifidelity_cv_threshold`. For `sigma^2, c_X, c_Y, B > 0`, `rho != 0`, `rho^2 < 1`, `s = sqrt(1-rho^2)`, `m = (sigma^2/B)(sqrt(c_X(1-rho^2)) + sqrt(c_Y rho^2))^2`: (a) every positive `(n_1, n_2)` on the budget has variance `>= m`; (b) `n_1* = B sqrt((1-rho^2)/c_X)/D`, `n_2* = B sqrt(rho^2/c_Y)/D` (`D = sqrt(c_X(1-rho^2)) + sqrt(c_Y rho^2)`) are positive, on the budget and attain `m`; (c) `m < sigma^2 c_X/B` iff `c_Y/c_X < (1-s)/(1+s)`.
3. (Constraint `n_2 >= n_1`; same source) `multifidelity_cv_constrained`. Under the same hypotheses, there exist `n_1, n_2` with `0 < n_1 <= n_2`, `n_1 c_X + n_2 c_Y = B` and variance `< sigma^2 c_X/B` iff `c_Y/c_X < (1-s)/(1+s)`. So the threshold of Result 2 is unchanged by the constraint, because in the region `c_Y/c_X < (1-s)/(1+s)` the unconstrained optimum already has `n_2* >= n_1*`.
4. (Elementary) `right_censoring_distortion`. For finite law `(w, y)`, `y^c = min(y, c)`: `E[y] - E[y^c] = E[(y-c)^+] >= 0`; `Var(y^c) <= Var(y)`; strict if two positive-weight points `y_i < c < y_j` exist.
5. (Scarf 1958; Lo 1987) `scarf_lo_expected_improvement_bound`. Hypotheses: `sigma^2, tau^2 > 0`, `Delta >= 0`, finite law with mean `0` and variance `sigma~^2 = sigma^4/(sigma^2+tau^2)`. Then `E[(Z-Delta)^+] <= (sqrt(Delta^2 + sigma~^2) - Delta)/2 = sigma~^2/(2(sqrt(Delta^2+sigma~^2)+Delta)) <= sqrt(sigma~^2)/2`, plus algebra on the defined quantities `sigma_post^2 = sigma^2 tau^2/(sigma^2+tau^2)`, `sigma~^2` (`sigma^2 - sigma_post^2 = sigma~^2`, `sigma~^2 < sigma^2`, `sigma~^2 < sigma^4/tau^2`).
6. (Normal-Normal variance; standard) `gaussian_preposterior_variance`. For `sigma^2, tau^2 > 0`: `1/(1/sigma^2 + 1/tau^2) = sigma^2 tau^2/(sigma^2+tau^2)` and `sigma^2 - sigma^2 tau^2/(sigma^2+tau^2) = sigma^4/(sigma^2+tau^2)`. The identification of the first quantity with the posterior variance (precision additivity of Normal-Normal conjugacy) is cited, not formalized.
7. (Attainment of Result 5, Scarf 1958) `scarf_bound_attained`. For `v > 0`, `Delta >= 0` there exist weights `w` and values `Z` on `Fin 2` with mean `0`, variance `v` and `E[(Z-Delta)^+] = (sqrt(Delta^2+v) - Delta)/2`. So the bound of Result 5 cannot be improved without further hypotheses on the law (it is attained, for each `v, Delta`, by some two-point law).
8. (Elementary) `cascade_yield_compounding`. For `p_i in (0,1]`: `prod p_i/prod q_i = prod (p_i/q_i)`; `prod p_i <= p_j`; `1 - sum(1-p_i) <= prod p_i` (Bernoulli); `prod p_i <= exp(-sum(1-p_i))`.

## Proofs

1 Exchange argument: the swap identity follows from `cost(l ++ m) = cost(l) + P(l) cost(m)`. For (b) induct on `l = a :: rest`: any permutation of `l` has `a` somewhere; moving `a` to the front by adjacent swaps with elements of larger-or-equal ratio does not increase cost (swap gap `>= 0` iff `c_b/(1-r_b) >= c_a/(1-r_a)`), then the induction hypothesis on `rest` applies. (Mitten 1960; the argument is the standard one for a sequencing index rule.)

2 (a) Cauchy-Schwarz on `(sqrt(n_1 c_X), sqrt(n_2 c_Y))` and `(sqrt((1-rho^2)/n_1), sqrt(rho^2/n_2))` gives `D^2 <= B ((1-rho^2)/n_1 + rho^2/n_2)`. (b) direct substitution (equality case of Cauchy-Schwarz). (c) `m < sigma^2 c_X/B` iff `D < sqrt(c_X)` iff `sqrt(c_Y)|rho| < sqrt(c_X)(1-s)` iff `c_Y rho^2 < c_X (1-s)^2`, and `rho^2 = (1-s)(1+s)`.

3 (Only if) a feasible allocation is positive, so by 2(a) its variance is `>= m`; thus `m <` HF variance, and 2(c) applies. (If) take `(n_1*, n_2*)`; by 2(b),(c) its variance is `m < sigma^2 c_X/B`. Feasibility: `n_1* <= n_2*` iff `(1-rho^2)/c_X <= rho^2/c_Y` iff `s^2 c_Y <= (1-s)(1+s) c_X`. From `c_Y (1+s) < c_X (1-s)` multiply by `(1+s)`: `c_Y (1+s)^2 < (1-s)(1+s) c_X`, and `s^2 <= (1+s)^2`.

4 `y - min(y,c) = max(y-c,0)`. The pairwise identity `2 Var(f) = sum_{i,j} w_i w_j (f_i - f_j)^2` and `|min(a,c) - min(b,c)| <= |a-b|` give the contraction; the straddling pair has strict inequality.

5 `max(x,0) = (x + |x|)/2`, so `E(Z-Delta)^+ = (E|Z-Delta| - Delta)/2`, and Cauchy-Schwarz gives `E|Z-Delta| <= sqrt(E(Z-Delta)^2) = sqrt(Delta^2 + sigma~^2)`. Rationalizing and `sqrt(Delta^2+x) <= Delta + sqrt(x)` give the rest.

6 Field algebra.

7 Put `r = sqrt(Delta^2+v) > Delta >= 0`, `q = (r-Delta)/(2r)`, atoms `Delta+r` (weight `q`) and `Delta-r` (weight `1-q`). Then the mean is `Delta + r(2q-1) = 0`, the second moment is `Delta^2 + r^2 + 2 Delta r (2q-1) = r^2 - Delta^2 = v`, and `E(Z-Delta)^+ = q r = (r-Delta)/2` since `Delta - r - Delta < 0`. This is a proof construction; the Lean statement is existential.

8 Product ratio is `Finset.prod_div_distrib`; the bottleneck bound multiplies by factors `<= 1`; Bernoulli by induction; `1 - x <= e^{-x}` termwise.

## Novelty and prior work

Known. Result 1: Mitten 1960 (least-cost testing sequences; no resolvable online source found, venue not verified), see also Simon and Kadane 1975 and Garey 1973 for the index-rule argument. Results 2 to 3: Peherstorfer, Willcox and Gunzburger 2016 (the unconstrained optimum and its ratio); the check that the beat-HF threshold survives the `n_2 >= n_1` constraint is a short consequence, recorded here with a proof; no separate priority claim. Results 5 and 7: Scarf 1958 (no verifiable online record found; cited in text only) and Lo 1987 (the extremal two-point law). Results 4, 6, 8: elementary. Novelty: known.

## Verification

Lean: `formal/Formal/Stats/MultiFidelity.lean`. Python (`solved/multifidelity_funnel.py`, `tests/test_multifidelity_funnel.py`): the actual estimator's variance by coefficient expansion equals the model formula; a rational line search over `n_1 <= n_2` confirms the constrained threshold including the exact tie at `c_Y/c_X = 1/4` for `rho = 4/5`; a case where the constraint is active (expensive low fidelity); Smith's rule against all permutations on random instances; exact rational check of the Scarf bound on random finite laws and the extremal law; the Normal-Normal reduction by regression; censoring by direct enumeration.

## Scope and limitations

- The two-model variance formula is a model, not derived in Lean. Only the two-model case is covered; no multi-model MFMC.
- Result 5 is for finite laws; the Gaussian law is not formalized, and the bound for a Gaussian is not tight.
- Result 1 assumes independent stages and a deterministic order; no precedence constraints.
- Allocations `n_1, n_2` are real numbers; integrality of sample sizes is not modelled.
- The threshold claims concern the model variance, not real estimators with estimated `rho`.
