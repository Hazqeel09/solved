# Neyman-Pearson lemma, Chernoff bound for i.i.d. tests, and a finite-n Stein converse

(The entry id contains "attribution" for historical reasons; no authorship-attribution application
is formalized or claimed.)

## Setting

Finite sample space `alpha` (a `Fintype`), probability vectors `p, q : alpha -> R`. `p^n`, `q^n`
denote the laws of `n` i.i.d. draws on `Fin n -> alpha` (`iidLaw`). A (randomised) test is
`phi : X -> [0,1]`, read as the probability of accepting "p". Its acceptance probabilities are
`a = sum phi P` under `P` and `b = sum phi Q` under `Q` (type-I error under `P` is `1 - a`;
type-II error is `b`). `KL(p||q) = sum p log(p/q)` (`finKL`).

## Results

1. (Neyman-Pearson lemma, finite space.) Let `p, q >= 0`, `tau > 0`, and `phi*` a `[0,1]`-valued
   test with `phi* = 1` where `p > tau q` and `phi* = 0` where `p < tau q`. Every `[0,1]`-valued
   `phi` with `sum q phi <= sum q phi*` satisfies `sum p phi <= sum p phi*`.
   `Formal.Stats.ChernoffStein.neyman_pearson_opt`.
2. (Pointwise Chernoff-Bhattacharyya.) For `p, q >= 0` and `t in (0,1)`:
   `sum min(p, q) <= sum p^t q^(1-t)`. `Formal.Stats.ChernoffStein.chernoff_t_ceiling`.
3. (Chernoff bound for `L` observations.) For `p, q >= 0` and `t in (0,1)`:
   `sum_{xs in alpha^L} min(p^L(xs), q^L(xs)) <= (sum_x p(x)^t q(x)^(1-t))^L`.
   `Formal.Stats.ChernoffStein.chernoff_iid_bound`. (For probability vectors the left side is the
   total error of the likelihood-ratio test with equal weights on the two hypotheses.)
4. (Sample-size reading, scalar lemmas.) For `B in (0,1)`, `C = -ln B`: `B^L = exp(-L C)`, strictly
   decreasing in `L` (`product_exp_decay`); for `C > 0`, `eps in (0,1)`: `exp(-L C) <= eps` iff
   `L >= ln(1/eps)/C` (`exp_decay_length_threshold`); consequently if `B = sum p^t q^(1-t) in (0,1)` and
   `L >= ln(1/eps)/(-ln B)` the total error in Result 3 is at most `eps`
   (`chernoff_error_le_of_length`). All in `Formal.Stats.ChernoffStein`.
5. (Union bound, scalar.) For `C_j >= Cmin` and `L >= 0`: `sum_{j<M} exp(-L C_j) <= M exp(-L Cmin)`.
   `Formal.Stats.ChernoffStein.multiclass_union_exp`.
6. (Finite-`n` Stein converse.) Let `p, q` be probability vectors with `q > 0`, `n in N`, `phi`
   any `[0,1]`-valued test on `Fin n -> alpha` with `0 < b < 1`. Then
   `a log(1/b) <= n KL(p||q) + log 2`
   (`Formal.Stats.ChernoffStein.stein_converse_finite`). Consequently, if the type-I error is at
   most `eps < 1` (`a >= 1 - eps`), then
   `b >= exp(-(n KL(p||q) + log 2)/(1 - eps))`
   (`Formal.Stats.ChernoffStein.stein_type_two_lower_bound`).

## Proofs

1. For each `x`, `(phi* - phi)(p - tau q) >= 0` (if `p > tau q` then `phi* = 1 >= phi`; if
   `p < tau q` then `phi* = 0 <= phi`). Summing, `sum p(phi* - phi) >= tau sum q (phi* - phi) >= 0`.
2. If `m = min(p,q) = 0` the claim is `0 <= ...`; otherwise `m^t <= p^t`, `m^(1-t) <= q^(1-t)` and
   `m^t m^(1-t) = m`.
3. Apply 2 to the product laws. `(prod p(x_i))^t (prod q(x_i))^(1-t) = prod p(x_i)^t q(x_i)^(1-t)`
   (`Real.finsetProd_rpow`), and `sum_{xs} prod_i f(x_i) = (sum_x f(x))^L` (distributivity,
   `Fintype.prod_sum`).
4. `B^L = exp(L ln B)`; the equivalence is monotonicity of `exp` and `ln`; the final claim combines
   3 with `B^L = exp(-L C) <= eps`.
5. Termwise `exp(-L C_j) <= exp(-L Cmin)`.
6. Data processing for the randomised test (`binKL_le_finKL`, Divergence.lean) gives
   `kl(a||b) <= KL(p^n||q^n)`, and tensorization (`finKL_iid`) gives `KL(p^n||q^n) = n KL(p||q)`.
   Lower bound: `kl(a||b) = [a ln a + (1-a) ln(1-a)] + a ln(1/b) + (1-a) ln(1/(1-b))
   >= -ln 2 + a ln(1/b)` because `a ln a + (1-a) ln(1-a) + ln 2 = kl(a||1/2) >= 0` (Gibbs) and
   `ln(1/(1-b)) >= 0`. For the exponent form: `a >= 1 - eps > 0` and `ln(1/b) > 0` give
   `(1-eps) ln(1/b) <= n KL + ln 2`; divide by `1 - eps` and exponentiate.

## Novelty and prior work

Known (novelty: known). Neyman and Pearson, "On the problem of the most efficient tests of
statistical hypotheses", Phil. Trans. R. Soc. A 231 (1933) 289-337 (doi:10.1098/rsta.1933.0009);
Chernoff, "A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
observations", Ann. Math. Statist. 23 (1952) 493-507 (doi:10.1214/aoms/1177729330); Stein's lemma is attributed to C. Stein and was first published by Chernoff, "Large-sample theory: parametric case", Ann. Math. Statist. 27 (1956) 1-22 (doi:10.1214/aoms/1177728347); it and the Chernoff-Stein exponent are presented in Cover and Thomas, *Elements of Information Theory*,
2nd ed. (Wiley 2006, doi:10.1002/047174882X), Sections 11.7-11.9.
Cover and Thomas prove the converse with typical sets; the data-processing proof used here is standard but not attributed to a specific source; the explicit finite-`n` form in
Result 6 follows from the repository's `Divergence.lean` and was not located in a specific source.
Search record (2026-12-06): Crossref title check of the DOIs above; Mathlib grep (the Chernoff
bounds in `Mathlib/Probability/Moments` are the moment-generating-function bounds, a different
statement; no Neyman-Pearson or Stein lemma found); repository grep. No novelty claim.

## Verification

Lean: `formal/Formal/Stats/ChernoffStein.lean`. Python: `solved/chernoff_stein.py` and
`tests/test_chernoff_stein.py`. Oracles: exact greedy Neyman-Pearson vs a grid search over
randomised tests; `sum min` vs an `mpmath.iv` enclosure of the Chernoff coefficient; the total
error of the i.i.d. likelihood-ratio rule by exhaustive enumeration of all sequences vs the
interval-arithmetic `B^L`; the Stein converse (Result 6) checked, with interval arithmetic, against
every deterministic test on 8 sequences, a seeded sample of randomised tests on 9 sequences, and
the optimal Neyman-Pearson tests of random laws. A float illustration (labelled non-certificate) of
the exponent of the optimal test versus `KL` is a sanity check for Result 6 and does not prove the
asymptotic theorem.

## Scope and limitations

Not formalized or claimed: the asymptotic Chernoff-Stein theorem (that the optimal type-II error
exponent at fixed type-I level equals `KL(p||q)`) and its achievability half; Chernoff information
as the Bayesian error exponent (only the upper bound of Result 3 is proved, not that it is tight);
continuous sample spaces; any authorship-attribution application. Result 6 requires `q > 0`
everywhere and `0 < b < 1`; cases `b = 0` or `b = 1` are excluded.
