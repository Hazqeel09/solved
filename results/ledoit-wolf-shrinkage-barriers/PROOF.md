# Ledoit-Wolf oracle shrinkage intensity and elementary conditioning facts

## Setting

* `d` a finite index type (dimension), `Omega` a finite probability space with weights `w >= 0`,
  `sum w = 1`. `S : Omega -> (d -> d -> R)` is a random square matrix (an estimator), `Sigma` a
  fixed matrix (the target of estimation), `mu` a real scalar, `T = mu I`.
* **Unbiasedness (hypothesis).** `sum_omega w(omega) S(omega)_{ij} = Sigma_{ij}` for all `i, j`.
  It is not derived: identifying `S` with a sample covariance matrix, whose unbiasedness (with the
  `1/(n-1)` normalisation) is a separate textbook fact, is not formalized. The Python tests check
  it by exhaustive enumeration for a small i.i.d. model.
* Loss: squared Frobenius norm `||M||^2 = sum_{ij} M_{ij}^2`. Estimator family
  `S_rho = rho mu I + (1-rho) S`, `rho` real. `risk(rho) = E ||S_rho - Sigma||^2`.
* `alpha2 = ||mu I - Sigma||^2`, `beta2 = E ||S - Sigma||^2`.

## Results

1. (Risk decomposition; Ledoit and Wolf 2004, proofs of Lemma 2.1 and Theorem 2.1.) Under unbiasedness,
   `risk(rho) = (1-rho)^2 beta2 + rho^2 alpha2` for every real `rho`.
   `Formal.Stats.LedoitWolf.risk_decomp`.
2. (Oracle intensity; Ledoit and Wolf 2004, Theorem 2.1, restricted to convex combinations of `mu I`
   and `S`.) If `alpha2 + beta2 > 0`, then `rho* = beta2/(alpha2+beta2) in [0,1]` and
   `risk(rho) = R* + (alpha2+beta2)(rho - rho*)^2` with `R* = alpha2 beta2/(alpha2+beta2)`;
   hence `R* <= risk(rho)` for all `rho`, `rho*` is the unique minimiser, `R* <= min(alpha2, beta2)`,
   and `risk(0) = beta2`, `risk(1) = alpha2`. `Formal.Stats.LedoitWolf.lw_oracle_shrinkage`.
3. (Scalar fact on extreme eigenvalues.) For `0 < lmin < lmax`, `lmin <= mu <= lmax`, `rho in (0,1)`:
   `((1-rho) lmax + rho mu)/((1-rho) lmin + rho mu) < lmax/lmin`.
   `Formal.Stats.LedoitWolf.shrink_cond_contract`.
4. (Rank wall.) For a real `p x n` matrix `X`: `rank(X X^T) <= n`; if `n < p` then
   `rank(X X^T) < p` and `X X^T` is not invertible. `Formal.Stats.LedoitWolf.sample_cov_rank_wall`.
5. (Algebra of Marchenko-Pastur support edges.) For `0 < g1 < g2 < 1` and
   `kappa(g) = ((1+sqrt g)/(1-sqrt g))^2`: `1 < kappa(g1) < kappa(g2)` and
   `1/(1-sqrt g1)^2 < kappa(g1)`. `Formal.Stats.LedoitWolf.mp_edge_ratio_mono`.
6. (Scalar.) For `delta != 0`, `lam >= 0`, `a > 0`: `0 < delta^2/(lam+a) <= delta^2/a`.
   `Formal.Stats.LedoitWolf.ridge_ratio_bounds`.

## Proofs

1. Pointwise, `S_rho - Sigma = rho (T - Sigma) + (1-rho)(S - Sigma)`; squaring and summing over
   entries gives `rho^2 alpha2 + (1-rho)^2 ||S - Sigma||^2 + 2 rho (1-rho) <T - Sigma, S - Sigma>`.
   Taking `E` and swapping finite sums, the cross term is
   `sum_{ij} (T - Sigma)_{ij} (E S_{ij} - Sigma_{ij} sum w) = 0` by unbiasedness and `sum w = 1`.
2. Completing the square: `(1-rho)^2 b + rho^2 a = ab/(a+b) + (a+b)(rho - b/(a+b))^2` for
   `a + b > 0` (clear denominators). Since `a, b >= 0` (sums of squares), `0 <= b/(a+b) <= 1`; the
   square term is `>= 0` and vanishes only at `rho*`; `ab/(a+b) <= a` iff `b <= a + b`.
3. Cross-multiplying, `lmax((1-rho) lmin + rho mu) - ((1-rho) lmax + rho mu) lmin =
   rho mu (lmax - lmin) > 0`.
4. `rank(X X^T) <= rank(X) <= n` (Mathlib `Matrix.rank_mul_le_left`, `Matrix.rank_le_width`); an
   invertible `p x p` matrix has rank `p`.
5. With `s_i = sqrt g_i in (0,1)`, `(1+s)/(1-s)` is `> 1` and strictly increasing in `s`,
   and `(1+s)^2 > 1` gives the last inequality.
6. `delta^2 > 0` and `0 < lam + a >= a`.

## Novelty and prior work

Known (novelty: known). Ledoit and Wolf, "A well-conditioned estimator for large-dimensional
covariance matrices", J. Multivariate Anal. 88 (2004) 365-411 (doi:10.1016/S0047-259X(03)00096-4),
Theorem 2.1 gives the oracle `rho*` for the two-parameter family `rho1 I + rho2 S`; Result 2 is its
one-parameter convex-combination case with the loss written out on a finite probability space
(the original is stated for general expectations; numbering checked by the reviewer against the 2001 working paper, where Lemma 2.1 is only
alpha2 + beta2 = delta2; not independently confirmed against the 2004 journal pagination). Search record (2026-12-06): Crossref title check of the DOI above;
Mathlib and repository grep for ledoit, shrinkage, marchenko (nothing found). The Marchenko-Pastur
theorem is not formalized and no Marchenko-Pastur claim is made beyond the algebra of Result 5.

## Verification

Lean: `formal/Formal/Stats/LedoitWolf.lean`. Python: `solved/ledoit_wolf.py`,
`tests/test_ledoit_wolf.py`, with first-principles oracles: the sample covariance law is enumerated
over all `3^3` ordered samples of a finite distribution, its unbiasedness is verified, and the risk
is computed as the actual expectation of the Frobenius loss over that law, then compared with
Result 1, with the minimiser over a rational grid (Result 2), the endpoints, degenerate cases
(`beta2 = 0`, `alpha2 = 0`, both zero), a biased estimator (negative control), random finite laws;
conditioning facts are checked against explicit diagonal matrices and an exact rational rank.

## Scope and limitations

Not claimed: the plug-in Ledoit-Wolf estimator (where `alpha2`, `beta2` are estimated from data) or
any consistency or finite-sample performance guarantee for it; unbiasedness of the sample
covariance matrix inside Lean; the Marchenko-Pastur law; that the extreme eigenvalues of
`rho mu I + (1-rho) S` are the affine images of those of `S` (used only in the Python test);
any statement about linear discriminant analysis (Result 6 is a scalar inequality).
