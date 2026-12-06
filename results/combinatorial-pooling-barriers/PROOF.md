# Group testing: counting bound, Dorfman cutoff, adaptive pair threshold, disjunct decoding

## Setting

- `n` items, a defective set `S` of size `d` (counting bound) or independent defects with probability `p` (cost statements).
- A test reports whether its pool contains a defective (noiseless Boolean OR). Zero-error identification.
- Dorfman two-stage cost per item for pool size `k >= 2`: `E(k,p) = 1/k + 1 - (1-p)^k` (test the pool; if positive, test every member).
- Adaptive pair procedure: test the pair; if positive, test item 1; if item 1 is negative, item 2 is known defective, otherwise test item 2. Expected tests per pair `(1-p)^2 + 2p(1-p) + 3p = 1 + 3p - p^2` (modelled in Lean as `adaptiveTwoCost`).
- Disjunct matrix: `M : Fin T -> Fin n -> Bool` is `d`-disjunct if for every `S` with `|S| <= d` and `j not in S` some test contains `j` and no member of `S`. Outcome `poolOutcome M S` is the OR over `S`; the decoder returns items all of whose tests are positive.
- Dilution (modelling assumption): pool size is capped, `k <= kmax <= S_min/theta`.

## Results

1. (Counting bound; e.g. Du and Hwang 2000, Ch. 1) `Formal.Stats.GroupTesting.info_counting_lower_bound`. If `encode` is an injective map from `d`-subsets of `Fin n` to `Fin T -> Bool` (`d <= n`), then `C(n,d) <= 2^T` and `log C(n,d)/log 2 <= T`.
2. (Dorfman 1943) `dorfman_cutoff_threshold`. For `0 < p < 1`: for every `k >= 2`, `E(k,p) < 1 iff 1/k < (1-p)^k`; `k^3 <= 3^k` for `k >= 2`; if `(1-p)^3 <= 1/3` then `E(k,p) >= 1` for every `k >= 2`; if `(1-p)^3 > 1/3` then `E(3,p) < 1`. Hence no pool size helps iff `(1-p)^3 <= 1/3`, i.e. `p >= 1 - 3^(-1/3) = 0.3066...`, and `k = 3` helps exactly when some pool size does.
3. (Achievability half of Ungar 1960) `adaptive_pair_threshold_and_dorfman_separation`. For `0 < p < 1` and `p_U = (3 - sqrt 5)/2`: `adaptiveTwoCost p = 1 + 3p - p^2`; `0 < p_U < 1`, `p_U^2 - 3 p_U + 1 = 0`; `1 + 3p - p^2 < 2 iff p < p_U`; `(1-p_U)^3 = sqrt 5 - 2 < 1/3`, so `E(k, p_U) >= 1` for all `k >= 2` by Result 2; at `p = 1/3` every Dorfman cost is `>= 1` while `adaptiveTwoCost (1/3) < 2`. So the pair procedure beats individual testing on `(1 - 3^(-1/3), p_U)` where no Dorfman pool does. **Not proved**: Ungar's theorem that individual testing is optimal over all procedures for `p >= p_U`.
4. (Kautz and Singleton 1964; Du and Hwang 2000) `disjunct_exact_decoding`. If `M` is `d`-disjunct and `d <= n`, then `orDecode M (poolOutcome M S) = S` for every `S` with `|S| <= d`, and `C(n,d) <= 2^T`, `log C(n,d)/log 2 <= T`.
5. (Elementary; dilution model cf. Hwang 1976) `dilution_constrained_pooling`. For `Smin, theta > 0`, `0 < p < 1`, `2 <= k <= kmax`, `kmax <= Smin/theta`: `theta <= Smin/k`; `1/kmax + p <= E(k,p)`; `1/E(k,p) <= 1/(1/kmax + p) < min(kmax, 1/p)`.

## Proofs

1 Restrict the encoder to the `C(n,d)` subsets; injectivity into a set of size `2^T` gives the cardinality bound; take logarithms.

2 `E < 1` is a rearrangement. `k^3 <= 3^k` by induction: true at `k=2` (8 <= 9), `k=3` (27 = 27), and `(m+1)^3 <= 3 m^3` for `m >= 3`. If `(1-p)^3 <= 1/3` and `(1-p)^k > 1/k` then cubing gives `((1-p)^3)^k > k^{-3}`, but `((1-p)^3)^k <= 3^{-k} <= k^{-3}`, a contradiction; so `(1-p)^k <= 1/k`, i.e. `E >= 1`. The last clause is the iff in the first clause at `k = 3`.

3 Expectation computed from the four defect patterns of the pair, as in Setting. `p^2 - 3p + 1 = (p - p_U)(p - (3+sqrt 5)/2)` with the second factor negative on `(0,1)`. `1 - p_U = (sqrt 5 - 1)/2` and `((sqrt 5-1)/2)^3 = sqrt 5 - 2 < 1/3` since `sqrt 5 < 7/3`.

4 If `j in decode(outcome S)` but `j not in S`, disjunctness gives a test with `j` and no member of `S`; it is negative, yet `j` requires every test containing it to be positive: contradiction. Items of `S` are decoded because every test containing a member of `S` is positive. Injectivity of `S -> outcome` on `d`-subsets follows from decoding; apply Result 1.

5 `(1-p)^k <= 1-p` for `k >= 1`, and `1/k >= 1/kmax`. The remaining claims are monotonicity of inversion.

## Novelty and prior work

Known: all results are textbook (Dorfman 1943; Ungar 1960; Kautz and Singleton 1964; the counting bound and the disjunct decoder as in Du and Hwang 2000). The dilution bound (Result 5) is an elementary consequence of the Dorfman formula under a capped pool size; Hwang 1976 treats dilution in group testing differently (probabilistic dilution effect), and no statement identical to Result 5 was looked for beyond that. Novelty: known; the entry is a formalization.

## Verification

Lean: `formal/Formal/Stats/GroupTesting.lean`. Python (`solved/combinatorial_pooling.py`, `tests/test_combinatorial_pooling.py`): the Dorfman closed form against enumeration of all `2^k` defect patterns; a scan of `p = i/100` for the cutoff; `min(2, 1+3p-p^2)` equals the exhaustive optimum over **all** adaptive strategies for `n = 2` and every `p = i/100` (dynamic programming over sets of consistent defect patterns, exact fractions); for `n <= 4` and `p` in `{0.39, 0.5, 0.7}` no adaptive strategy beats `n` tests (consistent with Ungar, not a proof for all `n`); the counting bound against the exhaustive minimum worst-case number of adaptive tests for `n <= 5`; random-matrix check that every `d`-disjunct matrix decodes all sets of size `<= d` and has distinct outcomes on `d`-subsets; the dilution floor against a brute-force minimum.

## Scope and limitations

- Noiseless, independent-prevalence, zero-error group testing only.
- Ungar's optimality half (individual testing optimal for `p >= p_U` among all procedures) is not proved; only the 2-item adaptive procedure and finite-`n` computations are covered.
- Result 4 is soundness of the decoder for a given disjunct matrix; no construction of small disjunct matrices.
