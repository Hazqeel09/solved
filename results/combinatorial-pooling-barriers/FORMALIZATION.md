# Formalization notes: `combinatorial-pooling-barriers`

- Module: `formal/Formal/Stats/GroupTesting.lean`, namespace `Formal.Stats.GroupTesting`. Toolchain: as pinned in `formal/lean-toolchain`.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| 1 | `Formal.Stats.GroupTesting.info_counting_lower_bound` | `d <= n`, `encode` injective on `d`-subsets of `Fin n` into `Fin T -> Bool`: `(n.choose d : R) <= 2^T` and `log (n.choose d)/log 2 <= T`. |
| 2 | `...dorfman_cutoff_threshold` | `0 < p < 1`: the four clauses of Result 2, with `dorfmanCost k p = k^-1 + 1 - (1-p)^k`. |
| 3 | `...adaptive_pair_threshold_and_dorfman_separation` | `0 < p < 1`, `pU = (3 - sqrt 5)/2`: `adaptiveTwoCost p = 1 + 3p - p^2` with `adaptiveTwoCost` defined as `(1-p)^2 + 2p(1-p) + 3p`; the root, range and threshold iff; `(1-pU)^3 = sqrt 5 - 2 < 1/3`, `1 <= dorfmanCost k pU` for `k >= 2`; the `p = 1/3` witness. |
| 4 | `...disjunct_exact_decoding` | `IsDisjunct M d`, `d <= n`: decoding is exact for all `S` with `S.card <= d`, plus the counting bound. |
| 5 | `...dilution_constrained_pooling` | Hypotheses `0 < Smin, theta`, `0 < p < 1`, `2 <= k <= kmax`, `kmax <= Smin/theta`: the three clauses of Result 5. |

## Modelling assumptions taken as hypotheses

- Result 3: the cost `1 + 3p - p^2` is the *definition* `adaptiveTwoCost` of the pair procedure's expected cost (justified in PROOF.md Setting and by the Python enumeration, not by a Lean probability space). Dorfman's cost is likewise a definition.
- Result 5: the dilution cap `kmax <= Smin/theta` is a hypothesis.

## Not formalized

- Ungar's theorem that individual testing is optimal over all procedures for `p >= (3 - sqrt 5)/2`. The Lean theorem is only the pair-procedure threshold and the separation from Dorfman.
- Probabilistic derivation of the Dorfman and pair costs.

## Trust

Kernel-checked. `formal/FormalTests/Axioms.lean` is generated from the catalogue by the integrator.
