# Statement Correspondence: `chernoff-stein-attribution-barriers`

Module: `formal/Formal/Stats/ChernoffStein.lean`, namespace `Formal.Stats.ChernoffStein`; imports
`Formal.Stats.Divergence` (namespace `Solved.Stats`: `finKL`, `iidLaw`, `binKL`,
`binKL_le_finKL`, `finKL_iid`, `finKL_nonneg`). Toolchain: Lean 4.34.1 / Mathlib
(see `formal/lean-toolchain`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.ChernoffStein.neyman_pearson_opt` | (Lean is slightly stronger than PROOF Result 1: no `p, q >= 0` or `phiStar` range hypotheses are needed.) `p q phiStar phi : iota -> R`, `tau > 0`, `0 <= phi <= 1`, `tau q < p -> phiStar = 1`, `p < tau q -> phiStar = 0`, `sum q phi <= sum q phiStar` imply `sum p phi <= sum p phiStar`. |
| 2 | `Formal.Stats.ChernoffStein.chernoff_t_ceiling` | `p, q >= 0`, `0 < t < 1`: `sum min (p x) (q x) <= sum (p x)^t * (q x)^(1-t)` (real powers). |
| 3 | `Formal.Stats.ChernoffStein.chernoff_iid_bound` | `p, q >= 0`, `0 < t < 1`, `L : N`: `sum_{xs : Fin L -> alpha} min (iidLaw L p xs) (iidLaw L q xs) <= (sum_x (p x)^t * (q x)^(1-t))^L`. |
| 4a | `Formal.Stats.ChernoffStein.product_exp_decay` | `0 < B < 1`, `L : N`, `C = -log B`: `0 < C`, `B^L = exp(-L*C)`, `B^(L+1) < B^L`. |
| 4b | `Formal.Stats.ChernoffStein.exp_decay_length_threshold` | `C > 0`, `0 < eps < 1`, real `L`: `0 < log(1/eps)/C` and (`exp(-L*C) <= eps <-> log(1/eps)/C <= L`). |
| 4c | `Formal.Stats.ChernoffStein.chernoff_error_le_of_length` | Hypotheses of 3, `0 < B < 1` for `B = sum (p x)^t (q x)^(1-t)`, `0 < eps < 1`, `log(1/eps)/(-log B) <= L`: `sum_xs min(...) <= eps`. |
| 5 | `Formal.Stats.ChernoffStein.multiclass_union_exp` | `L >= 0`, `Cmin <= C j` for all `j : Fin M`: `sum_j exp(-L*C j) <= M * exp(-L*Cmin)`. |
| 6a | `Formal.Stats.ChernoffStein.stein_converse_finite` | `p >= 0`, `sum p = 1`, `q > 0`, `sum q = 1`, `n : N`, `phi : (Fin n -> alpha) -> R` with `0 <= phi <= 1`, `0 < b < 1` where `b = sum phi * iidLaw n q`: `(sum phi * iidLaw n p) * log(1/b) <= n * finKL p q + log 2`. |
| 6b | `Formal.Stats.ChernoffStein.stein_type_two_lower_bound` | Hypotheses of 6a and `eps < 1`, `1 - eps <= sum phi * iidLaw n p`: `exp(-(n * finKL p q + log 2)/(1 - eps)) <= b`. |

Supporting lemmas (not separate results): `mul_log_div_eq`, `neg_log_two_le_negEntropy`,
`binKL_ge_mul_log_inv`.

## Modelling assumptions taken as hypotheses

* Result 6: `q > 0` on all of `alpha` and `0 < b < 1` are hypotheses (absolute continuity and
  non-degenerate type-II error).
* Result 1: the test `phiStar` is supplied (its existence is not part of the theorem).

## Not formalized

The asymptotic Chernoff-Stein theorem (error exponent equals `KL(p||q)`), including achievability;
Chernoff information as the exact Bayes error exponent; any application to attribution.

## Trust

Kernel-checked; no `sorry`, `axiom`, `native_decide`. The axiom audit is generated in
`formal/FormalTests/Axioms.lean` from the catalogue (integrator).
