# Speculative sampling: losslessness, acceptance rate, tokens per round, speedup model

## Setting

- Finite vocabulary `{1..V}`, target distribution `p` and draft distribution `q` (`p, q >= 0`, each summing to 1). `q` may vanish at some tokens; no positivity of `q` is assumed.
- One speculative-sampling step (one token position, given a fixed prefix): draw `X ~ q`; accept `X` with probability `a(X) = min(1, p(X)/q(X))`; if rejected, draw the output from the residual `r(x) = (p(x) - q(x))^+ / sum_y (p(y) - q(y))^+`. The output law is computed by the law of total probability:
  `P(out = x) = q(x) a(x) + R r(x)`, `R = sum_y q(y)(1 - a(y))` (the probability that the draft is rejected). The joint probability space of the sampler is not constructed in Lean; the total-probability expression is the definition (`outputProb`).
- Modelling assumption (MA1, i.i.d. acceptance): each of the `gamma` draft positions of a round is accepted independently with the same probability `alpha`, and a round stops at the first rejection. This is the assumption of Leviathan et al. (Sec. 3.1); in reality acceptance depends on the prefix.
- Modelling assumption (MA2, cost model): one round costs `gamma c + 1` units of one target forward pass (`gamma` draft passes of relative cost `c > 0`, one target pass), and the speedup is `S(gamma) = E[tokens per round] / (gamma c + 1)`. This is a definition of the model (Leviathan et al., Theorem 3.8), not a derived wall-clock law.

## Results

1. (Losslessness; Leviathan et al. 2023, Appendix A.1; Chen et al. 2023, Theorem 1.) For all such `p, q` and every token `x`: `P(out = x) = p(x)`. `Formal.Stats.SpecDecode.spec_rejection_lossless`.
2. (Acceptance rate; Leviathan et al. Lemma 3.3, Theorem 3.5, Corollary 3.6.) `sum_x q(x) min(1, p(x)/q(x)) = sum_x min(p(x), q(x))` (`Formal.Stats.SpecDecode.spec_accept_rate`) and `sum_x min(p(x), q(x)) = 1 - (1/2) sum_x |p(x) - q(x)|` (`Formal.Stats.SpecDecode.spec_accept_tv_identity`); hence the acceptance probability is `1 - TV(p, q)`.
3. (Expected tokens per round; Leviathan et al. Eq. (1).) Under MA1, the expectation over all `2^gamma` accept/reject patterns (product weights `alpha^{#accepted}(1-alpha)^{#rejected}`) of the number of tokens `leadAccepted + 1` emitted by the round equals `sum_{k=0}^{gamma} alpha^k` for every real `alpha` (`Formal.Stats.SpecDecode.spec_tokens_pattern_expectation`, with `Formal.Stats.SpecDecode.sum_acceptWeight` showing the weights sum to 1). The first-step recursion `tokensPerRound` (`E_0 = 1`, `E_{g+1} = (1 - alpha) + alpha (1 + E_g)`) gives the same value (`Formal.Stats.SpecDecode.spec_tokens_first_step`); for `0 <= alpha < 1` this equals `(1 - alpha^(gamma+1))/(1 - alpha)`, which is `< 1/(1 - alpha)` when `alpha > 0` (`Formal.Stats.SpecDecode.spec_expected_tokens`).
4. (Cost-model speedup; MA2.) Under MA2, for `alpha != 1`, `c >= 0`: `specSpeedup alpha c gamma = (1 - alpha^(gamma+1)) / ((1 - alpha)(gamma c + 1))` (`Formal.Stats.SpecDecode.spec_speedup_eq_closed_form`). For `0 < alpha < 1`, `c > 0`: `S(1) > 1 iff c < alpha`, and `S(gamma) < 1/((1 - alpha)(gamma c + 1))` (`Formal.Stats.SpecDecode.spec_speedup_crossover`; cf. Leviathan et al. Corollary 3.9).
5. (Draft-length rule; elementary algebra of MA2.) For `0 < alpha < 1`, `c > 0`: `S(gamma) < S(gamma + 1) iff c (1 - alpha^(gamma+1)) < (1 - alpha) alpha^(gamma+1) (gamma c + 1)` (`Formal.Stats.SpecDecode.spec_draft_gain_rule`).
Auxiliary: the pointwise identity `q(x) min(1, p(x)/q(x)) + (1 - alpha)(p(x) - q(x))^+/(1 - alpha) = p(x)` for `q > 0`, `alpha < 1` (`Formal.Stats.SpecDecode.spec_accept_residual_pointwise`) is an ingredient of Result 1, not the lossless theorem.

## Proofs

1. Let `m(x) = (p(x) - q(x))^+`, `Z = sum m`. Since `q a = min(p, q)` (for `q(x) = 0` both sides are `0` because `p >= 0`; for `q(x) > 0` check `p <= q` and `p > q` separately), `R = sum q - sum min(p, q) = 1 - sum min(p, q)`. Since `min(p, q) + m = p` pointwise, `Z = sum p - sum min(p, q) = 1 - sum min(p,q) = R`. Hence `P(out = x) = min(p(x), q(x)) + Z m(x)/Z`. If `Z > 0` this is `min + m = p(x)`. If `Z = 0`, every `m(x) = 0` (nonnegative terms of a zero sum), `R = 0`, and the output is `min(p(x), q(x)) = p(x) - m(x) = p(x)`.
2. The first identity is `q a = min(p, q)` summed. The second uses `min(p,q) = (p + q - |p - q|)/2` and `sum p = sum q = 1`.
3. Induction on `gamma`, splitting the first draft position (`Fin.cons`): rejected (weight `1-alpha`) gives one token, accepted (weight `alpha`) adds one token to the remaining `g` positions, so `E_{g+1} = 1 + alpha E_g` and `sum_{k=0}^{g+1} alpha^k = 1 + alpha sum_{k=0}^{g} alpha^k`. The closed form follows from `(1 - alpha) sum_{k<=g} alpha^k = 1 - alpha^(g+1)`; strictness is `alpha^(g+1) > 0`.
4. Rewrite `E` with Result 3 and clear denominators. For `gamma = 1`: `(1 - alpha^2) > (1 - alpha)(c + 1) iff 1 + alpha > c + 1`. The ceiling is `alpha^(gamma+1) > 0`.
5. Cross-multiplying, `S(g+1) - S(g)` has the sign of `(1 - alpha)((1 - alpha) alpha^(g+1)(gc + 1) - c(1 - alpha^(g+1)))`, as verified by `ring` in Lean.

## Novelty and prior work

Known. Results 1 to 4 appear in Leviathan, Kalman, Matias (2023) and Chen et al. (2023) (see citations above); Result 5 is elementary algebra of their Theorem 3.8; the content here is a finite-vocabulary Lean formalization with the i.i.d. and cost-model assumptions made explicit. No novelty is claimed.

## Verification

Lean module `formal/Formal/Stats/SpecDecode.lean`. Python (`solved/spec_decode.py`, `tests/test_spec_decode.py`): exact `Fraction` enumeration of all sampler paths for random small vocabularies (including `q = 0` where `p > 0`, `p = q`, disjoint supports); enumeration of all `2^gamma` accept patterns against the geometric sum; rejection of negative draft entries and length mismatches; random check of the draft-gain iff; input validation.

## Scope and limitations

One token position given a fixed prefix; losslessness of a whole sequence follows by applying it at each position and is not formalized. The accepted-token model (MA1) and cost model (MA2) are assumptions; no hardware speedup is claimed. Tree/batch variants and sampling temperature/top-p adjustments are out of scope. The Lean output law is the total-probability expression, not a constructed measure.
