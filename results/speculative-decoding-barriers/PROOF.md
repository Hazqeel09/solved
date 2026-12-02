# Lossless Speculative Decoding Preservation, Acceptance-TV Duality, and Speedup Ceilings

## Problem Statement

Establish five exact speculative-decoding and rejection-sampling theorems:

1. **Exact Lossless Speculative Rejection Identity.** Accepting draft token $x$ drawn from $q(x) > 0$ with probability $\min(1, p(x)/q(x))$ and resampling rejected tokens from $r(x) = \max(0, p(x) - q(x))/(1 - \alpha)$ ($\alpha = \sum_x \min(p(x), q(x)) < 1$) reproduces the exact target marginal $p(x)$ identically for every token $x$, with $\sum_x r(x) = 1$.
2. **Acceptance-Probability vs. Total-Variation Duality.** $\sum_x \min(p(x), q(x)) = 1 - \frac{1}{2}\sum_x |p(x) - q(x)| = 1 - \mathrm{TV}(p, q)$.
3. **Expected Accepted Tokens per Speculative Round.** For acceptance rate $\alpha \in [0, 1)$ and draft length $\gamma \in \mathbb{N}$, $\sum_{k=0}^\gamma \alpha^k = (1 - \alpha^{\gamma+1})/(1 - \alpha) < 1/(1 - \alpha)$.
4. **Exact $\gamma = 1$ Speculative Speedup Crossover Wall.** Wall-clock speedup $S(\gamma) = (1 - \alpha^{\gamma+1})/((1 - \alpha)(\gamma c + 1))$ beats autoregressive decoding at $\gamma = 1$ if and only if $c < \alpha$.
5. **Exact Marginal-Gain Draft-Length Stopping Rule.** Extending draft length from $\gamma$ to $\gamma + 1$ strictly increases speedup $S(\gamma) < S(\gamma + 1)$ if and only if $c(1 - \alpha^{\gamma+1}) < (1 - \alpha)\alpha^{\gamma+1}(\gamma c + 1)$.

## Literature Context

- Y. Leviathan, M. Kalman, and Y. Matias (2023), *Fast Inference from Transformers via Speculative Decoding*, <https://arxiv.org/abs/2211.17192>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [SpecDecode.lean](../../formal/Formal/Stats/SpecDecode.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [spec_decode.py](../../solved/spec_decode.py); tests: [test_spec_decode.py](../../tests/test_spec_decode.py).
