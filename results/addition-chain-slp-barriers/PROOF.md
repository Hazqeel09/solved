# Addition chains: doubling cap, length floor, binary-method upper bound, and SLP degree cap

## Setting

An *addition chain of length L* is a sequence `a_0 = 1, a_1, …, a_L` of naturals with `a_{k+1} = a_i + a_j` for some `i, j ≤ k` (`i = j` allowed), for each `k < L`. `ℓ(N)` is the least `L` with some chain having `a_L = N`. `⌊log₂N⌋ = Nat.log 2 N` and `ν(N)` is the number of ones in the binary expansion of `N` (the sum of its base-2 digits).

## Results

1. (Doubling cap; textbook) Every chain satisfies `a_k ≤ 2^k` for `k ≤ L`. Lean: `chain_doubling_cap`.
2. (Length floor; Knuth, TAOCP vol. 2, §4.6.3) If a chain of length `L` reaches `N ≥ 1`, then `N ≤ 2^L`, `⌈log₂N⌉ ≤ L`, and `ln N / ln 2 ≤ L`. Hence `ℓ(N) ≥ ⌈log₂ N⌉`. Lean: `chain_log2_floor`.
3. (Non-power-of-two step) If `2^m < N` and a chain of length `L` reaches `N`, then `m+1 ≤ L`. Lean: `non_pow2_extra_step`.
4. (Binary method upper bound; Knuth §4.6.3) For every `N ≥ 1` there is a chain of length `L` ending at `N` with `L + 1 ≤ ⌊log₂N⌋ + ν(N)`, i.e. `ℓ(N) ≤ ⌊log₂N⌋ + ν(N) − 1`. The chain is built by induction (double, and add `1` for an odd step). Lean: `binary_method_chain_length`, with helper `chain_append`.
5. (SLP degree cap; folklore; same induction as 1, no locator claimed) If `d_0 = 1` and `d_{k+1} ≤ d_i + d_j` for some `i,j ≤ k`, then `d_k ≤ 2^k`. This is the degree recursion for products of polynomials; the Lean statement is about such a sequence, not about a model of straight-line programs. Lean: `slp_degree_doubling`.

## Proofs

1. Strong induction: `a_{k+1} = a_i + a_j ≤ 2^i + 2^j ≤ 2^k + 2^k`.
2. Specialize 1 at `k = L`; take logarithms (`Nat.clog_le_iff_le_pow` for the integer form).
3. `2^m < N ≤ 2^L` gives `m < L`.
4. Strong induction on `N`. `N = 1`: the chain `(1)` of length 0. For `N ≥ 2` take a chain for `M = ⌊N/2⌋` of length `L` with `L+1 ≤ ⌊log₂M⌋ + ν(M)`. Appending `a_L + a_L = 2M` gives a chain of length `L+1`; if `N` is odd append further `2M + a_0 = 2M+1`, length `L+2`. Using `⌊log₂N⌋ = ⌊log₂M⌋ + 1` and `ν(N) = N mod 2 + ν(M)`, the length inequality for `N` follows in both cases.
5. Same as 1.

## Novelty and prior work

Known, and not a research contribution. Results 1–4 are textbook (Knuth, TAOCP vol. 2, §4.6.3; Brauer 1939 for asymptotically better upper bounds; sharper lower bounds such as Schönhage 1975, `ℓ(N) ≥ log₂N + log₂ν(N) − 2.13`, are not formalized here). Result 5 is the elementary degree recursion. The repository's original addition-chain line (`results/scholz-finite`, `results/bounded-am-chains`, `results/square-instability`, Lean in `lean/`) deals with addition-multiplication chains, star-chain lifting and exhaustive finite certificates (for example Scholz–Brauer for `n ≤ 59`); it contains deeper chain-specific content. This entry shares only the basic definition and adds nothing to that line. The earlier text of this entry presented `a_k ≤ 2^k` and `ℓ(N) ≥ log₂N` as new "barriers", and `binary_method_ceil`, a log inequality that did not involve chains, as a binary-method bound; both are corrected here. Searches: only the standard references above were consulted; no search for existing Lean formalizations of addition chains was done.

## Verification

Lean module `formal/Formal/Stats/AdditionChain.lean`. Python `solved/addition_chain.py` and `tests/test_addition_chain.py`: an exhaustive iterative-deepening search computes the exact `ℓ(N)` for `N ≤ 70`, compared with the published OEIS A003313 values for `N ≤ 32` and with the bounds `⌈log₂N⌉ ≤ ℓ(N) ≤ ⌊log₂N⌋+ν(N)−1`; the binary-method chain is generated and checked valid for all `N ≤ 2048`; random chains are checked against the cap; actual integer polynomials produced by random straight-line programs have degree at most `2^k`, with equality for repeated squaring; `ℓ(15) = 5 < 6` shows the binary bound is not always attained.

## Scope and limitations

- `ℓ(N) = ⌈log₂N⌉ + o(·)` type results, optimality of the binary method, Brauer's and Schönhage's sharper bounds, and the Scholz–Brauer conjecture are not claimed.
- Chains are finite sequences of naturals; strictly increasing chains are not required (not needed for the bounds).
