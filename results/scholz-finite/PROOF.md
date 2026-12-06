# Star-chain lifting and finite Scholz–Brauer certificates

**Status: finite verification.** The upper-bound lifting lemma below is classical and proved
here in full. The finite computation covers `n = 1,…,59` and is a regression check of the
code, not new evidence about the Scholz–Brauer conjecture.

## Setting

An *addition chain* for `n` is a sequence `1 = a₀ < a₁ < … < a_r = n` in which each `a_i`
(`i ≥ 1`) is `a_j + a_k` for some `j, k < i`. `ℓ(n)` is the least `r`. It is a *star chain*
(Brauer chain) if `a_i = a_{i-1} + a_k` for some `k < i` always; `ℓ*(n)` is the least length of a
star chain. Clearly `ℓ(n) ≤ ℓ*(n)`.
The **Scholz–Brauer conjecture** (Scholz 1937) is `ℓ(2ⁿ − 1) ≤ n − 1 + ℓ(n)` for all `n ≥ 1`.

## Results

1. **Brauer's lifting lemma** (Brauer 1939; Knuth, TAOCP vol. 2, §4.6.3).
   For every `n ≥ 1`, `ℓ(2ⁿ − 1) ≤ n − 1 + ℓ*(n)`. Hence the conjecture holds whenever
   `ℓ(n) = ℓ*(n)`.
2. **Finite check** (this entry). For every `n` with `1 ≤ n ≤ 59`, an exhaustive search gives
   `ℓ(n) = ℓ*(n)`, and the lifted chain for `2ⁿ − 1` computed from a shortest star chain is a
   valid addition chain of length `n − 1 + ℓ(n)`.

## Proofs

**Result 1.** Let `1 = a₀ < … < a_r = n` be a star chain, `a_i = a_{i-1} + b_i` with `b_i = a_k`
for some `k < i` (so `b_i ∈ {a₀,…,a_{i-1}}`). Put `M(m) = 2^m − 1`. We build a chain containing
`M(a_i)` for every `i`, by induction on `i`. For `i = 0`, `M(1) = 1` is the start. For `i ≥ 1` we
have `M(a_i) = 2^{b_i}·M(a_{i-1}) + M(b_i)`. Starting from `M(a_{i-1})` take `b_i` doublings
(each is a sum of an element with itself), reaching `2^{b_i} M(a_{i-1})`, then add `M(b_i)`
(already in the chain because `b_i = a_k` with `k < i`). This uses `b_i + 1` writes.
The total is `Σ_{i=1}^{r} (b_i + 1) = (a_r − a₀) + r = (n − 1) + r`, because `Σ b_i = Σ (a_i − a_{i-1}) = n − 1`.
Choosing a shortest star chain gives `ℓ(2ⁿ−1) ≤ n − 1 + ℓ*(n)`. ∎

**Result 2.** `checks.classical.shortest_chain(n)` (all chains) and
`shortest_chain(n, star=True)` (star chains only) are iterative-deepening searches over strictly
increasing chains with an admissible growth bound. For `n ≤ 59` they return chains of the same
length, and `mersenne_chain` builds the lifted chain whose length `n − 1 + ℓ*(n)` and last
value `2ⁿ − 1` are checked, as is the fact that every lifted value is a sum of two earlier
values. All values are exact integers. The stored certificate is `checks/expected/classical.json`
(key `scholz_range`), compared by `python -m scripts.check_certificates`.

## Independent oracle and tests

`tests/test_classical.py` compares `shortest_chain(n)` with the published table of OEIS A003313
(shortest addition-chain length) for `n ≤ 100`, transcribed into the test; checks the lift on
small cases and rejects non-star input (`mersenne_chain([1,4])` raises `ValueError`).

## Novelty and prior work

Novelty: **known**. Nothing in this entry is new.

* Scholz posed the problem in 1937 (as cited by Brauer and Knuth); Brauer, *On addition chains*, Bull. AMS 45 (1939) 736-739
  (DOI 10.1090/S0002-9904-1939-07068-7), proved the star-chain lifting.
* Knuth, *The Art of Computer Programming*, vol. 2, 3rd ed., §4.6.3, is the standard treatment
  of addition chains and the Scholz–Brauer problem (not re-read for this entry). Wikipedia
  ("Addition chain") reports `ℓ(n) = ℓ*(n)` for all `n < 12509` and that 12509 is the
  smallest `n` with `ℓ*(n) > ℓ(n)`; the equality is therefore classical for the range here.
* Hansen's generalization of Brauer chains (W. Hansen, J. reine angew. Math. 202 (1959), as cited by additionchains.com; not re-read) gives the conjecture for all Hansen numbers.
* Clift, *Calculating optimal addition chains*, Computing 91 (2011) 265-284
  (DOI 10.1007/s00607-010-0118-8), computed optimal chains for all `n ≤ 2³²`. The page
  [additionchains.com/ScholzBrauer](https://www.additionchains.com/ScholzBrauer.html) states the
  conjecture is verified for all `n < 5784689`, the first non-Hansen number (assuming no
  programming errors), and the Wikipedia article reports equality `ℓ(2ⁿ−1) = n − 1 + ℓ(n)`
  verified by Clift for `n ≤ 64`. The primary paper was not accessible in full text for this
  entry, so these ranges are quoted from the two secondary pages.
* The Scholz conjecture has also been formalized as an open statement in the
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ScholzConjecture.lean)
  repository.

The range `n ≤ 59` is therefore far inside what is known. The entry exists to certify the
lifting construction with exact integers, nothing more.

## Scope and limitations

* No statement beyond `n ≤ 59` is verified here; the conjecture itself is not claimed.
* The lower bound `ℓ(2ⁿ−1) ≥ n − 1 + ℓ(n)` is not addressed and is not part of the conjecture.
* The check does not use or reprove any large-scale computation by Clift.
