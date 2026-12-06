# Infinitely many primitive rays with six nonsquares

**Status: research proof draft; independent mathematical review pending.** Automated evidence is scoped below and does not certify the complete argument.

**Theorem.** For every h≥3 let R=2^h and A=2^R. For each r in {0,1,2,4,…,2^(h−1)}, put B=A+2^r. Then N=A³B⁵ has shortest defect exactly two, admits a shortest chain with six canonical nonsquares, and is not an integer square. For each h this produces h+1 distinct roots of squaring rays all at the same growth level. Across all h the roots remain distinct. Thus the finite-ray description for seven canonical nonsquares in [seven-nonsquares](../seven-nonsquares/PROOF.md) cannot extend unchanged to six. This is a constructive subfamily, rather than a classification of all six-nonsquare chains.

**Construction and length.** Reach A by 1,2,4,16,…,A; every allowable 2^r is present in that prefix. Append B, AB, AB², A²B³ and A³B⁵. The last four values are products of the preceding two. All five new writes are strictly increasing canonical nonsquares, in addition to the initial 1+1. Since A<B<A², we have A⁸<N<A¹³<A¹⁶. The last level is exactly three greater than A's level (the thresholds above A are A², A⁴, A⁸, A¹⁶). Five writes gained three levels, so the witness has defect two.

**Minimality.** Write d=R−r≥4. Then N=2^(3R+5r)(1+2^d)^5. The odd factor 1+2^d is not square: for odd u>1, u²−1=2^d forces u=3 and d=3. Raising a nonsquare to the odd power five preserves an odd prime valuation, so N is nonsquare. Its binary weight is ten. The six coefficients of (1+x)^5 are 1,5,10,10,5,1; each fits within a block of d bits and substitution of x=2^d produces disjoint blocks. Multiplication by a power of two preserves binary weight. By Theorem 1.2 of Tarek, Bahig and Anwar, an even nonsquare endpoint of defect at most one is either a pure power of two or has two binary digits set. The two claims above rule out both cases. Hence the constructed chain is shortest. [Published one-defect classification](https://doi.org/10.3934/Math.2026667)

For a fixed h, increasing r increases N. Increasing h replaces A by A², and the next lower bound exceeds the previous upper bound. Since none of these N is a square, no two lie on the same squaring ray. The stability result of [seven-nonsquares](../seven-nonsquares/PROOF.md) applies to all their iterated squares. These are results for monotone chains from 1.


## Novelty and prior work

Status of novelty: **mixed**. The upper bound on the number of nonsquares and the one-defect classification are due to Tarek, Bahig and Anwar (AIMS Math. 2026, Corollary 3.1 and Theorem 1.2); the explicit two-parameter family and the proof that its members have shortest defect exactly two are not in that paper as far as we found. Search record (2026-12-06): full text of that paper, arXiv/Crossref queries, OEIS A230697 (small values only), web search; no earlier treatment found; a GitHub-oriented web search and a grep of Mathlib (no addition-chain or SLP definitions) found no relevant implementation or formalization beyond generic addition-chain generators and an OEIS-linked program; the search may be incomplete.

## Verification

`solved/seven_steps.py::six_step_witness` and `tests/test_seven_steps.py::test_unbounded_six_step_obstruction_on_representatives` (finite evidence: small h, exact integers). For h=3, r∈{0,1,2,4} an independent computation gives ℓ=9, λ=7 (defect two). The one-defect families are checked independently by `tests/test_am_oracles.py`.

## Scope and limitations

The family is a subfamily; no classification of all six-nonsquare chains is claimed. The minimality proof of the main theorem relies on the external Theorem 1.2 only in its necessary direction (an even nonsquare endpoint of defect ≤1 is a power of two or has exactly two binary digits). The stability remark (iterated squares) quoted from [seven-nonsquares](../seven-nonsquares/PROOF.md) uses both directions of Theorem 1.2. Not formalized.
