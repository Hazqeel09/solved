# Sharp counting order for shortest defect-two endpoints

**Status: research proof draft; independent mathematical review pending.** Automated evidence is scoped below and does not certify the complete argument.

**Claim.** In monotone addition–multiplication chains from 1, let δ(n) be minimum length minus the integer level λ(n). Let H₂(N) count distinct n≤N with δ(n)=2. Then H₂(N)=Θ((log log N)⁵). More precisely, at every sufficiently large complete level L, the number of distinct shortest-defect-two endpoints is Θ(L⁴). This is a counting theorem for the full class. It does not list all shortest chains or establish priority over the literature. The five-parameter construction and decoder are executable. [Construction](../../solved/counting.py) · [One-defect precedent](https://doi.org/10.3934/Math.2026667) · [Canonical nonsquare bound and square stability](../seven-nonsquares/PROOF.md).

## Lower bound and explicit inverse

Write Tₖ=2^(2ᵏ). Choose integers 0≤j<i<k, h≥1 and d≥0. Set A=Tₖ, B=Tᵢ, C=Tⱼ and form

    u = A+B,   X = u^(2^(h−1)),   y = X²+C,   n = y^(2^d).

Start with the whole tower prefix through A. Add B, square h times, add C, then square d times. Both additions preserve the level. For the first addition A<u<A². For the second, A^(2^h)≤X²< X²+C <(A²)^(2^h): already A²−u>C and powering gives at least as large a gap. All other writes starting from A are level-increasing squares. The final level is L=k+1+h+d and the witness uses L+2 writes.

To prove shortestness, first observe y is even and strictly between X² and (X+1)² since 0<C<2X+1. In X² the lowest set-bit position is 2^(i+h), while C has its only set bit at position 2^j. X² is not a power of two, so y has at least three bits set. By the published one-defect families, an even nonsquare of defect at most one has at most two set bits. Therefore δ(y)=2, and the square stability of [seven-nonsquares](../seven-nonsquares/PROOF.md) gives δ(n)=2.

These parameter tuples never collide. Extract integer square roots from n while exact to obtain y and d. Now floor(sqrt(y))=X, so subtraction recovers C and its tower index j. The integer u=A+B is nonsquare: its odd part is 1+2^(2^k−2^i) with a positive even exponent since i≥1. This odd part lies strictly between consecutive squares. Thus repeated exact square rooting of X recovers u and h. Its two bit positions uniquely recover k and i. This gives a bijection onto the constructed subfamily.

At fixed L there are Σ from k=2 to L−2 of binom(k,2)(L−k−1) such tuples. Choose i and j among k lower tower indices, then distribute L−k−1 between h≥1 and d≥0. Two applications of the hockey-stick identity give **binom(L,4)**. The constructed count through complete level K is binom(K+1,5).

## Upper bound by charging operand and gap choices

Take any witnessing chain with at most two small steps. After the prefix 1,2,3 or 1,2,4, record each canonical nonsquare together with its preceding gap of successive squares. There are at most seven canonical nonsquares in the whole chain by [seven-nonsquares](../seven-nonsquares/PROOF.md). For a nonsquare from the current greatest term aᵢ, mark G if the preceding recorded square gap is positive and F if the smaller operand index is at most i−6. The final trailing square gap is handled separately.

For every i≥1 let uᵢ=log₂(aᵢ)/2^(i−1). One has 1/4≤uᵢ≤1 along a chain of defect at most two. Maximum growth by squaring makes u nonincreasing; squares preserve it. If G occurs, the penultimate term is the square root of aᵢ. Even the maximal nonsquare aᵢaᵢ₋₁ gives uᵢ₊₁≤(3/4)uᵢ. This uses aᵢ₋₁≥2 after the specified prefix. If F occurs, i≥6. For multiplication the older operand's log divided by 2^i is at most 2⁻⁷, since aⱼ≤2^(2^(j−1)) for j≥1 and log(1)=0. For addition use aᵢ₊₁≤2aᵢ, contributing at most 2⁻⁶ past uᵢ/2. In either case uᵢ₊₁≤uᵢ/2+1/64≤(9/16)uᵢ. Thus an event with both marks pays two factors of 3/4; either single mark pays at least one such factor. Since (3/4)⁵=243/1024<1/4, **the entire chain has at most four marks**, counting coincident marks twice.

At least one operand of every step must be among the three most recent terms. Otherwise, for i≥4 both operands are at most aᵢ₋₃≤2^(2^(i−4)). Their sum and product are no greater than 2^(2^(i−3))≤aᵢ; the tiny initial cases follow directly. At an unmarked near-operand step both indices therefore have only a constant number of choices; a far step has at most O(L) choices since the other index is one of the last three. Each positive square gap has O(L) possible lengths. There are only constantly many choices of nonsquare count, mark positions, binary operation labels, and initial prefix. For a shortest defect-two endpoint on level L the length is fixed at L+2. Once the nonsquares and their gaps have been described, the trailing square count is forced. Thus O(L⁴) descriptions suffice; distinct descriptions can give the same endpoint, which preserves the upper bound.

For arbitrary cutoff N let K=λ(N). Every level below K is complete, yielding at least binom(K,5) constructed endpoints for large K. Summing the per-level upper bound through K gives O(K⁵). Since K differs from log₂ log₂ N by a bounded amount, the claimed asymptotic order follows.

This counts distinct integers in the specified monotone model; it is not a bound on arbitrary arithmetic circuits.


## Expanded upper-bound argument

Let a chain have defect s=2 (two small steps), after the prefix 1,2,3 or 1,2,4, with aᵢ its terms and uᵢ=log₂(aᵢ)/2^(i−1).

1. *Range of u.* At the endpoint r=λ+2 we have a_r ≥ 2^(2^(λ−1)) = 2^(2^(r−3)), so u_r ≥ 1/4. Squares keep u fixed; every write satisfies a_{i+1} ≤ a_i², so u is non-increasing, and u₁=1.
2. *Marks.* A nonsquare write i→i+1 is marked G if the square gap just before it is positive, and F if its smaller operand has index ≤ i−6. If G holds, a_{i−1}=√a_i (so u_{i−1}=u_i) and a_{i+1} ≤ a_i a_{i−1} gives u_{i+1} ≤ (3/4)u_i. If F holds, i≥6; a product with an operand of index j contributes log₂ a_j / 2^i ≤ 2^(j−1)/2^i ≤ 2^(−7) after dividing (and 0 for operand 1), and an addition satisfies a_{i+1} ≤ 2a_i; in both cases u_{i+1} ≤ u_i/2 + 1/64 ≤ (9/16)u_i, using u_i ≥ 1/4. A step with both marks therefore pays (3/4)² and a step with one mark pays at least 3/4. Unmarked writes cannot increase u.
3. *Number of marks.* With m marks counted with multiplicity, 1/4 ≤ u_r ≤ (3/4)^m, and (3/4)^5=243/1024<1/4, so m ≤ 4.
4. *Counting descriptions.* Every nonsquare has at least one operand among the three most recent terms (otherwise both operands ≤ a_{i−3} ≤ 2^(2^(i−4)) and the result is ≤ 2^(2^(i−3)) ≤ a_i, contradicting strict increase; small i are checked directly). An unmarked nonsquare therefore has zero preceding gap and both operand indices within a bounded window: O(1) choices. A marked nonsquare costs O(L) choices for each of its marks (the length of the positive gap for G; the far operand index for F). There are at most seven nonsquares (Corollary 3.1 of Tarek et al. with entry seven-nonsquares), O(1) choices of prefix and operation labels, and the trailing square run is forced by the total length L+2. Hence O(L^m) ≤ O(L⁴) descriptions of shortest-defect-two endpoints at level L; distinct descriptions may give one endpoint, which does not harm an upper bound.

The lower bound (the explicit five-parameter family and its inverse, giving C(L,4) endpoints at complete level L) is as above; its minimality step uses the one-defect classification in the necessary direction ("an even nonsquare endpoint of defect ≤ 1 has at most two binary digits"); the passage from y to n=y^(2^d) uses the square stability of [seven-nonsquares](../seven-nonsquares/PROOF.md), which in turn uses necessity, closure of the list under integral square roots, and sufficiency (every list member has defect ≤ 1) of Theorem 1.2.

## Novelty and prior work

Status of novelty: **mixed**. The counting question for AM-chain endpoints at fixed defect is not treated by Tarek, Bahig and Anwar (AIMS Math. 2026), who classify the zero- and one-small-step cases; their maximal-nonsquare majorant and Corollary 3.1 are used here. Counting results of Θ(L^(2s)) type for integer complexity and addition-chain defects belong to Altman's programme (thesis; arXiv:1409.1627) in different models. Koiran (2004) and Moreira (1997) study the cost of integers with subtraction, a different regime. Search record (2026-12-06): arXiv API/Crossref/web queries for counting of AM-chain endpoints and defects; the full text of Altman's thesis §1.4.1 and §6.2 (which poses AM defect questions but no counting); no earlier counting theorem for AM chains found; a GitHub-oriented web search and a grep of Mathlib (no addition-chain or SLP definitions) found no relevant implementation or formalization beyond generic addition-chain generators and an OEIS-linked program; the search may be incomplete.

## Verification

`solved/counting.py` and `tests/test_counting.py` (inverse uniqueness and the C(L,4) family count by level; the four charged marks on complete sequences; finite evidence); `checks/expected/counting-level10.json`, `counting-level12.json`. Finite evidence only; no proof-assistant formalization.
