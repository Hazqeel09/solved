# Sharp completion and increment bounds from an AM prefix

**Status: research proof draft; independent mathematical review pending.** Automated evidence is scoped below and does not certify the complete argument.

Section 7 of Tarek, Bahig and Anwar asks whether its growth bounds accelerate shortest-chain search and asks about consecutive upper bounds. We give two exact extrema from an arbitrary valid increasing prefix. The second concerns the difference between successive values **on the same chain**. Maximizing each value separately does not in general attain that difference. The hypotheses concern positive integer addition and multiplication with unrestricted retention. [Paper, Theorems 3.1–3.2 and §7](https://doi.org/10.3934/Math.2026667)

**Endpoint theorem.** Suppose the last two values are $k<m$, with $k\ge2$ and $m\le k^2$, as in any valid increasing prefix of length at least two. Prescribe exactly $b$ further canonical nonsquares and $d$ further squares, in any order. Define $E_{-1}=k,\ E_0=m,\ E_{i+1}=E_iE_{i-1}$. The largest attainable endpoint is
$$
M(b,d)=E_b^{2^d}.
$$
It is attained by taking all $b$ nonsquares as products of the two latest values, then taking the $d$ squares.

*Proof.* With last pair $x>y\ge2$ an increasing nonsquare is at most $xy$. Indeed the largest sum is $2x\le xy$, and a nonsquare product uses an operand at most $y$. Inductively the two latest entries after any ordering are bounded above by $E_b^{2^d}$ and $E_{b-1}^{2^d}$. The nonsquare transition follows from multiplication. At a square the old largest becomes the second largest and fits the new bound since $E_b\le E_{b-1}^2$. This holds also for $b=0$ by the prefix hypothesis. The constructive ordering proves sharpness of the endpoint. Specializing to $(k,m)=(2,3)$ or $(2,4)$ recovers the published bounds with their respective initial step counts.

**Consecutive-increment theorem.** After the prescribed $b,d$ steps, take one more step and maximize its increment. Write $F_0=0,F_1=1$ for the Fibonacci sequence.

- If the next step is a square, the answer is $M(b,d)(M(b,d)-1)$.
- If the next step is a nonsquare and $d=0$, the answer is $E_b(E_{b-1}-1)$.
- If the next step is a nonsquare and $d\ge1$, let $Z_j=E_{b-j}^{2^{d-1}}$. The exact answer is
  $$
  \max_{0\le j\le b} Z_j^{F_{j+3}}\left(Z_j^{F_{j+2}}-1\right).
  $$

*Proof.* For last pair $x,y$ the largest next nonsquare increment is $x(y-1)$, increasing in both coordinates and attained by multiplying them. If $d=0$, the greedy products maximize both coordinates simultaneously. Otherwise partition by the number $j$ of nonsquares after the last square. Immediately before that square the head is at most $Z_j$, with equality attainable by the endpoint theorem. The square resets the pair to $Z_j^2,Z_j$ in the maximizing history. Following it by $j$ maximal products gives the Fibonacci exponents by induction. Both coordinates dominate those of every chain in the part. Each part has an attaining history. Taking the maximum proves the formula. For example from $k=2,m=3$ with $b=d=1$, the largest next nonsquare increment is 216, attained via $3,9,27,243$. Following the history attaining the largest endpoint 36 instead gives a next increment of only 180.


## Verification

Finite exhaustive continuations check both sharp extrema, including cases where the largest endpoint and the largest next increment use different histories. [Implementation](../../solved/prefix_growth.py) · [Tests](../../tests/test_prefix_growth.py).


## Proofs in full (expanded)

*Setting.* A *prefix* is a strictly increasing AM chain 1=a₀<…<a_r with r≥2, last two values k=a_{r−1}<m=a_r, so k≥2 and m≤k² (every new value is at most the square of the current head). A *canonical square* writes the square of the current head; every other strictly increasing write is a *canonical nonsquare*.

*Lemma A.* If the last two terms are x>y≥2 then every strictly increasing nonsquare write is at most xy. Proof: a sum is at most 2x≤xy; if both factors equal x the write is the square; otherwise one factor is ≤y and the other ≤x, so the product is ≤xy. ∎

*Lemma B (monotone envelope).* With E₋₁=k, E₀=m, E_{i+1}=E_iE_{i−1} we have E_{i−1}<E_i ≤ E_{i−1}² for all i≥0 (induction: E₀=m≤k²=E₋₁²; E_{i+1}=E_iE_{i−1}≤E_i² because E_{i−1}<E_i).

*Endpoint theorem.* Claim: after any ordering of b canonical nonsquares and d canonical squares, the head is ≤ E_b^(2^d) and the second-largest value is ≤ E_{b−1}^(2^d). Induction on b+d. Start: head m=E₀, runner-up k=E₋₁. Nonsquare from a state bounded by (E_b^(2^d), E_{b−1}^(2^d)): the new head is ≤ the product of the two (Lemma A), i.e. ≤ E_{b+1}^(2^d), and the new runner-up is ≤ the old head, i.e. ≤ E_b^(2^d), the required bound for (b+1,d). Square: the new head is ≤ (E_b^(2^d))², and the new runner-up is the old head E_b^(2^d) ≤ E_{b−1}^(2^(d+1)) by Lemma B (E_b≤E_{b−1}²; for b=0 use m≤k²). ∎ Attained by b products of the two latest values followed by d squares (each product is a nonsquare because its factors are distinct).

*Increment theorem.* The increment of the next write is (new value) − (current head). If the next write is a square the maximal increment is M(M−1) with M=M(b,d) the maximal head. For a nonsquare with last two terms x>y≥2 the increment is at most xy−x=x(y−1), increasing in both x and y and attained by multiplying the two. For d=0 the pair is componentwise bounded by (E_b,E_{b−1}) and attained simultaneously. For d≥1 partition histories by j, the number of nonsquares after the last square (0≤j≤b). Just before that last square the head is ≤ E_{b−j}^(2^(d−1)) =: Z_j (endpoint theorem applied to b−j nonsquares and d−1 squares); the square makes the pair (Z²,Z) (head and runner-up) in the maximizing history, and j later products give the pair (Z^(F_{j+3}), Z^(F_{j+2})) by the Fibonacci recurrence; every history in the part is componentwise dominated by this pair, hence has increment ≤ Z_j^(F_{j+3})(Z_j^(F_{j+2})−1), and equality is attained. Take the maximum over j. ∎ Check of the example: k=2, m=3, b=d=1: j=0 gives 36·5=180, j=1 gives 27·8=216; the maximum 216 is attained via 3,9,27,243 while the history of largest endpoint (36) gives only 180.

*Interpretation.* §7 of Tarek, Bahig and Anwar lists "calculating the difference between the upper bounds of two consecutive elements in an AM-chain"; we read it as the largest increment between consecutive values on one chain, as above. Maximizing both values separately does not attain this difference in general.

## Novelty and prior work

Status of novelty: **mixed**. Known: the endpoint bound for the prefixes (2,3) and (2,4) (Tarek, Bahig and Anwar, AIMS Math. 2026, Theorems 3.1–3.2); the second-largest-value analysis of irredundant AMCs in Saranurak and Jindal (arXiv:1212.2549, Lemmas 22–23) is the same kind of extremal computation in a differently parametrized model (a additions and m multiplications). The generalization of the endpoint bound to an arbitrary valid prefix and the consecutive-increment formula are, as far as we found, not in the literature; they respond to the open problems in §7 of the 2026 paper under our reading of the third problem. Search record (2026-12-06): full text of the 2026 paper; arXiv API and Crossref queries; web search; no earlier treatment found; a GitHub-oriented web search and a grep of Mathlib (no addition-chain or SLP definitions) found no relevant implementation or formalization beyond generic addition-chain generators and an OEIS-linked program; the search may be incomplete.

## Scope and limitations

Positive integer addition and multiplication with unrestricted retention and strictly increasing chains; no subtraction or division (see [signed-growth](../signed-growth/PROOF.md)). The tests are exhaustive over small continuations only (finite evidence).
