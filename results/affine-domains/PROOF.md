# Exact affine root domains in balanced components

**Status: research proof draft; independent mathematical review pending.** Automated evidence is scoped below and does not certify the complete argument.

**Claim. Written proof, exact implementation and finite differential checks.** Use the model of [informative-cycles](../informative-cycles/PROOF.md). Assume every cycle product is the projective identity. For the chosen root x, require the transported value of every vertex and every *executed prefix* on both sides of every observation to be affine over the rationals. Then the full feasible integral root domain is either empty or a single residue class intersected with an integer interval. It has a representation of constant cardinality in integers, even if it contains billions of possible values.

**Proof.** The tree gives every vertex as a function of x. Balance enforces each remaining observation as a rational identity. Represent each requested affine value, including the root and intermediate prefixes, as (a x+b)/d with d>0. Invertibility gives a≠0. Legal bounded arithmetic requires d ≤ a x+b ≤ Ld and a x+b ≡ 0 mod d. These are necessary. They are sufficient: each path operation agrees with its rational value at these integers. All actual operands are positive, so every executed division has nonzero divisor and integral quotient. The terminal operation gives its specified positive integer, so it too executes legally. Checking prefixes matters even when two exact divisions cancel algebraically.

Intersect the derived integer intervals, reversing inequalities for negative slopes. If the current congruence is x=r+m k, substitute it into a x+b ≡ 0 mod d. A solution exists iff gcd(a m,d) divides −(a r+b). Extended modular inversion yields one residue of k modulo d/gcd(a m,d). This merges noncoprime as well as coprime constraints. Intersect the resulting progression with the common interval. Each merge is polynomial in the bit length of the template and coefficients. The modulus can grow numerically as large as a product of input moduli, but its bit length is bounded by their summed bit lengths.

**Example.** With labels linked by x/6−y=1 and x/4−z=1, the positive feasible roots up to 10^18 are 12,24,…,999999999999999996. Adding a requirement that (x+1)/2 be integral makes the domain empty. The implementation returns an exact Python range. A nonlinear prefix or an informative cycle returns an explicit unsupported status for this particular compression. If a root value is selected from the range, all its dependent values are uniquely determined by the tree. This describes numerical assignments; execution in a chosen storage model is an additional question. [Code](../../solved/affine.py) · [Differential checks](../../tests/test_affine.py)


## Setting and result, stated precisely

*Setting.* The template, legality and cap L are those of [informative-cycles](../informative-cycles/PROOF.md). Assume every cycle product is the projective identity (a balanced component) and fix a connected component with root x. A step is *affine-preserving* if it adds or subtracts a known constant, multiplies by a known positive constant, or divides by a known positive constant (exactly); the reciprocal map u↦t/u is not affine-preserving. The hypothesis of the theorem is that the transported value of every vertex, and every executed prefix on both sides of every observation, is an affine function (a x+b)/d of the root with a≠0, d>0, a,b,d integers.

**Theorem (affine domain).** Under this hypothesis the set of legal integral roots x is empty or equals {x ≡ r mod m} ∩ [lo, hi] for integers r, m≥1, lo, hi computable from the affine data; the data (r,m,lo,hi) has constant size in the number of roots. (New-looking only as packaging; see Novelty.)

The proof above is complete under that hypothesis; the only non-routine step is the congruence merge, whose correctness is: with x=r+mk the condition a x+b≡0 (mod d) is a m k ≡ −(a r+b) (mod d), solvable iff g=gcd(am,d) divides a r+b, and then k lies in one residue class modulo d/g (a standard linear-congruence fact, e.g. via the extended Euclidean algorithm).

## Novelty and prior work

Status of novelty: **known** (re-derivation). The ingredients are gain-graph balance (Zaslavsky, *Biased graphs. I. Bias, balance, and gains*, JCTB 1989), solving systems of linear congruences / Chinese remaindering with non-coprime moduli, and interval intersection; all are textbook (for example Niven, Zuckerman and Montgomery, *An Introduction to the Theory of Numbers*, the chapter on linear congruences). No novelty claim. Search record (2026-12-06): Crossref/web search for the cited paper only; no search for earlier constraint-solver implementations was carried out; the search may be incomplete.

## Verification

`solved/affine.py`; `tests/test_affine.py` (finite differential checks of the progression against the replayed full-domain solver at small caps, and the worked 10¹⁸ example). Finite evidence only.

## Scope and limitations

Not claimed: any statement when a prefix is nonaffine (the implementation reports an unsupported status), a polynomial-time claim beyond the bit-length remark for the congruence merge, a storage-model statement, or formalization.
