# Divisor certificates for nonlinear fractional-linear domains

**Status: research proof draft; independent mathematical review pending.** Automated evidence is scoped below and does not certify the complete argument.

**Claim.** Fix the connected template of [informative-cycles](../informative-cycles/PROOF.md) and its root x. For a balanced component, take every transported vertex value and every executed prefix. The affine guards give a progression P as in [affine-domains](../affine-domains/PROOF.md). For each nonlinear guard (ax+b)/(cx+d), write (c,d)=g(p,q) with p>0 and gcd(p,q)=1. Every admissible root satisfies 0≠px+q dividing pb−qa. For guards with the same (p,q), their denominator divides the gcd G of the absolute values of these nonzero integers. Each such pole therefore covers all feasible roots with at most 2τ(G) candidates, independent of the machine cap. This is an upper bound; a root must still satisfy all prefix guards.

**Proof.** An integral result y satisfies g(px+q)y=ax+b. Multiply by p and subtract a(px+q) to obtain (pg y−a)(px+q)=pb−qa. Invertibility makes the right side nonzero. List the signed divisors d of G for any one pole, form (d−q)/p when integral, intersect with P, and replay every guard. Balance gives all terminal identities, positivity excludes zero divisors, and the retained intermediate guards enforce exact division. The converse follows by executing the paths. The same-pole gcd is only a necessary filter; for example 2x/4 before cancellation still requires x even.

**The prime support of G is inherited.** Let M=(a b; c d) be the integer matrix of the guard, with det M=ad−bc≠0 and (c,d)=g(p,q). Then ad−bc = g(aq−bp), so the integer in the divisor identity is

    pb−qa = −det M / g,

and |pb−qa| divides |det M|. Now track det M along the path. The primitive matrices of a step have determinant ±1 for addition or subtraction of a constant, and ±k for multiplication, division or a terminal map whose positive operand or target is k (for example u↦t−u has matrix (−1 t; 0 1), determinant −1, while u↦t/u has matrix (0 t; 1 0), determinant −t). Composition multiplies determinants. The integer adjugate of M has the same determinant as M (det adj M = (det M)^(2−1)), and dividing an integer matrix by its content c divides its determinant by c². Hence the primes dividing the determinant of a long path product, and therefore of G, lie among the primes of the operands and targets that occur on the path; normalization, division by g and gcds only remove prime factors. Thus one can factor the small primitive operands by gcd with the remaining G instead of factoring a potentially enormous product from a long path. The implementation enumerates divisors of gcd factors through 10^18; larger inherited factors outside its supported range require a separate factorization procedure. Enumeration has output-dependent cost; this is not a polynomial-time bound in the input bit length.

If the progression already has fewer candidates, scanning it is sufficient. If neither scan fits the explicit budget, the transmitted progression plus the complete list of guarded fractional-linear maps still describes the exact domain. A budget cutoff is never an emptiness certificate. Intersect every component guard and combine coincident poles before expanding candidates. [Context only: Cantaloube et al., CP 2026](https://doi.org/10.4230/LIPIcs.CP.2026.11) · [related modular hyperbola counting, distinct setting](https://arxiv.org/abs/1007.1526).


## Setting and results, stated precisely

*Setting.* Template, legality and cap L as in [informative-cycles](../informative-cycles/PROOF.md); the component is balanced (all cycle products are the identity), and guards (a x+b)/(c x+d) with integer entries, ad−bc≠0, and c≠0 are the transported values and executed prefixes that are not affine. Write (c,d)=g(p,q) with g=gcd(c,d), p>0, gcd(p,q)=1.

**Theorem.** For every legal integral root x of the component and every nonlinear guard of this kind: px+q ≠ 0 and px+q divides the nonzero integer pb−qa = −det/g. For guards with the same (p,q), px+q divides the gcd G of their |pb−qa|. Hence the legal roots lie in {(δ−q)/p : δ a signed divisor of G, p | δ−q}, at most 2τ(G) candidates, independent of the cap. This is a necessary filter; each candidate must still pass all prefix guards and the progression P of [affine-domains](../affine-domains/PROOF.md).

The proof is the two lines at the start of the Proof paragraph; the divisor enumeration is capped at 10^18 in the implementation and is explicitly not polynomial-time.

## Novelty and prior work

Status of novelty: **mixed**. The divisor identity (pgy−a)(px+q)=pb−qa is the standard reduction of an integral value of a Möbius map to a divisor condition; the combination of coincident poles by gcd and the inheritance of the prime support from determinants along a path have no earlier treatment found in the search recorded below (the reduction itself is elementary) (related in spirit to counting on modular hyperbolas: Cilleruelo and Garaev, arXiv:1007.1526, study point distributions on modular hyperbolas, a different question; no result of theirs is used). The CP 2026 paper (Cantaloube et al., *Solving the Multiple Constant Multiplication Problem with Constraint Programming*) is cited as context for constraint-programming treatment of shift-and-add computations; a closer relationship (for example that it branches on non-target choices) was not established from the abstract and is not claimed. Search record (2026-12-06): Crossref/DataCite lookups of the cited works, arXiv; no earlier treatment of divisor certificates for fractional-linear AM-template domains found; the search may be incomplete.

## Verification

`solved/poles.py`; `tests/test_poles.py` compares the divisor cover with a replayed full-domain solver on a grid of guard paths at cap 21 (including pole and illegal-prefix cases), plus a 10^18 same-pole gcd case. Finite evidence only.

## Scope and limitations

Not claimed: polynomial time; coverage when the inherited factors exceed the supported factorization range; formalization.
