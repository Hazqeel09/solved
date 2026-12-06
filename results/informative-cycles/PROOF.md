# At most two assignments from an informative arithmetic cycle

**Status: research proof draft; independent mathematical review pending.** No proof-assistant formalization is claimed. Python tests are finite evidence; they do not certify the argument.

## Setting

Fix a finite positive value cap L. A *template* consists of unknowns x₁,…,x_v (the value of a chosen write each), and a finite list of *observations*, one multigraph edge each, of the form

    A(xᵢ) ∘ B(xⱼ) = t,        ∘ ∈ {+, −, ×, ÷}.

Each *arm* A, B is a fixed finite sequence of steps "add a constant", "subtract from / by a constant" (ordered), "multiply by a positive constant" and "ordered exact division by / of a positive constant", with positive known side operands; an arm may be empty. The terminal t is a specified positive integer. Self-loops (i=j), parallel edges and equal numerical values at different unknowns are allowed.

A *legal assignment* gives every unknown a positive integer ≤ L such that, for every observation, every executed arm prefix, every division and the terminal operation stay positive integers ≤ L (divisions exact), and the terminal equals t. Constants must be available where used. Equalities between two unknown arm values with no specified terminal are outside the model.

*Transport maps.* Over the projective line P¹(ℚ) each edge i→j gives an invertible Möbius map E (the terminal map: t−u, u−t, t/u or u/t for the left-arm value u, conjugated by the arm maps; additions of a constant, multiplication by a positive constant and the reciprocal with positive numerator have nonzero determinant, and so do compositions and inverses). For a connected component choose a root r and a spanning tree; the tree path gives Pᵢ with xᵢ = Pᵢ(x_r) for the tree. For every edge i→j the *cycle product* is Cₑ = Pⱼ⁻¹ E Pᵢ (identity on tree edges). A cycle is *informative* if Cₑ is not the identity of P¹(ℚ).

## Results

**Theorem 1 (at most two roots).** Let a connected component of a template have at least one informative cycle Cₑ. Then the component has at most two legal values of the root x_r, hence at most two legal assignments, independent of the length of the arms and the number of unknowns. For each admissible root the tree determines all other unknowns. (Attribution: gain-graph balance, Zaslavsky 1989; fixed points of Möbius maps are classical (Ahlfors, *Complex Analysis*, Ch. 3, linear fractional transformations); the packaging for exact positive-integer arithmetic is a re-derivation. See Novelty.)

**Theorem 2 (soundness and completeness of the enumeration).** Enumerating the at most two integral roots of the fixed-point equation of every informative cycle, intersecting, propagating along the tree and replaying every intermediate under positivity, the cap and exact division returns exactly the legal assignments.

**Proposition 3 (a component with only identity cycles).** Such a component may still have arithmetic restrictions; it needs a separate anchor or root domain, and its legal assignments can be numerous (Examples).

## Proofs

*Theorem 1.* A legal assignment x satisfies every observation as a numerical identity, in which no intermediate is 0 or ∞ (all values are positive integers). Hence along the tree xⱼ = Pⱼ(x_r) and for every edge i→j the observation says Eᵢⱼ(xᵢ)=xⱼ, i.e. Pⱼ⁻¹EPᵢ (x_r) = x_r, as an identity of finite rational numbers. So x_r is a finite fixed point of Cₑ. Write Cₑ(x)=(a x+b)/(c x+d), ad−bc≠0. A finite fixed point satisfies c x² + (d−a) x − b = 0. This polynomial is identically zero iff c=0, d=a, b=0, i.e. iff the matrix is scalar, i.e. iff Cₑ is the identity of P¹. For an informative cycle the polynomial is nonzero of degree ≤ 2, so it has at most two rational roots. For each root the tree path determines every other unknown.

*Theorem 2.* Every legal assignment is among the candidates by Theorem 1 (candidate roots are the integral roots in [1, L] of the quadratic of one informative cycle; roots of other informative cycles intersect). Candidates are then replayed: every returned assignment is checked for each observation, each arm prefix, positivity, cap and exact division, so it satisfies the numerical observations and is legal; no legal assignment is discarded because the replay is exactly the legality definition.

*Proposition 3.* Examples below.

*Cost remark (not part of the theorem, not proved here in detail).* Matrix entries grow at most additively in the bit lengths of the path operands up to a constant per matrix product, so computing the cycle products is polynomial in the encoded template size; finding the topology and decoding a physical schedule are separate costs.

## Examples (the quantifiers cannot be weakened)

- x+y=5 and xy=6 allow exactly the two ordered tuples (2,3) and (3,2): the bound two is attained.
- Two parallel copies of x+y=L (cycle product identity) admit L−1 ordered assignments: a cycle without informativeness gives no bound, so "connected with a cycle" is not enough.
- x→2/x→2/(2/x): rational simplification gives x, yet x=3 is illegal at the first division. A uniquely determined value can still be impossible to produce from the live registers.

## Physical corollary (model-dependent)

Take any improving finite-register program in this family, with fixed entry state, destination mapping for outgoing live values and required target visits, and include every unknown value site covered by the claim. Filtering those sites by their corresponding projected menu retains that very program and its instruction count; the menu is complete for these sites and this fixed template. The numerical solver alone supplies neither a source of a helper nor a register assignment. Free writes or unobserved helpers need their own model. A witnessed chain can supply a helper only if its seed is live and the chain's operations and scheduling costs are included.

## Novelty and prior work

Status of novelty: **known**. Every ingredient is classical: balance of gain graphs (Zaslavsky, *Biased graphs. I. Bias, balance, and gains*, J. Combin. Theory Ser. B 47 (1989) 32–52: a cycle is balanced when its gain product is the identity, and balance is checked on a spanning tree) and the two-fixed-point property of non-identity Möbius transformations (any complex analysis text). The only contribution is the packaging for exact positive-integer arithmetic observations and the explicit legality replay. No novelty claim is made. Search record (2026-12-06): Crossref and web searches for the Zaslavsky reference; no search for earlier uses of this exact packaging in constraint solvers was carried out; the search may be incomplete.

## Verification

`solved/cycles.py` (with `solved/rational.py`); `tests/test_math.py` compares the solver with an exhaustive Fraction oracle over all pairs of two-edge templates with paths from a fixed menu at cap 5, checks the two-root and the parallel-edge counterexample (L−1 = 8 assignments at cap 9), input validation, and a large-value case. Finite evidence only.

## Scope and limitations

Not claimed: any bound for components with only identity cycles; any complexity bound for finding the topology or decoding schedules; priority over the cited classical facts; formalization.
