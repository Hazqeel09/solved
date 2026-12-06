# Directed recovery from monotone polynomial intervals

**Status: research proof draft; independent mathematical review pending.** Lean proves the abstract signed-transport uniqueness theorem
(`SolvedDirected.unique_assignment`, with `SolvedDirected.compose_order`, `SolvedDirected.run_order`, `SolvedDirected.run_realizes`, `SolvedDirected.agreement_along_path` and `SolvedDirected.negative_closed_agreement`).
The polynomial gap certificates, the reconstruction algorithm and the bit-complexity analysis below are written proofs with exact finite differential tests; they are not formalized.

## Setting

A finite nonempty set of variables; each `x_i` ranges over a positive integer interval `[m_i, M_i]`. Each observation `e = (i, j)` specifies

    L_e ≤ F_e(x_i, x_j) ≤ U_e,     F_e(x, y) = Σ c_{pq} x^p y^q,

with nonnegative integer coefficients and exponents. Coefficients, exponents, domain bounds and observation bounds are binary encoded. Zero polynomials, loops and parallel observations are allowed. Negative coefficients and divisions are outside this
representation. Write `w_e = U_e − L_e`.

## Results

1. **Gap certificate** (Section 1). If `Δ_y(e) := F_e(m_i, m_j + 1) − F_e(m_i, m_j) > w_e`, then for every fixed `x_i` in its domain at most one `x_j` is feasible for `e`; this defines a directed arc `i → j`.
2. **Antitone transport** (Section 2). Every feasible pair `(a, b)` of a certified arc satisfies `b = T_e(a)`, with `T_e` non-increasing.
3. **Uniqueness** (Section 3, Lean: `SolvedDirected.unique_assignment` for the abstract transport system). If every vertex is reachable along certified arcs from a seed (a variable fixed by its domain or by a certified univariate observation) or from a vertex on an
   odd directed closed walk, the system has at most one assignment, also for disconnected systems.
4. **Complete reconstruction** (Section 4). On that class the algorithm returns the unique assignment or proves infeasibility; outside it, it returns *undetermined*, which is not a feasibility claim.
5. **Complexity** (Section 5). The covered class is decided in `O(V B² + E B + E)` polynomial-evaluation calls, `B` the maximal bit length of the integer domains, hence in polynomial bit complexity even with binary-encoded exponents.

The proofs are in Sections 1-6 below.

## 1. A directed functional certificate

Put wₑ=Uₑ−Lₑ. The smallest unit increment in y over the domain is

    Δᵧ = Fₑ(mᵢ,mⱼ+1) − Fₑ(mᵢ,mⱼ).

All coefficients are nonnegative, so this increment is nondecreasing in each input. If **Δᵧ>wₑ**, every fixed x permits at most one feasible y. Any two different integer y values differ by at least one unit, changing F by more than the entire observation interval. Create a directed arc i→j for this certificate. The reverse direction uses Δₓ and is checked independently.

For F(x,y)=xy, the arc i→j requires only wₑ<mᵢ. The old two-sided requirement imposed this in both directions. For F(x,y)=x+100y, any width below 100 certifies i→j even when the reverse direction is not functional.

The strict comparison is necessary for this local guarantee. For F(x,y)=100y and a fixed x, the interval [100,200] contains both y=1 and y=2 at width Δᵧ=100. The condition is sufficient, not necessary, for a particular constraint to be functional.

## 2. Exact antitone transports

For each certified arc i→j and source value a, define Tₑ(a) as the largest b∈[mⱼ,Mⱼ] with Fₑ(a,b)≤Uₑ. If there is no such b, set Tₑ(a)=mⱼ. Since F is nondecreasing in its first coordinate, Tₑ is non-increasing: it is an antitone map. For the abstract formal theorem, extend this map to all natural inputs by first clamping the source to its domain. This preserves order and agrees on every legal assignment.

Every feasible pair (a,b) has b=Tₑ(a). Indeed, Δᵧ>wₑ implies Fₑ(a,b+1)>Uₑ whenever b+1 is in the domain. Thus no larger candidate passes the upper bound. The definition is total and clamped, but a clamped candidate can violate the lower bound or even the upper bound. Every recovered observation is therefore checked explicitly.

A monotone binary search evaluates Tₑ in O(B) polynomial comparisons, where B bounds the bit lengths of the integer domains. If F is affine in its destination variable, F(a,b)=A(a)b+C(a), use the exact quotient floor((Uₑ−C(a))/A(a)), clamped to the destination interval. A certified direction has A(a)>0. This includes ordinary product transport and avoids a second binary search in that case.

## 3. Seeds, directed cycles and uniqueness

A seed is a variable fixed by its domain, or uniquely determined by a certified univariate observation. An observation independent of its source gives a constant transport and can supply a seed. A self-observation F(xᵢ,xᵢ) is treated as G(xᵢ)=Σcₚq xᵢ^(p+q); the diagonal increment can be stronger than either separate-coordinate increment. For example 3≤x²≤5 on [1,3] has the unique solution x=2, certified by diagonal gap three even though the separate increments of xy at (1,1) are only one.

**Uniqueness theorem.** Suppose every vertex is reachable along certified arcs from either a seed or a vertex lying on an odd directed closed walk. Then the full observation system has at most one assignment.

An odd composition of antitone transports is antitone. Any feasible value at the walk's starting vertex is a fixed point of that composition. An antitone map on an integer interval has at most one fixed point: if a<b were both fixed, antitonicity would give b≤a. Thus the walk fixes at most one root value. Directed functional propagation fixes at most one value at every reachable vertex. Seed values agree across any two feasible assignments, so the coverage condition proves the theorem, including disconnected systems.

More generally, allow individual transports to be monotone or antitone. A closed walk with an odd number of antitone arcs has the same property. The Lean theorem `unique_assignment` proves this signed version from explicit path coverage, transport equations, order hypotheses and seed equalities. [Formal source](../../lean/DirectedRecovery.lean). It does not assume or prove these hypotheses for arbitrary user-supplied functions.

## 4. Complete reconstruction on the covered class

Compute the functional graph and its strongly connected components. Propagate domain and univariate seeds. In each still-unassigned component, search the two parity copies of its directed graph for a path from (r,0) to (r,1). This yields an odd closed walk rooted at r, of length at most twice the component size minus one.

If an odd closed walk exists elsewhere in that strongly connected component, one exists at r: take paths to and from its base, and compare the closed walk with and without the odd excursion. Their lengths have opposite parity. Thus testing one root per component is sufficient.

For each resulting walk, compose the transports into H. The predicate H(a)≥a is monotone decreasing in a. Binary search for its largest satisfying argument. If it is not a fixed point, no feasible assignment exists. Otherwise propagate that root along all outgoing arcs. Conflicting assigned values or a violated fully determined observation prove infeasibility. Finally verify every observation before returning a complete tuple.

Under the coverage condition, this procedure returns the unique solution or proves infeasibility. Outside it, the implementation may still prove an immediate contradiction, but otherwise returns **undetermined** with the values forced by the available certificates. Undetermined does not mean feasible, nonunique or unsatisfiable. These are numerical recovery results; they supply no minimum-cost arithmetic program for constructing the recovered values.

## 5. Polynomial bit complexity with binary-encoded degrees

A direct evaluation of x^p can have exponentially many bits in the encoding length of p. The algorithm only needs comparisons with finite observation bounds, so it evaluates nonnegative expressions with saturation at K=Uₑ+1. For nonnegative additions and multiplications, saturating inputs and then the result gives exactly the saturated full result. Binary exponentiation therefore computes min(x^p,K) in O(log(p+1)) capped arithmetic operations.

The increment test must not subtract independently saturated powers. For Dₙ=(b+1)^n−b^n, maintain Pₙ=b^n, Qₙ=(b+1)^n and Dₙ. Binary exponentiation uses the positive identities

    D₂ₙ = Dₙ(Pₙ+Qₙ),
    D₂ₙ₊₁ = (b+1)D₂ₙ + P₂ₙ.

All three quantities can be saturated after each operation. Starting at P₀=Q₀=1 and D₀=0 proves the recurrence by induction. Multiplying each increment by its other monomial factors and summing gives the coordinate gap, capped at wₑ+1. Every intermediate has polynomially bounded bit length. The same reasoning validates saturated slope and offset evaluation for affine transports: if either exceeds Uₑ, every positive destination exceeds the observation; otherwise both are exact.

Strongly connected components and parity searches use O(V+E) graph work. Odd walks selected in distinct components have total length O(V). Their root searches use O(B) walk evaluations, and each general transport uses O(B) polynomial comparisons. Propagation and final checking add O(EB+E) comparisons. Thus O(VB²+EB+E) polynomial-evaluation or coefficient-evaluation calls suffice, plus gap computation. Since each call costs polynomial time in the binary input size, the covered class is decidable in polynomial bit complexity. This bound does not enumerate the values in an interval. Affine destination dependence removes the inner O(B) inversion cost for those arcs.

## Novelty and prior work

Novelty: **mixed**. Functional constraints and directed propagation are classical constraint-programming ideas: the [1993 IJCAI paper](https://ijcai.org/proceedings/1993/32), *When Functional and Bijective Constraints Make a CSP Polynomial*,
develops directed root sets and reductions through functional constraints. For the sign/odd-cycle uniqueness criterion: Ma et al., *Gradient Descent for Sparse Rank-One Matrix Completion for Crowd-Sourced Aggregation of Sparsely Interacting Workers*
([JMLR 21 (2020)](https://jmlr.org/papers/volume21/19-359/19-359.pdf), Theorem 8) characterize learnability in terms of a connected non-bipartite graph for real rank-one completion. The relation between odd/antitone cycles and uniqueness of fixed points is also familiar from Boolean networks (positive versus negative cycles;
[arXiv 1509.07702](https://arxiv.org/abs/1509.07702), *Fixed points and connections between positive and negative cycles in Boolean networks*): an antitone self-map of a totally ordered set has at most one fixed point, which is the elementary core of Section 3. The [narrow-product result](../narrow-products/PROOF.md) is the two-sided special case. What is written here is the
one-sided gap certificate, the signed (monotone/antitone) cycle-coverage criterion proved in Lean in the abstract, and the saturating arithmetic that gives polynomial bit complexity for binary-encoded polynomial degrees. No priority claim is made for functional propagation or cycle-based identifiability. Search record (2026-12-06): web, arXiv and
Mathlib keyword searches ("functional constraint directed propagation antitone odd cycle", "polynomial interval observations integer recovery saturated evaluation"); no earlier treatment of this exact statement was found; the search may be incomplete.

## 6. Examples and verification (finite evidence)

Three one-way observations of xᵢ+100xⱼ on a directed triangle, each within one unit of the values generated by (5,7,11), recover that tuple over domains [1,100]. A noisy-product triangle recovering (101,107,109) can determine an additional factor 3 through a one-way product observation even when that factor's domain starts at 1. The old two-sided condition rejects that leaf edge.

Tests compare recovery with every assignment on 800 fixed-seed random small systems and check 1,200 capped polynomial evaluations and increments against full integer arithmetic. They also cover reversed non-symmetric edges, anchors, multiple components, parallel observations, loops, empty integer preimages, equality at the spacing boundary, an odd cycle away from the chosen root, and unsupported even components. Large cases use domains up to 10^18 and exponents as large as 10^100 without constructing their expanded powers.

[Implementation](../../solved/monotone_recovery.py) · [Tests](../../tests/test_monotone_recovery.py). The existing specialized product algorithm remains available. The generalized engine uses the same exact quotient principle for affine inversion; it incurs additional graph and polynomial bookkeeping.

## Scope and limitations

* The coverage condition is sufficient, not necessary; outside it the procedure may return *undetermined*.
* Only nonnegative-coefficient polynomials in two variables per observation; no negative coefficients, no division.
* Recovery is numerical; no minimum-cost arithmetic program is supplied.
