# Unique integer recovery from narrow product intervals

**Status: research proof draft; independent mathematical review pending.** The uniqueness and
reconstruction arguments are written in full below. Lean proves three supporting lemmas
(`SolvedProducts.transport`, `SolvedProducts.unique_neighbor`, `SolvedProducts.fixed_point_unique`);
the global graph argument and the complexity bound are not formalized. Tests are finite evidence.

## Setting

A finite connected graph `G = (V, E)`, loops and parallel edges allowed. Unknowns `x_i` (`i ∈ V`) are positive integers
with finite domains `[m_i, M_i]`, `1 ≤ m_i ≤ M_i`. Each edge `e = ij` carries integer bounds `L_e ≤ x_i x_j ≤ U_e`
and has *width* `w_e = U_e − L_e`. **Narrow-width hypothesis (NW):** `w_e < min(m_i, m_j)` for every edge.
An *anchor* is a vertex with `m_i = M_i`. Inputs are binary encoded.

## Results

**Theorem 1 (uniqueness).** Assume NW and that `G` is connected. If `G` has an odd cycle (loops count as odd cycles) or has an anchor,
there is at most one tuple satisfying all constraints.

**Theorem 2 (uniform threshold is sharp).** For observations `|x_i x_j − t_ij| ≤ E` and uniform lower bound `m`, NW is `2E < m`. For every even `m ≥ 2`
there is a triangle with domains `[m, m+1]`, `E = m/2` (so `2E = m`) and two distinct feasible tuples.

**Theorem 3 (algorithm).** Under the hypotheses of Theorem 1 there is an algorithm that returns the unique feasible tuple or proves infeasibility
using `O(|V| log M + |E|)` arithmetic operations on integers of bit length polynomial in the input size, where `M = max M_i`.

## Proofs

**Theorem 1.** Let `x ≠ y` both be feasible. *Case 1: some coordinates agree and some differ.* By connectedness some edge `ij` joins an agreeing `i` and
a differing `j`. Then `|x_i x_j − y_i y_j| = x_i |x_j − y_j| ≥ x_i ≥ m_i`. Both products lie in `[L_e, U_e]`, so their
difference is at most `w_e < m_i`: contradiction. *Case 2: every coordinate differs.* Colour each vertex by the sign of `x_i − y_i`. A graph that is not bipartite has an edge `ij` (possibly a loop `i = j`)
whose endpoints have the same sign, say `x_i > y_i` and `x_j > y_j`. Then `x_i x_j − y_i y_j ≥ x_i x_j − (x_i−1)(x_j−1) = x_i + x_j − 1 ≥ min(m_i,m_j)`, again
contradicting `w_e < min(m_i, m_j)` (the case of both negative is symmetric). If an anchor exists, it agrees in `x` and `y`, so Case 2 is impossible and
Case 1 applies. ∎ (The Lean lemma `SolvedProducts.unique_neighbor` is the one-edge form: a fixed `a` and two feasible neighbours `b, c` with `upper − lower < a` give `b = c`.)

**Theorem 2.** Take a triangle with vertices 1,2,3 and domains `[m, m+1]`, `m` even. Observe `t = (m² + m/2, m² + m/2, m²)` for the edges `12, 13, 23` with `E = m/2`, i.e. bounds
`[m², m²+m]`, `[m², m²+m]`, `[m² − m/2, m² + m/2]`. Both `(m, m, m)` (products `m², m², m²`) and `(m+1, m, m)` (products `m²+m, m²+m, m²`) satisfy all three edges. The widths are `m = min m_i`, so NW fails by
equality, and uniqueness fails. For `m = 10`: observations `105, 105, 100`, intervals `[100,110], [100,110], [95,105]`. ∎

**Theorem 3.** For an edge `ij` define a map on the domain of `x_i` by
`F_ij(a) = clamp(⌊U_ij / a⌋, m_j, M_j)`. It is non-increasing. *Transport lemma* (`SolvedProducts.transport`): if `L ≤ ab ≤ U` and `U − L < a`, then `⌊U/a⌋ = b`;
indeed `U < ab + a`. So under NW every feasible neighbour value equals `F_ij(a)`, and the clamp only totalizes the map
without affecting feasible pairs. The maps are *candidates*; all original inequalities are verified at the end.

If an anchor `r` exists, propagate its value along a spanning tree and verify every edge. Otherwise pick an odd closed walk: a spanning tree rooted at `r` has depths `d`; a non-tree edge
(or loop) `uv` with `d_u ≡ d_v (mod 2)` gives the closed walk `r ⇝ u, v ⇝ r` of odd length `d_u + 1 + d_v ≤ 2|V| − 1`. Composing the `F` along it gives a map
`F` of the root's domain that is non-increasing, since a composition of an odd number of non-increasing maps is non-increasing (an even number would only be non-decreasing). Any feasible root value satisfies `F(a) = a`. A non-increasing map has at most one fixed point
(`SolvedProducts.fixed_point_unique`): if `a < b` were fixed points, `F(b) ≤ F(a)` would give `b ≤ a`.
The predicate `F(a) ≥ a` is monotone decreasing in `a` (because `F(a) − a` is strictly decreasing), so binary search finds its largest satisfying `a*` in `O(log M)` evaluations, each `O(|V|)` operations.
If no `a` satisfies it or `F(a*) ≠ a*`, no feasible root exists; if `F(a*) = a*`, any fixed point equals `a*`. Propagate `a*` through the tree (`O(|V|+|E|)`) and check every
interval. A failed check proves infeasibility, because every feasible assignment would have followed the same transports; a passed check gives the unique tuple.
The algorithm never enumerates the root domain and does not factor the observations. ∎

## Worked example

Observations 10 809, 11 661, 11 010 on a triangle, each with error at most 3, and factors in `[7, 20000]`: the intervals have width 6 `< 7`, so NW holds and the tuple is unique. The algorithm
recovers `(101, 107, 109)`; their products `10 807, 11 663, 11 009` leave residuals `2, −2, 1`.

## Novelty and prior work

Novelty: **mixed**. Graph conditions for identifiability of symmetric rank-one completion are known: Ma, Olshevsky, Szepesvari and Saligrama, *Gradient Descent for Sparse Rank-One Matrix
Completion for Crowd-Sourced Aggregation of Sparsely Interacting Workers* (JMLR 21 (2020) 1-36) show in their Theorem 8 that learnability of a rich set of skill vectors
holds iff the interaction graph is connected and non-bipartite, together with an identifiability condition; the bipartite sign ambiguity is also the classical `x ↦ −x` on one colour
class. Algebraic-combinatorial treatments of rank-one completion: Király, Theran and Tomioka, *The Algebraic Combinatorial Approach for Low-Rank Matrix Completion*
(arXiv 1211.4116). Those results concern real factors; the discrete-spacing argument above, the sharp uniform threshold `2E < m`, and the
exact `O(|V| log M + |E|)` integer reconstruction with explicit interval errors are written here. No priority claim is made for the graph criterion. Search record (2026-12-06):
arXiv and web search for "integer factor recovery from noisy pairwise products", "rank-one completion bipartite odd cycle integer", Mathlib and GitHub keyword search: no earlier treatment of this exact integer
statement was found; the search may be incomplete.

## Verification

`tests/test_product_intervals.py` checks 750 small connected instances against exhaustive assignment enumeration (varying domains, inconsistent observations, loops,
parallel edges, anchors, and the boundary examples above), and large recoveries on a five-cycle and an anchored tree with at most 62 root-map evaluations.
Exact integer division throughout. The Lean module `lean/ProductIntervals.lean` proves `SolvedProducts.transport`, `SolvedProducts.unique_neighbor`, and
`SolvedProducts.fixed_point_unique` (the last on a finite interval for a non-increasing function).

## Scope and limitations

* An unanchored bipartite component has no uniform guarantee: assign `2m` to one side and `3m` to the other; swapping preserves every product. Particular domains can still force uniqueness;
  the implementation returns *undetermined* for this case.
* The strict-width condition is essential: beyond it, choosing the uppermost permitted neighbour can discard feasible solutions.
* The global graph theorem and the complexity bound are written proofs, not formalized.
