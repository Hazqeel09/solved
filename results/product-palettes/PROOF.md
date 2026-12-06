# Product constraints over finite palettes: feasibility and costs

**Status: research proof draft; independent mathematical review pending.** All arguments are
written in full below and are not formalized. Tests compare the implementation with exhaustive
enumeration on small instances; that is finite evidence.

## Setting

Unknowns `x_i` (`i ∈ V`, finite set), each with a finite nonempty *palette* `D_i` of positive integers. A finite multiset `E` of constraints `e = ij` (loops `i = j`, parallel
constraints and arbitrary graph structure are allowed), each with integer bounds `L_e ≤ x_i x_j ≤ U_e` of arbitrary width. `D = Σ_i |D_i|`. Optionally each palette entry carries a
nonnegative integer *construction cost*. Inputs are binary encoded; arithmetic is exact.

## Results

**Theorem 1 (feasibility is 2-SAT).** Feasibility of the palette product system is equivalent to satisfiability of a 2-CNF formula with at most `D + 1` Boolean variables and
`O(D + Σ_e min(|D_i|, |D_j|))` clauses, built with `O(log D)` arithmetic searches per clause; strongly connected components then decide it in linear time in the formula size.
(`solved.product_palettes`.)

**Theorem 2 (bottleneck cost is polynomial).** Given costs on palette entries, the minimum over feasible assignments of the *largest* chosen cost is computable in polynomial time:
`O(log D)` calls of Theorem 1 on the palettes filtered by cost.

**Theorem 3 (sum cost is NP-hard in general, and hard at the narrow-width boundary).** Minimizing the *sum* of unary costs is NP-hard already for palettes `{1,2}`
and constraints `2 ≤ x_i x_j ≤ 4`. For every fixed integer `m ≥ 1`, it is NP-hard for palettes `{m, m+1}` and constraints `m² ≤ x_i x_j ≤ m(m+1)` (width exactly `m` equals the factor lower bound).

**Theorem 4 (narrow regime).** If a connected component satisfies `U_e − L_e < min(min D_i, min D_j)` for every edge `e = ij` of the component (NW), it has at most `min_i |D_i|` feasible tuples, listed in
`O(min_i|D_i| · (|V|+|E|) + Σ|D_i|)` arithmetic operations after sorting. Consequently any cost that is a sum over components of an explicitly evaluable cost of the component's tuple (for example the sum of unary costs, or the bottleneck cost) is minimized in polynomial
time on every instance whose components all satisfy NW. This includes bipartite components.

## Proofs

**Theorem 1.** For each `D_i = {d_0 < … < d_k}` use threshold literals `X_{i,r}` meaning `x_i ≥ d_r` for `1 ≤ r ≤ k`, with `X_{i,0}` true and `X_{i,k+1}` false, and add the implications
`X_{i,r+1} → X_{i,r}`. Their satisfying assignments correspond bijectively to palette values (`x_i = d_r` iff `X_{i,r}` and not `X_{i,r+1}`). For an edge `e = ij` with, say, `|D_i| ≤ |D_j|`, and for every `a = d_r ∈ D_i`:

* from `x_i ≥ a` and `x_i x_j ≤ U` we get `x_j ≤ ⌊U/a⌋`: add the clause `X_{i,r} → ¬X_{j,s}` where `s` is the least index with `d'_s > ⌊U/a⌋`;
* from `x_i ≤ a` and `x_i x_j ≥ L` we get `x_j ≥ ⌈L/a⌉`: add `¬X_{i,r+1} → X_{j,s'}` where `s'` is the least index with `d'_{s'} ≥ ⌈L/a⌉`.

Every such clause is implied by any feasible assignment (it is a valid consequence of the constraint). Conversely if all clauses hold and `x_i = a`, the clauses generated at `a` give `x_j ≤ ⌊U/a⌋` and `x_j ≥ ⌈L/a⌉`, i.e.
`L ≤ a x_j ≤ U`. So the formula is satisfiable iff the system is feasible. Constants (`X_{·,0}`, `X_{·,k+1}`, unit consequences) are handled by unit propagation or as unit clauses. Loops use literals of the same threshold family. Locating `s, s'` is a binary search over the sorted palette. ∎

**Theorem 2.** Cost `≤ c` on every chosen entry means each `x_i` ranges over the entries of cost `≤ c`; feasibility is monotone in `c`, so binary search over the at most `D` distinct costs with Theorem 1 finds the least feasible `c`. ∎

**Theorem 3.** Give each vertex of a graph the palette `{m, m+1}` with unary costs `1, 0`. On each graph edge require `m² ≤ x_i x_j ≤ m(m+1)`. The possible products are `m·m = m²` (allowed), `m(m+1)` (allowed), `(m+1)² = m²+2m+1 > m(m+1)`
(forbidden). So the vertices assigned `m` form a vertex cover and the total cost is its size; minimum vertex cover is NP-hard. For `m = 1` this is the `{1,2}` construction with bounds `1 ≤ xy ≤ 2`; the instance with bounds `2 ≤ x_i x_j ≤ 4` gives the cover by the vertices assigned `2`
(products `1·1 = 1` forbidden, `1·2 = 2`, `2·2 = 4`). ∎

**Theorem 4.** In an NW component, the transport lemma of [narrow-products](../narrow-products/PROOF.md) gives, for each value `a` of `x_i`, at most one value of each neighbour: `⌊U/a⌋`, if it lies in the neighbour's palette.
Hence a value of the root (the vertex with the smallest palette) determines the whole tuple along a spanning tree; reject missing neighbours (membership by hash set) and check every non-tree edge. There are at most `min_i|D_i|` tuples. ∎

## Relationship to narrow-error reconstruction

The [narrow-error theorem](../narrow-products/PROOF.md) works with implicit integer domains in polynomial bit complexity. The palette method works with arbitrary explicit palettes, admits wide errors, and can filter by cost. Both assume the constraint graph is given; they solve numerical constraints in their stated representations. Choosing among alternative source recipes for a palette entry, or optimizing a shared arithmetic circuit, is a different problem.

## Novelty and prior work

Novelty: **mixed**. The order encoding of finite-domain constraints into SAT and the linear-time algorithm for 2-SAT are standard: Aspvall, Plass and Tarjan, *A linear-time algorithm for testing the truth of certain
quantified boolean formulas* (Inf. Process. Lett. 8 (1979), DOI 10.1016/0020-0190(79)90002-4); Tamura, Taga, Kitagawa and Banbara, *Compiling finite linear CSP into SAT* (Constraints 14 (2009), DOI 10.1007/s10601-008-9061-0). Related tractable
binary constraint classes: van Beek and Dechter, *On the minimality and global consistency of row-convex constraint networks* (J. ACM 42 (1995), DOI 10.1145/210346.210347); Deville, Barette and Van Hentenryck, *Constraint satisfaction over connected row-convex constraints*
(Artif. Intell. 109 (1999), DOI 10.1016/S0004-3702(99)00012-0); Zhang, *Fast Algorithm for Connected Row Convex Constraints* ([IJCAI 2007](https://ijcai.org/proceedings/2007/0029.pdf)); Bessiere, Petit and Zanuttini, *Making Bound Consistency as Effective as Arc Consistency*
([IJCAI 2009](https://ijcai.org/proceedings/2009/78)). The product-interval specialization with arbitrary source palettes, the bottleneck-cost reduction and the exact width threshold of the hardness examples are written here; they are consequences of
standard techniques and no priority is claimed. Whether the constraint class `L ≤ xy ≤ U` is connected row convex was not checked. Search record (2026-12-06): web and arXiv keyword searches for "product constraint 2-SAT order encoding palette" and
"vertex cover product interval constraint"; no earlier treatment of this exact statement was found; the search may be incomplete.

## Verification

`tests/test_product_palettes.py` compares the 2-SAT decision, assignments and bottleneck optima with exhaustive enumeration on 600 small random problems; it also covers empty and duplicate palettes, self-constraints,
large integers, contradictory bounds, and the vertex-cover constructions for several `m`. The implementation reuses SymPy's strongly connected components. Finite evidence only.

## Scope and limitations

* The 2-SAT bound is polynomial in the explicit palette size `D`, which may itself be large.
* Sum-cost hardness is for unary palette costs, not for shared arithmetic circuits.
* The polynomial cases are only those listed. No formalization is claimed.
