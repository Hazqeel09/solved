# A seven-vertex DAG on which no visit rule bounds the pebbling number exactly

**Status: finite verification; independent mathematical review pending; no Lean formalization.**
Every numerical claim below is a finite computation. The pebbling numbers of the one DAG in
Result 1 have an explicit schedule and an exhaustive-search lower bound; the maximum over visit
rules is a finite enumeration whose completeness rests on the reduction in the Proofs section.
This entry does **not** answer the open question of Bilardi and De Stefani, which is about
tightness up to constant factors.

## Setting

A DAG `G` on vertices `0,…,n−1` has an edge `u>v` when `u` is an immediate predecessor of `v`.

*Black pebble game.* A configuration is a set of pebbled vertices. A move places a pebble on a
vertex all of whose predecessors carry pebbles (a source can always be pebbled), or removes a
pebble. A pebble may be placed on a vertex that was pebbled before (**recomputation is
allowed**). The goal is a sequence of moves after which every vertex has carried a pebble at
least once; the **pebbling number** `p(G)` is the least peak number of pebbles over such
sequences. In the **sliding** variant a move may also slide a pebble from a predecessor of `v`
onto `v`; write `p_slide(G)`. The FSTTCS 2022 paper does not define the game (it cites the
literature); the same authors' later paper (arXiv 2410.20547, Section 2) uses sliding.
Both conventions are stated here.

*Visit rules (Bilardi and De Stefani, Definitions 1-4, arXiv 2210.01897v1).* Let `G^R` be the
reverse DAG (`pre(v)` in `G^R` is the set of successors of `v` in `G`). A visit rule `r` assigns
to each vertex `v` a non-empty family `r(v) ⊆ 2^{pre(v)}` of *enablers*. A sequence
`ψ` of distinct vertices is an `r`-sequence if before each `ψ[i]` the prefix `ψ[1..i−1]`
contains some enabler in `r(ψ[i])` (the empty set is an allowed enabler). For a set `S`, the
boundary is `B_r(S) = {v ∉ S : some non-empty Q ∈ r(v) has Q ⊆ S}`. For an `r`-sequence,
`b_r(ψ) = max_i |B_r(ψ[1..i])|`, and `b_r(G^R)` is the minimum of `b_r(ψ)` over `r`-visits (all
`n` vertices). Define `b*(G) = max_r b_r(G^R)` over **every** rule of Definition 1.

"Tight" below means the exact relation `p(G) = b*(G) + 1` (no sliding) or
`p_slide(G) = max(1, b*(G))` (sliding). This is **not** the paper's meaning of tight, which is
up to constant factors (see Scope).

## Results

1. **(Specific counterexample: no earlier treatment found; see Novelty.)** Let `G` be the DAG on `{0,…,6}` with edges
   `0>3 0>4 1>3 1>4 1>6 2>5 2>6 3>2 3>6 4>2 4>5 6>5`. Then `p(G) = 5`, `p_slide(G) = 4` and
   `b*(G) = 3`. Hence `p(G) ≠ b*(G)+1` and `p_slide(G) ≠ max(1, b*(G))`: no visit rule gives an
   exactly tight lower bound under either convention. (Finite verification; the maximum over
   the 728,271 rule behaviours is stored in `checks/expected/dag-visit-gap.json`.)
2. **(Theorem 5 itself for sliding; a trivial sharpening without sliding. Bilardi and De Stefani, Theorem 5.)** In the non-sliding game,
   `p(G) ≥ b_r(G^R) + 1` for every visit rule `r`. In the sliding game `p_slide(G) ≥ b_r(G^R)`,
   which is the statement of their Theorem 5 and is correct under their convention.
3. **(Finite verification; computation only.)** For every DAG on at most 6 vertices,
   `p = b* + 1`; on 7 vertices, 243,668 DAGs up to isomorphism, of which 243,653 satisfy
   `p = b* + 1` and exactly 15 do not (for these, `p = 5` and `b* = 3`; the DAG of Result 1 is one of them).
   See Verification for which counts were checked by which programs.
4. **(Computational observation, `n ≤ 8`.)** For every in-forest (out-degree at most 1) on
   at most 8 vertices, `p = b_top(G^R) + 1`, where `b_top` is the rule with the single
   enabler `pre(v)` at each `v`. For `n ≤ 6` this equals `b*`. The same fact for trees is
   essentially classical (see Novelty); no proof is claimed here.

No Lean theorem corresponds to these results.

## Proofs

**Result 2.** The inequality `p_slide(G) ≥ b_r(G^R)` is Theorem 5 of the paper, proved there
(their Section 4); it is not reproduced here. The extra `+1` without sliding is the
reviewer's observation, as a sketch relying on the paper's correspondence between pebbling
sequences and `r`-visits: at the move that places a pebble on `ψ[i]`, every vertex of
`B_r(ψ[1..i])` carries a pebble and the vertex `ψ[i]` itself is not in that boundary, so the
configuration has at least `|B_r(ψ[1..i])| + 1` pebbles; with sliding the new pebble can reuse a
predecessor's slot and the `+1` is lost (path `0>1`: `p_slide = 1`, `b* = 1`). This is a sketch,
not a complete proof, and no Lean statement exists. Finite evidence: for all 1,024 labelled DAGs
on 5 vertices `p = b* + 1` and `p_slide = max(1, b*)`, and no violation of `b_r ≤ p − 1` was seen among the rules examined (for 2,914 of the DAGs only some rules were examined)
on any of the 243,668 DAGs with 7 vertices.

**Result 1, upper bounds.** The schedule (replayed move by move by `replay_schedule`)
`place 0, 1, 3, 4; remove 0; place 2, 6; remove 1; place 5` pebbles every vertex with peak 5.
Check by hand: after `place 0,1` (sources) and `place 3,4` (preds `0,1`), 4 pebbles; remove 0
(its successors 3,4 are done; 0 is not needed again). Place `2` (preds `3,4`): 4 pebbles
`{1,3,4,2}`; place `6` (preds `1,2,3`): 5 pebbles; remove 1; place `5` (preds `2,4,6`): 5
pebbles. All seven vertices have carried a pebble. For the sliding bound `p_slide ≤ 4`, the
test suite replays a schedule from `pebbling_schedule(..., sliding=True)` with peak 4; no hand
argument is given for it.

**Result 1, lower bounds on `p`.** `pebbling_schedule` is a breadth-first search over pairs
(pebbled set, ever-pebbled set) with a pebble limit `k`; exhausting all reachable states for
`k = 4` (no sliding) and `k = 3` (sliding) without reaching the all-pebbled state shows
`p ≥ 5` and `p_slide ≥ 4`. This is a finite exhaustive search, not a hand argument; the test
suite repeats it with an independently written search (`oracle_pebbling`), and the implementer's
and reviewer's programs agree. No shorter hand proof of `p ≥ 5` is provided here.

**Result 1, `b* = 3`.** (a) *Reduction to behaviours.* Whether a vertex `v` may be visited
after a set `S` and whether `v` is on the boundary of `S` depend on the family `r(v)` only
through the pair of Boolean functions `T ↦ [some Q ∈ r(v), Q ⊆ T]` and
`T ↦ [some non-empty Q ∈ r(v), Q ⊆ T]` on subsets `T` of `pre(v)`. So `b_r` depends only on
these pairs ("behaviours"). The number of distinct behaviours for in-degree `0,1,2,3` in
`G^R` is `1, 3, 9, 37`. For this DAG the product over vertices is 728,271 rules, and the whole
of Definition 1 is covered. (b) *Enumeration.* `max_boundary_complexity` computes `b_r` for
each behaviour vector by dynamic programming over the sets `S` (`best[S]` is the least peak
over `r`-sequences whose prefix set is `S`; the recurrence is `best[S] = max(min over legal last
vertices v of best[S∖v], |B_r(S)|)`). The maximum over all 728,271 is 3. (c) *Cross-check.* Adding
the empty enabler to `r(v)` leaves every `B_r(S)` unchanged and enlarges the set of
`r`-sequences, so it cannot increase `b_r`; hence the 4,608 behaviours without empty enablers
also give the maximum 3, which the test suite checks directly. For `n ≤ 3` an independent oracle
that follows Definitions 1-4 literally (all non-empty families of subsets, all permutations)
agrees with the behaviour enumeration on every DAG.

**Result 1, conclusion.** `5 ≠ 3 + 1` and `4 ≠ max(1, 3)`. More strongly the additive gaps are
`p − b* = 2` (no sliding, where the minimum possible by Result 2 is 1) and
`p_slide − b* = 1` (sliding, where 0 is attained, for example by the path `0>1`).

**Result 3.** Computational (see Verification); no proof.

**Result 4.** Computational (see Verification); no proof.

## Novelty and prior work

Novelty: **mixed**.

* *Known:* the visit lower bound `p ≥ b_r` (Bilardi and De Stefani, FSTTCS 2022, Theorem 5, for
  their sliding game). They state it as a reformulation, in terms of visits, of the Marking
  Rule results of Bilardi, Pietracaprina and D'Alberto (WG 2000, *On the Space and Access
  Complexity of Computation DAGs*; the 2022 text at its introduction and after Theorem 5). So
  Result 2 with sliding is known, and the `+1` without sliding is a trivial sharpening.
* *Near-classical:* Result 4 (trees and in-forests). Exact tree pebbling numbers are classical
  (Lengauer and Tarjan, *The space complexity of pebble games on trees*, IPL 1980; Paterson and
  Hewitt 1970 for complete binary trees, cited from the reviewer's notes and not verified here).
  The 2022 paper treats complete trees through `r(top)` (its Section 3.1.2). Result 4 is a
  computational observation for `n ≤ 8` only, not claimed as new.
* *No earlier treatment found; the search may be incomplete:* the specific counterexample
  (Result 1) and the exhaustive counts (Result 3). The open question in the 2022 paper
  (Introduction, Sections 4 and 6) asks whether a tight bound can always be obtained by choosing
  `r` per DAG, with "tight" meaning up to constant factors. **This entry does not resolve it**: an
  additive gap of 1 or 2 on a seven-vertex graph says nothing about `p(G) = O(b*(G))` over all
  DAGs.

Dated search record (2026-12-06):

* arXiv API: queries on pebbling with visit, boundary and marking rules; only the 2022 paper
  matches.
* Semantic Scholar: the FSTTCS 2022 paper has four citing works. The full texts of arXiv
  2410.20547 (a universal space bound; 12 pages) and arXiv 2410.20337 (I/O lower bounds for
  dynamic programming; 6 pages) were searched for open-question, tightness, boundary-complexity,
  visit-rule and marking terms: they use the visit bound only as a tool or speak of asymptotic
  tightness of other bounds, and do not exhibit a DAG with a gap. The two remaining citing works
  (the IPL 2026 and WADS 2025 versions of those two papers) were checked by abstract only.
* WG 2000 Marking Rule paper (DOI 10.1007/3-540-40064-8_6): the full text is behind a
  publisher paywall and was **not read**; Semantic Scholar gives no abstract. Whether it already
  exhibits a DAG of this kind is therefore **not established**. The 2022 paper, which reformulates
  it, poses the tightness question as open.
* GitHub (repository search and code search with `gh`, queries on pebbling number, visit rule,
  boundary complexity, Bilardi): hits are graph pebbling (a different game: moving chips along
  edges), a Rocq/Lean pebbling development and a conjecture-formalization project; none concerns
  the DAG space-pebbling game or visit rules.
* Web search on the same topics. DBLP was unavailable. No Mathlib declaration concerns this game.

Dependency on the one-shot register model: the sibling entry `one-shot-registers` addresses a
different, no-recomputation model and does not bear on this result.

## Verification

* `solved/dag_pebbling.py` (integers and bitmasks only): `pebbling_schedule`/`pebbling_number`
  (both conventions), `replay_schedule` (move-by-move checker), `max_boundary_complexity`
  (whole of Definition 1 by behaviour), `top_boundary_complexity`.
* `tests/test_dag_pebbling.py` (about 3 s): values for the DAG of Result 1; a stored-certificate
  check; `p = b* + 1` and `p_slide = max(1, b*)` for **every** DAG on at most 4 vertices
  (all labelled DAGs with edges `i<j`); an independent definition-level oracle for `b*`
  (`n ≤ 3`) and an independent pebbling-search oracle; paths, edgeless graphs, a single vertex,
  binary in-trees against the Strahler number (`p_slide = Strahler`, `p = Strahler + 1`),
  the diamond and a small pyramid; invalid inputs; illegal-move rejection.
* `checks/dag_visit_gap.py` with `checks/expected/dag-visit-gap.json`, compared by
  `scripts/check_certificates.py`: the complete 728,271-behaviour enumeration (about 25 s on
  8 processes), the 4,608-behaviour reduced enumeration, `p`, `p_slide` and a replayed schedule.
* Exhaustive enumeration data (not in this repository; programs in the research workspace):
  - Result 1 itself: confirmed by the reviewer's independent pure-Python program over the whole
    of Definition 1 (728,271 behaviours), by the implementer's C++ program and by this module.
  - All 15 non-tight 7-vertex DAGs: found by the implementer's C++ search; each re-checked by a
    second implementer-written Python program on antichain rules (a rule's non-minimal enablers
    never matter, so antichain families cover Definition 1), with `p = 5`, `b* = 3`. Only
    Result 1's DAG was also checked by the reviewer's independent program.
  - Isomorphism-class counts 1, 2, 6, 31, 302, 5984, 243668 (this matches the
    known sequence of unlabelled DAG counts, OEIS A003087, which was not re-derived here).
  - `p = b* + 1` for `n ≤ 5`: implementer's program and, for `n ≤ 5` over all 1,024 labelled
    DAGs with edges `i<j`, the reviewer's independent program. For `n = 6` (5,984 DAGs) and for
    the 243,653 tight 7-vertex DAGs the evidence is the implementer's program only (a rule
    attaining `b = p−1` was found, and `b_r ≤ p−1` held for every rule examined). Of the 243,653
    tight 7-vertex DAGs, 240,729 were settled directly by that search; 2,914 more by a
    simulated-annealing search for a witness rule, each witness re-verified by a Python
    checker (2,914 verified, 0 failed); and 10 by an exact reduction (6) or a full rule
    enumeration (4). Only the witness-checked 2,914 have a second program behind them.
  - Sliding: `p_slide = max(1, b*)` was verified for `n ≤ 5` only; the 15 non-tight DAGs are
    counted under the non-sliding convention, and sliding tightness on 6 and 7 vertices is not
    claimed.
  - In-forests: all in-forests with `n ≤ 8` (485 isomorphism classes in total, 286 of them with `n = 8`) checked by the reviewer (`p = b_top + 1`);
    for `n ≤ 6` also `b* = b_top`.

## Scope and limitations

* Does not resolve the open question (asymptotic tightness). It shows only that exact
  tightness fails on a specific small DAG.
* Theorem 5 of the paper is correct for their sliding game. Without sliding, `+1` is a trivial
  sharpening; the statement is not wrong in either convention.
* Results 3 and 4 are computational. Most of the Result 3 counts rest on a single program
  (see Verification); finite evidence is not a proof about larger DAGs.
* The search for prior work is dated 2026-12-06 and may be incomplete.
* Not claimed: the behaviour of `p − b*` as `n` grows; the 15 non-tight DAGs are not shown to be
  the only obstruction; `n ≥ 8` is not enumerated; no Lean formalization exists.
