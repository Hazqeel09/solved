# Formalization notes: `mixed-precision-bit-allocation`

- **Module:** [`formal/Formal/Stats/BitAllocation.lean`](../../formal/Formal/Stats/BitAllocation.lean)
- **Namespace:** `Formal.Stats.BitAllocation`
- **Toolchain:** Lean 4 with Mathlib as pinned in `formal/lean-toolchain` and `formal/lake-manifest.json`.

## PROOF.md results and Lean statements

All theorem names below are in the namespace `Formal.Stats.BitAllocation`. Distortions are real
(`ℝ`, which contains the rational case of the manuscript), costs are natural numbers, `OPT` takes
values in `WithTop ℝ` (`⊤` is `+infinity`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
| --- | --- | --- |
| Section 1, `OPT` finite iff `B ≥ C0` | `OPT_ne_top_iff` | Nonempty layers: `OPT O B ≠ ⊤ ↔ C0 O ≤ B`, `C0` the sum of the cheapest costs. |
| Section 1, empty instance (`m = 0`) | `OPT_empty`, `empty_instance` | No layers: `OPT O B = 0` for every `B`, `C0 = 0`, and the floor and ceiling instances are also empty with `OPT = 0` (so T1-T3 and T7 hold with the empty selection; chains need `m ≥ 1`, so `m = 0` is handled by these theorems). |
| Section 1, lower convex hull exists | `exists_hull` | Every nonempty finite layer `s` has `n` and `H` with `IsHull s n H`: the vertices are the pruned options minimising `d + lam c` for some `lam ≥ 0`, listed by increasing cost (support lemmas `pair_support`, `exists_first_vtx`, `exists_last_vtx`). |
| Section 2, raw layers to certificate | `certificate_from_raw` | Nonempty layers (`m ≥ 1`) and `C0 ≤ B`: there are hulls, a greedy chain and a state `k` with `C_k ≤ B < C_{k+1}` (or `k = S`) such that `L(B) ≤ OPT(B) ≤ min(greedy-skip, D_k)`, `D_k - L(B) = (B - C_k) lam_{k+1}`, and `< D_k - D_{k+1}` when `k < S`. No hull or order is supplied. |
| Section 1, hull greedy exists | `exists_chain` | For `m ≥ 1` and hulls `IsHull` of all layers, there are `S = ∑ n_i` steps `lyr` with `IsChain` (room, non-increasing step slopes, every layer reaches its last vertex); each step advances the layer with the largest next-edge slope. |
| Section 1, uniqueness of the lower convex hull | `IsHull.unique`, `hulls_unique` (support `hull_vertex_props`, `hull_mem_iff`, `pruned_cost_inj`) | Two `IsHull` witnesses `(n, H)`, `(n', H')` of the same layer have `n = n'` and `H j = H' j` for all `j ≤ n`: there is no freedom (equal points are merged in a `Finset`, and pruned options have distinct costs). The only unconstrained data are the values `H j` for `j > n`, which are never read. For all layers: `n = n'` and `H i j = H' i j` for `j ≤ n i`. |
| Section 1, greedy data independent of witness and order | `chain_slopes_unique`, `chain_lamNext_unique`, `chain_state_unique`, `bracket_unique` (support `count_steps`, `seq_eq_of_count`, `posOf_cut`, `Clean`) | For any two hull witnesses and any two greedy orders (`IsChain`) of the same instance: `S = S'`, and the step slopes `lam_1 ≥ ... ≥ lam_S` and `lam_{k+1}` (with `lam_{S+1} = 0`) coincide for every `k` (the sorted multiset of edge slopes). At a tie-free index `k` (`Clean`: `k = 0`, `k = S`, or `lam_{k+1} < lam_k`) the positions, `x^k`, `C_k` and `D_k` coincide. If `k` and `k+1` are tie-free and `k` brackets `B` in one chain, it brackets `B` in the other with the same `C_k`, `D_k`, `L(B)`. |
| T3, `L(B)` independent of witness and order | `dualL_isGreatest`, `dualL_eq_dualOpt`, `dualL_independent` | For every bracketing state `k`, `L(B) = D_k - (B - C_k) lam_{k+1}` is the greatest value of `lam ↦ min_x (D(x) + lam (C(x) - B))` over `lam ≥ 0`, attained at `lam_{k+1}` (`lagMin`, `dualOpt` are defined from the layers alone). Hence `L(B) = dualOpt O B` for every hull witness, greedy order and bracketing state. |
| Tie-breaking changes `D_k` (counterexample) | `tie_breaking_example` | Layers `[(0,3),(1,1)]`, `[(0,5),(2,1)]` (both hull slopes `2`), `B = 1`: the orders `0,1` and `1,0` are both greedy chains; they bracket `B` by state 1 (`D_1 = 6`) and state 0 (`D_0 = 8`) respectively; state 1 is `(C,D) = (1,6)` versus `(2,4)`; `L(1) = 6 = OPT(1)` in both. So `D_k` (hence the certificate's upper bound `D_k`) depends on the tie-breaking order inside a block of equal slopes, whereas `L(B)` does not. |
| Lemma L | `lemma_L` (layer-wise `layer_le`, canonical multiplier `lemma_L_next`) | For hulls `IsHull` of all layers and a greedy chain, every `k ≤ S` and every `lam ≥ 0` with `lam_{k+1} ≤ lam ≤ lam_k` (`lam_0 = +infinity`, `lam_{S+1} = 0`): `D_k + lam C_k ≤ D(x) + lam C(x)` for every selection `x` of the instance (arbitrary distortions). |
| T1 | `everett_sufficiency` | `x` a selection that minimises `D + lam C` over all selections, `lam ≥ 0`: `OPT O (C x) = D x`. |
| T2, first claim | `breakpoint_exact` | Arbitrary costs and distortions: `OPT O (C_k) = D_k` for every greedy state `k ≤ S`. |
| T2, last state | `last_state_optimal` | `∑_i prunedMaxCost (O i) ≤ B` implies `OPT O B = D_S` (`prunedMaxCost` the largest cost of a pruned option; `hull_last_pruned`, `prunedMaxCost_eq` show it is the last hull vertex). |
| T2, gcd refinement | `OPT_gcd_reduce`, `breakpoint_exact_gcd` (port `gcd_budget_reduction`) | `g > 0` dividing every `c - c_i0`, `C0 ≤ B`: `OPT O B = OPT O (C0 + g ⌊(B - C0)/g⌋)`, and if `B^ = C_k` then `OPT O B = D_k`. |
| T3 (1), dual bound | `dual_bound_valid` | `D_k - (B - C_k) lam_{k+1} ≤ D(y)` for every feasible `y`, any `B`, `k ≤ S`, arbitrary distortions; proved by `Formal.Stats.LagrangeDual.weak_duality` applied to the selection space with `lam_{k+1}` and the infimum evaluated at `x^k` by Lemma L. |
| T3 (1)-(3), gap certificate | `gap_certificate` (with `step_relation`, `lamNext_conditions`) | `C_k ≤ B`, and `B < C_{k+1}` if `k < S`: `L(B) ≤ OPT(B) ≤ D_k`; `D_k - L(B) = (B - C_k) lam_{k+1} ≥ 0`; for `k < S` that is `< D_k - D_{k+1}`; `OPT(B) ≤ min(skipValue, D_k) ≤ D_k` with `skipValue` the greedy-skip value (feasible by `skip_feasible`), so the certified gap `U - L` is at least `U - OPT`. `step_relation` gives `D_k - D_{k+1} = lam_{k+1} (C_{k+1} - C_k)` and `C_k < C_{k+1}`. |
| T3 (2), gcd refinement | `gap_certificate_gcd` | `g > 0` dividing all `c - c_i0`, `C_k ≤ B^ < C_{k+1}`: `OPT(B) = OPT(B^)` and `(B^ - C_k) lam_{k+1} ≤ lam_{k+1} (Δc - g)`. |
| T4 | `uniform_lattice_exact` | All layers `LayerConvex` (every pruned option on the lower hull), hull edges all of cost `u` in every layer: for `C0 ≤ B`, `C_k ≤ B` and (`k = S` or `B < C_{k+1}`), `OPT O B = D_k`. The hull keeps collinear points (field `complete` of `IsHull`). |
| T4, necessity of collinear points | `counterexample_collinear` | Layers `[(1,6),(2,4),(3,2)]`, `[(1,5),(2,4)]`, `B = 3`: `OPT = 9`, the hull with collinear points has state 1 of cost 3 and `D = 9`; the hull without `(2,4)` (greedy states `(2,11)`, `(4,7)`) gives `D = 11`; and the shortened vertex list is not a hull of the layer (`¬ IsHull`). |
| T5 | `chain_dp_exact` | `u_i > 0` common divisors of `c_ij - c_i0` (gcd when positive) with `u_i ∣ u_{i+1}`, nonempty layers, `C0 ≤ B`, `R = B - C0`: the DP (`dpVal`, `dpStage`, `dpOpt`: start `⌊R/u_0⌋` with value 0, transitions `⌊(P - t)/r_i⌋` for `t ≤ P`, minimum value per `P'`, `r_last = 1`) returns `OPT O B`, for arbitrary real distortions. |
| T6 | `few_classes_exact`, `few_classes_greedy_last`, `topSum_eq_sorted` | Layers with contiguous equal steps `u_i = U (cl i)`, positive non-increasing drops, grouped by `cl`: `OPT(B)` is the minimum over class totals `t_c ≤ N_c`, `∑ t_c U_c ≤ B - C0` of `D0 - ∑_c topSum_c(t_c)`; restricting to the largest feasible `t_{c0}` (capped at `N_{c0}`) loses nothing. `topSum_c(t)` is the maximum total of `t` drops of class `c`, and `topSum_eq_sorted` shows it equals the first `t` entries (sum) of the multiset of the class's drops sorted in decreasing order. |
| T7 | `granularity_sandwich`, `granularity_exact` | `G ≥ 1`: `OPT(floor instance, ⌊B/G⌋) ≤ OPT(B) ≤ OPT(ceil instance, ⌊B/G⌋)` in `WithTop ℝ`; if `G` divides all costs both bounds equal `OPT(B)`. |
| T8 (1) | `reduced_cost_identity`, `Ldual_eq_dualL` | `Q > 0`: `Q D(y) = Q L(B) + ∑ R_{i,y_i} + P (B - C(y))` for every selection; `L(B) = ∑ min / Q - P B / Q` equals the T3 dual value when `lam_{k+1} = P/Q`. |
| T8 (2) | `reduced_cost_fixing` | `P ≥ 0`, `Q > 0`, `thr = Q (UB - L - eps)`: `thr ≤ 0` implies `UB - eps ≤ OPT`; otherwise every feasible `y` with `D(y) < UB - eps` has `∑ R + P (B - C(y)) < thr`, every used option has `R < thr`, and every prefix satisfies `R_partial + P max(0, B - C_partial - maxrem) < thr`. |
| T8 (3) | `state_dominance` | `C1 ≤ C2`, `R1 - P C1 ≤ R2 - P C2`: every completion feasible for state 2 is feasible for state 1 and its final value is no larger. |
| T8 (4) | `dp_complete`, `solver_correct` | Any stage sets `T t` satisfying the pruning contract `DPSpec` (only extensions by options with `R < thr`; every surviving extension is replaced only by a state with no larger cost and no larger `v`): every feasible `y` with `D(y) < UB - eps` is matched by a realised last-stage selection with `D ≤ D(y)`; with an incumbent the returned selection is feasible with `D ≤ OPT + eps`, `D = OPT` when `eps = 0`. |
| T9 | `certified_frontier`, `certified_frontier_nodes` | Exact optima `D_a`, `D_b` with `D_a - D_b ≤ eps`: a real selection `y` of cost `≤ a` has `D(y) = D_a`, and every `B ∈ [a, b]` has `OPT(B) ≤ D_a ≤ OPT(B) + eps`, `D(y) ≤ OPT(B) + eps`; for node lists with all consecutive gaps `≤ eps` every `B` in range lies in such an interval. |
| T10 | `separable_majorant`, `majorant_regret`, `weighted_am_gm_majorant` | Real normed slot spaces `V i`, loss `L` of class `C^2` on an open set containing `K = convexHull {θ0} ∪ {θ0 + Δ(x)}`, symmetric non-negative `Γ` with `|D²L(ξ)(slot i ∋ a, slot j ∋ b)| ≤ Γ_ij ‖a‖ ‖b‖` on `K`, `p > 0`: `Lw(x) ≤ L(θ0 + Δ(x)) - L(θ0) ≤ U(x)` with `γ_i = ∑_j Γ_ij p_j/p_i`; regret `L(x̂) - L(x*) ≤ U(x̂) - lb` for any lower bound `lb ≤ Lw(x*)`. |
| T11 | `cross_term_moments` | Probability space, independent (`iIndepFun`) square-integrable blocks `D_i = (Z i a)_a` with `E D_i = 0`, `E[D_i D_iᵀ] = s_i² I`, constant `H`: `E[X] = 0` and `Var[X] = ∑_{i<j} s_i² s_j² ‖H_ij‖_F²`. |
| C1 | `counterexample_C1` | `OPT = 120`, hull-greedy state 2 (cost 5) has `D = 141` (state 3 has cost 7 > 6), greedy-skip `140`, dual bound `116`, chain DP `120`. |
| C2 | `counterexample_C2` | `OPT = 90`, greedy state 0 (cost 2) has `D = 100`, state 1 has cost 4, dual bound `80`, the layer is not convex, chain DP and both granularity DPs (`G = 1`) give `90`. |
| C3 | `counterexample_C3`, `counterexample_C3_unbounded` | All `M ≥ 2`: `OPT = 3`, hull-greedy state 1 has cost `M + 2` and `D = M + 1`, greedy-skip `M + 1`; the ratio is unbounded. |
| C4 | `counterexample_C4` | `OPT = 31`, hull-greedy state 1 (cost 5) has `D = 37`, greedy-skip `36`, dual bound `29`. |

## Modelling assumptions taken as hypotheses

- A layer is a `Finset (ℕ × ℝ)` of options, so identical options are merged (the manuscript's
  tie-break "exactly one copy survives"); a selection picks one option per layer. Distortions are
  real, a superset of the rational case.
- The lower convex hull (collinear points kept) of a layer is supplied as data `H` with `IsHull`:
  vertices are options, cost strictly increasing, distortion strictly decreasing, slopes
  non-increasing, every option lies on or above the envelope (each vertex minimises `d + lam c` on
  its slope interval), and every pruned option minimising `d + lam c` for some `lam ≥ 0` is a
  vertex. Existence for every nonempty finite layer is `exists_hull`; uniqueness (`IsHull.unique`) is proved, so the hull is determined by the layer.
  The examples C1-C4 and the collinear witness exhibit hulls and verify `IsHull`.
- The hull greedy is the order `lyr` in which layers are advanced (`IsChain`). Every statement
  holds for every such order (any tie-breaking that keeps each layer's edges in order), which
  includes the manuscript's order; `exists_chain` shows an order exists. The model needs `m ≥ 1`
  for chains (`lyr : ℕ → Fin m`); `m = 0` is covered by `OPT_empty` and `empty_instance`.
- "Layer convex" is `LayerConvex`: every pruned option minimises `d + lam c` for some `lam ≥ 0`.
- T4 is proved for the original (possibly unpruned) options: dominated options are replaced by
  pruned ones below them, which is needed because a dominated option need not lie on the cost
  lattice.
- T5 and T2/T3 gcd refinements take `u` / `g` as any positive common divisor of the cost
  increments (the gcd, when positive, is an instance).
- T6: "sum of the `t` largest drops" is `topSum`, the maximum total of `t` drops of the class;
  `topSum_eq_sorted` proves it equals the sorted-prefix sum. The prefix property is the exchange
  lemma `exists_prefix`.
- T8 (4) treats the DP through its pruning contract `DPSpec` (stage sets, any tie-breaking,
  uniform treatment of single-option layers) rather than a particular implementation, and
  `UB`, `eps`, `P`, `Q` are real numbers (the integer case is an instance).
- T10: A1 is read as "`C^2` on an open set containing `K`" and `K` is taken as the convex hull of
  `θ0` together with the points `θ0 + Δ(x)` (see the note below). Slot spaces are real normed
  spaces (Euclidean/Frobenius norm is an instance); the bilinear operator-norm bound on the block
  `H_ij` is stated as `|H_ij(a, b)| ≤ Γ_ij ‖a‖ ‖b‖`.
- T11: independence is `iIndepFun` of the block vectors on an arbitrary probability space, with
  second moments only (`MemLp 2`); measurability of each coordinate is assumed.

## Notes on PROOF.md

- T10: with `K` the convex hull of the perturbed points alone, the Taylor segment from `θ0` to
  `θ0 + Δ(x)` lies in `K` only if `θ0 ∈ K`, which fails in general (for example when no option is
  the zero perturbation). The formal statement adds `θ0` to the generating set of `K`.
- T4 (proof): "every selection costs `C0` plus a multiple of `u`" holds for the pruned layers;
  dominated options need not respect the lattice. The conclusion is unaffected (dominance
  reduction), and the formal proof includes that step.
- T2/T3 gcd refinements need `g > 0` (the gcd is `0` when every layer has a single cost).

- Recorded 2026-12-07 in PROOF.md section 6: the corrected `K` of T10, the dominance reduction in
  T4's proof, and `g > 0` / positive units for T2, T3, T5.

## Not formalized

- Nothing about hull uniqueness remains open. The tie-breaking order does change the intermediate states `x^k` and the bracketing `D_k` inside a block of equal slopes (`tie_breaking_example`); only the slope sequence, tie-free states and `L(B)` are order-independent (the manuscript fixes ties by (layer, position), which is one such order).
- Complexity claims (`O(N log N)`, state counts, `O(∏ ...)`), the state-cap behaviour ("only
  `L(B)` and the incumbent are claimed" is covered only through `dual_bound_valid` and the
  feasibility of the incumbent), the numerical experiments of Sections 4 and 5, the literature
  statements, and the algorithmic procedure that splits frontier intervals by exact solves (only
  the guarantee for the resulting list of exact nodes, `certified_frontier(_nodes)`).
- T10 for a real network: the hypothesis A2 (a supremum over a region) is an assumption of the
  theorem, as in the manuscript.
- The checks of `solved/bit_allocation.py` against the Lean definitions (the Lean model is
  independent of the Python code).

## Trust

Kernel-checked; no `sorry`/`axiom`/`native_decide`. Axiom audit: `formal/FormalTests/Axioms.lean` (generated).
