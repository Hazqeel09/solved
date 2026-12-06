# Finite flow-matching identities: straight-path kinetic-energy floor, conditional-mean decompositions, 1D sorted matching

## Setting

`E` is a real inner-product space (Lean: `InnerProductSpace R E`). `N, M >= 1` are finite counts; weights `w` are nonnegative with `sum w = 1`. Everything is a finite-sample identity or inequality. **Modelling assumption (motivation only, not used by any proof):** in flow matching (Lipman et al. 2023) and rectified flow (Liu, Gong and Liu 2023) the regression target at a point `(t, x)` is a weighted average of conditional velocities; Results 2, 3, 6 are the finite-sample algebra of that average. The continuous Benamou-Brenier formulation (Benamou and Brenier 2000), the ODE flow, the marginal vector field and reflow are not formalized.

## Results

1. **Discrete kinetic-energy floor** (Cauchy-Schwarz/Jensen for sums). For `v : Fin N -> E`, `D = sum v_k`: `N sum ||v_k||^2 = ||D||^2 + N sum ||v_k - D/N||^2`, hence `||D||^2 <= N sum ||v_k||^2`, with equality iff `v_k = D/N` for all `k`. In words: among increment sequences with fixed total displacement, constant-velocity (straight) ones uniquely minimize discrete kinetic energy. Lean: `Formal.Physics.FlowMatching.kinetic_energy_floor`, `Formal.Physics.FlowMatching.kinetic_energy_floor_eq_iff`.
2. **Conditional-mean energy decomposition** (bias-variance identity). For `v : Fin M -> E`, `vbar = sum w_i v_i`: `sum w_i ||v_i||^2 = ||vbar||^2 + sum w_i ||v_i - vbar||^2`; so `||vbar||^2 <= sum w_i ||v_i||^2`, with equality iff `v_i = vbar` whenever `w_i > 0`. Lean: `Formal.Physics.FlowMatching.conditional_mean_energy_decomposition`, `Formal.Physics.FlowMatching.conditional_mean_energy_eq_iff`.
3. **Jensen step** (Jensen 1906). For convex `c : E -> R`: `c(vbar) <= sum w_i c(v_i)`. This is the one-step inequality behind the transport-cost non-increase of rectified flow (Liu et al. 2023, Thm 3.5); that theorem itself is not formalized. Lean: `Formal.Physics.FlowMatching.conditional_mean_convex_cost_le`.
4. **Mean-velocity error.** `||N^{-1} sum v_k - v0|| <= N^{-1} sum ||v_k - v0||`, and the left side is `0` if all `v_k = v0`. Lean: `Formal.Physics.FlowMatching.mean_velocity_error_le`.
5. **Sorted matching in 1D** (rearrangement inequality; Santambrogio 2015, Sec. 2.2). If `x, y : Fin n -> R` monovary (`y_i < y_j -> x_i <= x_j`), then for every permutation `sigma`, `sum (x_i - y_i)^2 <= sum (x_i - y_{sigma i})^2`. Two-point identity: for `x0 < x1`, `y0 < y1`, `(x0-y1)^2 + (x1-y0)^2 - (x0-y0)^2 - (x1-y1)^2 = 2(x1-x0)(y1-y0) > 0`. Lean: `Formal.Physics.FlowMatching.monotone_coupling_optimal`, `Formal.Physics.FlowMatching.two_point_crossing_penalty`.
6. **Conditional loss decomposition** (finite, pointwise version of the computation in Lipman et al. 2023, Thm 2). For `u in E`: `sum w_i ||u - v_i||^2 = ||u - vbar||^2 + sum w_i ||v_i - vbar||^2`, so the loss exceeds its minimum by `||u - vbar||^2` and equals the minimum iff `u = vbar`. Lean: `Formal.Physics.FlowMatching.conditional_loss_decomposition`, `Formal.Physics.FlowMatching.conditional_loss_minimizer_unique`.

## Proofs

**1.** `sum_k (v_k - vbar) = 0` for `vbar = D/N`, so expanding `||v_k||^2 = ||v_k - vbar||^2 + 2<v_k - vbar, vbar> + ||vbar||^2` and summing gives `sum ||v_k||^2 = sum ||v_k - vbar||^2 + N||vbar||^2`; `N||vbar||^2 = ||D||^2/N`. Equality iff `sum ||v_k - vbar||^2 = 0` iff each `v_k = vbar`. **2.** Same expansion with weights; equality iff the variance term, a sum of nonnegative terms, vanishes. **3.** Jensen's inequality for finite convex combinations (Mathlib `ConvexOn.map_sum_le`). **4.** Triangle inequality on `N^{-1} sum (v_k - v0)`. **5.** `sum (x_i - y_{sigma i})^2 = sum x^2 + sum y^2 - 2 sum x_i y_{sigma i}` (permutation invariance of `sum y^2`), and the rearrangement inequality `sum x_i y_{sigma i} <= sum x_i y_i` for monovarying sequences (Mathlib `Monovary.sum_mul_comp_perm_le_sum_mul`; Hardy, Littlewood and Polya, Inequalities, Thm 368). **6.** Expand `||u - v_i||^2 = ||u - vbar||^2 + 2<u - vbar, vbar - v_i> + ||vbar - v_i||^2`; `sum w_i (vbar - v_i) = 0`.

## Novelty and prior work

Known; no novelty is claimed. These are elementary identities used throughout the flow-matching literature (Lipman et al. 2023, Thm 2 and Sec. 4; Liu et al. 2023, Sec. 3) and classical optimal-transport facts (Santambrogio 2015; Benamou and Brenier 2000 for the continuous action). The earlier version of this entry described Result 1 as the Benamou-Brenier action and Result 2 as rectified-flow "contraction"; neither claim is supported by what is proved, and the entry now says so.

## Verification

Lean module `formal/Formal/Physics/FlowMatching.lean`. Python (`solved/flow_matching.py`, `tests/test_flow_matching.py`): exact `Fraction` identities on seeded random instances; brute-force enumeration over all integer increment triples with fixed sum (minimum action equals `||D||^2`); brute-force enumeration of all permutations as the oracle for sorted matching (random instances, ties, `n = 1`); a rational grid scan showing the loss is minimized only at `vbar`; validation errors.

## Scope and limitations

Not claimed: the continuous Benamou-Brenier theorem; the rectified-flow marginal-preservation or cost-non-increase theorems (Liu et al. 2023, Thm 3.3, 3.5); reflow contraction or straightening; the equivalence of the flow-matching and conditional flow-matching gradients over a continuous data distribution; any statement about generative-model quality.
