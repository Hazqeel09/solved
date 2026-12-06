# Zero-sum gauge optimality, multi-information floor and Chow–Liu optimisation over spanning trees (Potts models)

## Setting

- Alphabet `Fin q` (`q ≥ 1`), `L ≥ 1` sites. All distributions are finite and, where logarithms occur, strictly positive.
- **Two-site block.** `J : [q₁] × [q₂] → ℝ`. Zero-sum projection `J̃(a,b) = J(a,b) − mean_b J(a,·) − mean_a J(·,b) + mean J`. A gauge shift is `J'(a,b) = J(a,b) + f(a) + g(b)`.
- **L-site model.** Fields `h i`, couplings `J i j` for `i < j`, energy `E(x) = Σ_i h_i(x_i) + Σ_{i<j} J_ij(x_i, x_j)`. A gauge shift adds `f_ij(a) + g_ij(b)` to `J_ij` and subtracts the induced site field `u_i(a) = Σ_{j>i} f_ij(a) + Σ_{j<i} g_ji(a)` from `h_i`. The Boltzmann law is `exp(−E)/Z`.
- **Rooted spanning trees.** A tree rooted at `r` is a parent function `par` with `par r = r` and every node reaching `r` by iterating `par` (`IsRootedTree`). Edges are `{i, par i}`, `i ≠ r`. There are `L^(L−2)` of them (Cayley), in bijection with undirected spanning trees. This bijection and the symmetry `I(X_i;X_j) = I(X_j;X_i)` (which makes the weight independent of the root) are used only informally.
- `p` strictly positive on `(Fin q)^L`, sum 1. `p_i`, `p_ij` marginals. `I(X_i;X_j)` mutual information, `TC(p) = KL(p ‖ ⊗p_i)`, `W(T) = Σ_{i≠r} I(X_i; X_{par i})`. A tree model is `q_T(x) = q_r(x_r) Π_{i≠r} q_i(x_i | x_{par i})` with positive normalised conditionals; `p_T` uses the marginals/conditionals of `p`.

## Results

1. (Ekeberg et al. 2013 set the gauge; the Pythagorean identity is elementary.) `zero_sum_gauge_optimality`: `J̃` has zero row and column sums; for every `f, g`, `‖J'‖² = ‖J̃‖² + ‖J' − J̃‖²`, so `‖J̃‖² ≤ ‖J'‖²` with equality iff `J' = J̃`.
2. `zero_sum_gauge_optimality_L`: the same block-wise for `J i j` over all pairs `(i,j)`, with the summed Frobenius norm.
3. `gauge_invariant_boltzmann` (two sites, `exp(h₁+h₂+J)/Z`, with zero-sum fields) and `gauge_invariant_energy_L`, `gauge_invariant_boltzmann_L` (L sites): the gauge shift with compensating fields leaves every energy and the Boltzmann law unchanged.
4. (Standard.) `multi_info_indep_floor`: `KL(p ‖ r₁⊗r₂) = I(X₁;X₂) + KL(p₁‖r₁) + KL(p₂‖r₂)`, hence `≥ I ≥ 0`.
5. (Chow–Liu 1968.) `chow_liu_tree_optimality`: for any parent function with `par i ≠ i` for `i ≠ r`: `KL(p ‖ p_T) = TC(p) − W(T)` and `KL(p ‖ p_T) ≤ KL(p ‖ q_T)` for every tree model on `T`.
6. (Chow–Liu 1968, finite alphabet.) `chow_liu_max_weight_tree`, for a fixed root `r`: (a) `KL(p‖p_T) = TC(p) − W(T)` for every rooted tree; (b) `KL(p‖p_T) ≤ KL(p‖q_T)` on each rooted tree; (c) a maximum-`W` rooted tree exists; (d) a maximum-`W` rooted tree `T*` satisfies `KL(p‖p_{T*}) ≤ KL(p‖q_T)` for every rooted tree `T` and every tree model `q_T`; (e) `W(T') < W(T) ⇒ KL(p‖p_T) < KL(p‖p_{T'})`.
7. (Standard Bregman identity of exponential families.) `potts_logz_convexity`: for `Z(θ) = Σ_x e^{θφ(x)}`, `ln Z(θ₂) − ln Z(θ₁) − (θ₂−θ₁)E_{θ₁}φ = KL(p_{θ₁}‖p_{θ₂}) ≥ 0`, and the Jensen gap `λ ln Z(θ₁) + (1−λ) ln Z(θ₂) − ln Z(θ_λ) = λ KL(p_{θ_λ}‖p_{θ₁}) + (1−λ) KL(p_{θ_λ}‖p_{θ₂}) ≥ 0`.

## Proofs

1. Row and column sums vanish by direct summation. With `J' − J̃ = f' + g'` (`f' = f − mean f + …` an additive separable function) and `J̃` zero-sum, the cross term `Σ J̃ (f'+g')` vanishes because every row and column of `J̃` sums to zero; this gives the Pythagorean split, hence the inequality and the equality case (the residual sum of squares is zero iff `J' = J̃`).
2. Apply 1 to each block and add.
3. `Σ_{i<j}(f_ij(x_i) + g_ij(x_j)) = Σ_i u_i(x_i)` by exchanging the order of summation, so `E` is unchanged; the Boltzmann law is a function of `E`. The two-site statement shifts `h, J` by a constant `c` and the ratio `e^{…}/Z` is invariant.
4. `log(p/(r₁r₂)) = log(p/(p₁p₂)) + log(p₁/r₁) + log(p₂/r₂)`; sum against `p`; `KL ≥ 0` by `log t ≤ t − 1` (Gibbs).
5. `p_T/Π p_i = Π_{i≠r} p_{i,par i}/(p_i p_{par i})`; taking `p`-expectations of the logarithm gives `TC − W`. For `q_T`: `KL(p‖q_T) − KL(p‖p_T) = KL(p_r‖q_r) + Σ_i E_{p_{par i}} KL(p_{i|par i} ‖ q_{i|par i}) ≥ 0`.
6. (a),(b) are 5 (acyclicity gives `par i ≠ i`; the uniform model supplies a normalised `q_T` for (a)). (c) The set of rooted trees is a finite nonempty subset of `Fin L → Fin L` (it contains the constant map `r`). (d) `KL(p‖p_{T*}) = TC − W(T*) ≤ TC − W(T) = KL(p‖p_T) ≤ KL(p‖q_T)`. (e) from (a).
7. `log(p_a/p_b)` is affine in `φ`, so `E_{θ₁}` of it is `(θ₁−θ₂)E φ + ln Z(θ₂) − ln Z(θ₁)`. The Jensen gap follows by applying this at `θ_λ` to both endpoints and using `λ(θ₁−θ_λ) + (1−λ)(θ₂−θ_λ) = 0`.

## Novelty and prior work

All results are known: Chow and Liu (1968, *IEEE Trans. Inf. Theory* 14(3):462–467; the maximum-weight mutual-information tree theorem is their main result, theorem number not verified here), the Potts gauge (Ekeberg et al. 2013, where the zero-sum "Ising" gauge is used), and the exponential-family Bregman identity (Wainwright and Jordan 2008, *Foundations and Trends in Machine Learning* 1(1–2), doi:10.1561/2200000001, the chapters on exponential families and conjugate duality; proposition number not verified). The Lean statements are a formalization; novelty is `known`. Search record (2026-12-06): web search for Lean/Mathlib formalizations of Chow–Liu trees returned none; the search may be incomplete. The earlier version of this entry claimed an optimality over trees and uniqueness that Lean did not state; Results 2 and 6 replace those claims.

## Verification

Lean module `formal/Formal/Physics/PottsGauge.lean`. `tests/test_potts_gauge.py` checks: brute-force enumeration of all parent functions equals `L^(L−2)` and the Prüfer enumeration of labelled trees; for every rooted tree the directly computed `KL(p‖p_T)` equals `TC − W` and the Prim/Chow–Liu tree attains the minimum over all trees (random positive `p` with fixed seeds, floats, non-certificate); a Markov chain is recovered with `KL = 0` and all other trees have positive KL; independent sites give ties; exact `Fraction` checks of L-site energy invariance and that no random gauge shift beats the zero-sum projection.

## Scope and limitations

- Normalisation of tree models `q_T` (they are probability distributions on rooted trees) is not formalized and not used; the inequalities are stated for positive normalised conditionals.
- Uniqueness of the maximum-weight tree is not claimed (ties occur, e.g. independent sites); only (e) strict improvement is proved.
- The bijection rooted parent functions ↔ undirected spanning trees and invariance of `W` under re-rooting are informal.
- Positivity of `p` is assumed throughout.
