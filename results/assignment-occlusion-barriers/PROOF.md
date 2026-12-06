# Assignment: noise margins, LP integrality via Birkhoff–von Neumann, Kuhn dual certificates, and an occlusion horizon derived from a variance recursion

## Setting

Motivation only: identity assignment of tracked targets and coasting through occlusion. `ι` is a finite index set; `E` a real inner product space; costs are real. `Perm ι` is the set of bijections. The assignment cost of `σ` is `Σ_i C i (σ i)`.
Modelling assumption (occlusion): no measurement update during occlusion and the scalar state is a random walk, so the predicted variance obeys `P(k+1) = P(k) + Q` (Kalman prediction with `F = 1`).

## Results

1. (Noise margin, 2 targets, sharp) `‖z_i − x_i‖ ≤ r`, `2r < ‖x₁−x₂‖` implies `‖z₁−x₁‖²+‖z₂−x₂‖² < ‖z₁−x₂‖²+‖z₂−x₁‖²`; at separation exactly `2r` there is a tie witness on ℝ. Lean: `Formal.Stats.AssignOcclusion.hungarian_zero_swap`.
2. (Noise margin, n targets) If `‖z_i−x_i‖ ≤ r` and `2r < ‖x_i−x_j‖` for all `i ≠ j`, then every permutation `σ ≠ 1` has strictly larger squared cost than the identity. Lean: `Formal.Stats.AssignOcclusion.hungarian_n_target_unique`. Sharpness is proved only for `n = 2` (R1).
3. (LP integrality; Birkhoff 1946 (G. Birkhoff, "Tres observaciones sobre el algebra lineal", Univ. Nac. Tucuman Rev. Ser. A 5:147-151), von Neumann 1953, via Mathlib's Birkhoff theorem) For every real `C`, some permutation `σ` has `P_σ` doubly stochastic, `⟨C,P_σ⟩ = Σ C i (σ i)`, and `Σ C i (σ i) ≤ ⟨C,M⟩` for every doubly stochastic `M`. So the LP relaxation optimum equals the minimum assignment cost and is attained at a permutation matrix. Lean: `Formal.Stats.AssignOcclusion.assignment_lp_integrality`.
4. (Kuhn optimality criterion; Kuhn 1955) If `u i + v j ≤ C i j` for all `i,j`: every permutation costs `≥ Σu+Σv`; `σ` attains equality iff all its edges are tight; any tight `σ` is an optimal assignment. Lean: `Formal.Stats.AssignOcclusion.assignment_dual_certificate`. Existence of such `u,v` (strong duality, Egerváry) is NOT proved here.
5. (Elementary) For `Δ>0, σ>0, δ∈(0,1/2]`: `½ exp(−Δ²/(8σ²)) ≤ δ ⇔ √(8 ln(1/(2δ))) ≤ Δ/σ`. Lean: `Formal.Stats.AssignOcclusion.gaussian_swap_bound`. This inverts a given Chernoff-form expression; it does not derive a Gaussian tail bound.
6. (Elementary) `0 < Δ_f/σ_f ≤ √((Δ/σ)²+(Δ_f/σ_f)²)` for all `Δ`, with equality at `Δ=0`. Lean: `Formal.Stats.AssignOcclusion.spectral_collision_sep`.
7. (Elementary) For `P₀ ≥ 0`, `Q,R_cap,κ > 0`, `k : ℕ`: `κ√(P₀+kQ) ≤ R_cap ⇔ k ≤ ((R_cap/κ)²−P₀)/Q`. Lean: `Formal.Stats.AssignOcclusion.safe_occlusion_kmax`.
8. (Derived horizon with attainment) The recursion gives `P(k) = P₀ + kQ` (`Formal.Stats.AssignOcclusion.occludedVar_closed`). If `P₀ ≤ (R_cap/κ)²` and `K = ⌊((R_cap/κ)²−P₀)/Q⌋`, then `κ√P(k) ≤ R_cap ⇔ k ≤ K`; `K` is safe and `K+1` is not. Lean: `Formal.Stats.AssignOcclusion.safe_horizon_floor`.
9. (Elementary corollary of R8) With `blindCost = k_go c + (C if the envelope exceeds R_cap at k_go else 0)`, `c,C>0`: if `k_go ≤ K` the cost is `k_go c`; if `K < k_go` it is `k_go c + C`, strictly above every abort cost `a ≤ C`. Lean: `Formal.Stats.AssignOcclusion.blind_vs_abort` (cost defined by `Formal.Stats.AssignOcclusion.blindCost`). The cost model is a modelling choice and the strict inequality is a positivity fact; the content is the penalty trigger of R8.

## Proofs

R2. For `σ i ≠ i`: `‖x_i−x_{σ i}‖ ≤ ‖x_i−z_i‖+‖z_i−x_{σ i}‖` forces `‖z_i−x_{σ i}‖ > r ≥ ‖z_i−x_i‖`; for `σ i = i` the terms agree; some `i` is moved since `σ ≠ 1`; sum.
R3. Mathlib's `exists_eq_sum_perm_of_mem_doublyStochastic` writes `M = Σ_τ w_τ P_τ`, `w ≥ 0`, `Σ w = 1`; hence `⟨C,M⟩ = Σ_τ w_τ cost(τ) ≥ min_τ cost(τ)`; the minimiser `σ` exists (finite set) and `⟨C,P_σ⟩ = cost(σ)`.
R4. `cost(σ) − Σu − Σv = Σ_i (C i (σ i) − u i − v (σ i)) ≥ 0` (reindex `Σ v(σ i) = Σ v`); a sum of nonnegatives vanishes iff each term does.
R8. Induction for the closed form; R7 plus `Nat.le_floor_iff`.
R9. By R8 the penalty fires exactly when `K < k_go`; then `k_go ≥ 1` and `c > 0` give `k_go c > 0`, so `a ≤ C < k_go c + C`.
R1, R5 to R7. Elementary; see Lean.

## Novelty and prior work

`novelty: known`. R3 is the standard Birkhoff–von Neumann argument for the assignment polytope (Birkhoff 1946; von Neumann 1953) and is deduced from Mathlib's Birkhoff theorem; R4 is Kuhn 1955 and Munkres 1957; the recursion in R8 is the Kalman prediction step (Kalman 1960; multi-target setting: Reid 1979). Search record 2026-12-06: arXiv API (Hungarian algorithm formal verification; assignment Birkhoff Lean), web search (proof-assistant formalizations of the Hungarian algorithm, found none; a 2026 ITP paper on primal-dual matching was seen but not inspected), Mathlib grep (`Mathlib/Analysis/Convex/Birkhoff.lean` provides Birkhoff's theorem, no assignment LP statement found). No earlier Lean statement of R3/R4 in this exact form found; the search may be incomplete. Nothing is claimed as new research.

## Verification

Lean: `formal/Formal/Stats/AssignOcclusion.lean`. Python `tests/test_assign_occlusion.py`: an exact-`Fraction` Hungarian implementation checked against brute force over all permutations on random matrices up to `6×6`, with dual feasibility, tightness and equality `Σu+Σv = optimum` on each instance; weak duality for non-tight potentials; ties and `1×1`; noise-margin uniqueness by brute force for 4 targets and the 2-target tie; the occlusion horizon against the iterated recursion (squared comparison, no square roots), boundary equality case, no-safe-step case, blind cost versus abort; input validation.

## Scope and limitations

Strong duality (existence of `u,v`) and correctness of the Hungarian algorithm itself are not formalized. The Gaussian swap bound is a given expression, not derived. The occlusion model is scalar; abort cost is a parameter.
