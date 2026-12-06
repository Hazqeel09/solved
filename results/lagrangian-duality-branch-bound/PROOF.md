# Lagrangian weak duality, complementary slackness, pruning, Polyak steps, and dual concavity

## Setting

- `X` is an arbitrary set, `f : X → ℝ`, `g_1..g_m : X → ℝ`, multipliers `λ ∈ ℝ^m`. Primal feasibility of `x` means `g_i(x) ≤ 0` for all `i`.
- Lagrangian `L(x,λ) = f(x) + Σ_i λ_i g_i(x)`.
- Dual function `d(λ) = inf_x L(x,λ)` (a real infimum). When `L(·,λ)` is unbounded below the true value is `−∞`; the Lean statements therefore assume `BddBelow` of the range of `L(·,λ)` whenever `d(λ)` is used.
- No convexity is assumed in results 1–4 except where stated; result 5 (Polyak) is in a real inner product space and uses the subgradient inequality in the stated form.

## Results

1. (Pointwise bound) For feasible `x` and `λ ≥ 0`, `L(x,λ) ≤ f(x)`. Lean: `lagrangian_le_primal`.
2. (Weak duality; Boyd–Vandenberghe 2004, §5.1.3) If `L(·,λ)` is bounded below, `λ ≥ 0`, and `x` is feasible, then `d(λ) ≤ f(x)`. Proved from the definition of `d` as an infimum. Lean: `weak_duality`.
3. (Complementary-slackness certificate; Boyd–Vandenberghe §5.5.2) If `x*` is primal feasible, minimizes `L(·,λ)` over `X`, `λ ≥ 0` and `λ_i g_i(x*) = 0` for all `i`, then `L(x*,λ) = f(x*)` and `f(x*) ≤ f(x)` for every feasible `x`, so `x*` is globally primal optimal. Without feasibility of `x*` only the inequality over feasible `x` holds. Lean: `comp_slack_cert`.
4. (Pruning lemma) If `lb ≤ f(x)` for all `x ∈ S` and `f(x_inc) ≤ lb`, then `f(x_inc) ≤ f(x)` for all `x ∈ S`. This is transitivity of `≤`, stated in the vocabulary of branch and bound. Lean: `bnb_prune_sound`. Its dual-bound instance: if `L(·,λ)` is bounded below, `λ ≥ 0` and `f(x_inc) ≤ d(λ)`, then `f(x_inc) ≤ f(x)` for all feasible `x`. Lean: `prune_by_dual_bound`.
5. (Polyak step; Polyak 1969) In a real inner product space, if `g ≠ 0`, `f_x > f*` and `f_x − f* ≤ ⟨g, x − x*⟩` (the subgradient inequality `f* = f(x*) ≥ f(x) + ⟨g, x* − x⟩`), then for `η = (f_x−f*)/‖g‖²` and `x⁺ = x − ηg`: `‖x⁺−x*‖² ≤ ‖x−x*‖² − (f_x−f*)²/‖g‖²`, in particular `‖x⁺−x*‖² < ‖x−x*‖²`. Lean: `polyak_step_contract`.
6. (Concavity of the dual function) If `L(·,λ¹)`, `L(·,λ²)` are bounded below, `X` is nonempty and `θ ∈ [0,1]`, then `L(·, θλ¹+(1−θ)λ²)` is bounded below and `θ d(λ¹) + (1−θ) d(λ²) ≤ d(θλ¹+(1−θ)λ²)`. Lean: `dualFn_concave`.

## Proofs

1. `Σ λ_i g_i(x) ≤ 0` because each term is a nonnegative times a nonpositive.
2. `d(λ) ≤ L(x,λ)` by the definition of the infimum (`ciInf_le`, needing the lower bound), then result 1.
3. `f(x*) = L(x*,λ)` by complementary slackness; for feasible `x`, `L(x*,λ) ≤ L(x,λ) ≤ f(x)` by minimality and result 1.
4. `f(x_inc) ≤ lb ≤ f(x)`. The dual-bound instance combines it with result 2.
5. Expand `‖x−x*−ηg‖² = ‖x−x*‖² − 2η⟨g,x−x*⟩ + η²‖g‖²`, use `⟨g,x−x*⟩ ≥ f_x−f*` and `η‖g‖² = f_x−f*`.
6. `L(x, θλ¹+(1−θ)λ²) = θL(x,λ¹)+(1−θ)L(x,λ²)` (affine in `λ`), and `d(λ^i) ≤ L(x,λ^i)`; so `θd(λ¹)+(1−θ)d(λ²)` is a lower bound of the range, which gives both claims (`le_ciInf`).

## Novelty and prior work

Known. All results are textbook (Boyd and Vandenberghe 2004, Ch. 5; Polyak 1969 for the step size; Polyak's step is also in Boyd, Xiao and Mutapcic's subgradient-method notes, not checked here). The entry is a Lean formalization with no claimed new mathematics. Result 4 is `le_trans`; its content is only the bookkeeping of the pruning rule. The earlier version of this entry assumed `d ≤ L(x*,λ)` as a hypothesis for "weak duality" and proved concavity only pointwise for the Lagrangian; both are replaced. Strong duality (Slater) and convergence of subgradient methods are not treated.

## Verification

Lean module `formal/Formal/Stats/LagrangeDual.lean`. Python `solved/lagrange_dual.py` and `tests/test_lagrange_dual.py` (exact `Fraction`): on a finite ground set the dual function is computed by exhaustive minimum and the primal optimum by exhaustive search over feasible points; weak duality and concavity are checked on random multipliers; a zero-gap instance with complementary slackness and a finite nonconvex instance with a positive duality gap are included; pruning is checked against exhaustive search; the Polyak step is checked on `f(x)=|x₁|+2|x₂|` (contraction) and `|x|` (equality case: the step lands on the minimizer).

## Scope and limitations

- No strong-duality, KKT-necessity or convergence statements.
- Branch-and-bound correctness of a full algorithm (finite tree, termination) is not formalized; only the pruning rule.
- Dual function values for unbounded `L(·,λ)` (`−∞`) are excluded by hypothesis, not modelled.
