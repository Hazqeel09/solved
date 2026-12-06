# Statement correspondence: `lagrangian-duality-branch-bound`

Module: `formal/Formal/Stats/LagrangeDual.lean`, namespace `Formal.Stats.LagrangeDual`, Lean 4 with Mathlib (toolchain pinned in `formal/lean-toolchain`). Definitions: `lagrangian f g lam x = f x + Σ i, lam i * g i x`, `dualFn f g lam = ⨅ x, lagrangian f g lam x`.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.LagrangeDual.lagrangian_le_primal` | `∀ i, g i x ≤ 0`, `∀ i, 0 ≤ lam i` ⟹ `lagrangian f g lam x ≤ f x`. |
| 2 | `Formal.Stats.LagrangeDual.weak_duality` | `BddBelow (range (lagrangian f g lam))`, `∀ i, g i x ≤ 0`, `∀ i, 0 ≤ lam i` ⟹ `dualFn f g lam ≤ f x`. |
| 3 | `Formal.Stats.LagrangeDual.comp_slack_cert` | `lam ≥ 0`, `xStar` feasible, `xStar` minimizes the Lagrangian, `∀ i, lam i * g i xStar = 0` ⟹ `lagrangian f g lam xStar = f xStar`, `xStar` feasible, and `∀ x feasible, f xStar ≤ f x`. |
| 4 | `Formal.Stats.LagrangeDual.bnb_prune_sound` | `∀ x ∈ S, lb ≤ f x`, `f xInc ≤ lb` ⟹ `∀ x ∈ S, f xInc ≤ f x` (transitivity). |
| 4 | `Formal.Stats.LagrangeDual.prune_by_dual_bound` | `BddBelow` range, `lam ≥ 0`, `f xInc ≤ dualFn f g lam` ⟹ `∀ x feasible, f xInc ≤ f x`. |
| 5 | `Formal.Stats.LagrangeDual.polyak_step_contract` | Real inner product space, `g ≠ 0`, `fStar < fx`, `fx − fStar ≤ ⟨g, x − xStar⟩` ⟹ with `eta = (fx−fStar)/‖g‖²`, `‖x − eta•g − xStar‖² ≤ ‖x−xStar‖² − (fx−fStar)²/‖g‖²` and `< ‖x−xStar‖²`. |
| 6 | `Formal.Stats.LagrangeDual.dualFn_concave` | `Nonempty X`, `0 ≤ θ ≤ 1`, `BddBelow` for `lam1` and `lam2` ⟹ `BddBelow` for the convex combination and `θ·dualFn lam1 + (1−θ)·dualFn lam2 ≤ dualFn (θ lam1 + (1−θ) lam2)`. |

## Modelling assumptions taken as hypotheses

`BddBelow` of the Lagrangian range wherever `dualFn` appears (otherwise Mathlib's real `⨅` returns the junk value `0`, and the dual value is mathematically `−∞`). In result 5 the subgradient inequality is the stated hypothesis `fx − fStar ≤ ⟨g, x − xStar⟩`.

## Not formalized

Strong duality and Slater's condition; KKT necessity; convergence of subgradient or Polyak methods; correctness of a full branch-and-bound algorithm; that a convex function's subgradient gives hypothesis 5 (the inequality is assumed directly).

## Trust

Kernel-checked by Lean. The axiom audit is `formal/FormalTests/Axioms.lean`, which is generated from the catalogue.
