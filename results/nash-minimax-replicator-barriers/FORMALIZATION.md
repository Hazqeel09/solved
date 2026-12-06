# Statement Correspondence: `nash-minimax-replicator-barriers`

Module: `formal/Formal/Stats/NashMinimax.lean`, namespace `Formal.Stats.NashMinimax`; imports
`Formal.Stats.Divergence` (for `Solved.Stats.finKL`) and Mathlib's `Mathlib.Topology.Sion`.
Toolchain: Lean 4.34.1 / Mathlib (see `formal/lean-toolchain`). `payoff A x y = sum_i sum_j x i * A i j * y j`.

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 | `Formal.Stats.NashMinimax.weak_minimax_finite` | For finite nonempty `X`, `Y` and `f : X -> Y -> R`: `iSup x, iInf y, f x y <= iInf y, iSup x, f x y`. |
| 2 | `Formal.Stats.NashMinimax.von_neumann_minimax` | For finite nonempty `I`, `K`, `A : I -> K -> R`: exist `xs, ys, v` with `xs in stdSimplex R I`, `ys in stdSimplex R K`, `forall y' in stdSimplex R K, v <= payoff A xs y'` and `forall x' in stdSimplex R I, payoff A x' ys <= v`. |
| 3a | `Formal.Stats.NashMinimax.exploitability_nonneg` | For `x`, `y` in the simplices: `0 <= exploitability A x y`. |
| 3b | `Formal.Stats.NashMinimax.exploitability_eq_zero_iff` | For `x`, `y` in the simplices: `exploitability A x y = 0` iff (`forall x' in simplex, payoff A x' y <= payoff A x y`) and (`forall y' in simplex, payoff A x y <= payoff A x y'`). `exploitability = rowBR - colBR` with `rowBR A y = sup'_i sum_j A i j y j`, `colBR A x = inf'_j sum_i x i A i j`. |
| 4 | `Formal.Stats.NashMinimax.replicator_kl_conserved` | For `A`, strictly positive `xs, ys` summing to 1 with `sum_j A i j ys j = v` for all `i` and `sum_i xs i A i j = v` for all `j`; functions `x : R -> I -> R`, `y : R -> K -> R` strictly positive with `sum_i x t i = 1`, `sum_j y t j = 1`, and `HasDerivAt (fun s => x s i) (x t i * (sum_j A i j y t j - payoff A (x t) (y t))) t`, `HasDerivAt (fun s => y s j) (y t j * (payoff A (x t) (y t) - sum_i x t i A i j)) t` for all `t`, `i`, `j`: for all `s, t`, `finKL xs (x t) + finKL ys (y t) = finKL xs (x s) + finKL ys (y s)`. |
| 5a | `Formal.Stats.NashMinimax.rps_uniform_guarantee` | `rpsPayoff (1/3) (1/3) (1/3) q1 q2 q3 = 0` for all reals `q1 q2 q3`, and the three pure-vs-counter payoffs are `-1`. |
| 5b | `Formal.Stats.NashMinimax.two_by_two_saddle` | For `a b c d > 0` and any reals `p q`: `p*, q* in (0,1)`, `u p* q = v*` and `u p q* = v*` with the formulas of PROOF.md. |

## Modelling assumptions taken as hypotheses

* Result 4: the interior-equilibrium equations (`A ys = v`, `xs^T A = v`), positivity and
  simplex-valuedness of the solution, and the replicator ODE itself are hypotheses.
  The Lean statement does not assert that such solutions exist.

## Not formalized

Existence of replicator solutions or of an interior equilibrium; recurrence/Poincare statements;
Nash's theorem for general games; Sion's theorem itself is taken from Mathlib, not re-proved.

## Trust

Kernel-checked; no `sorry`, `axiom`, `native_decide`. `von_neumann_minimax` depends on Mathlib's
`Sion.exists_isSaddlePointOn` and its standard-axiom dependencies. The axiom audit is generated in
`formal/FormalTests/Axioms.lean` from the catalogue (integrator).
