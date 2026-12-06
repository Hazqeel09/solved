# Formalization: `active-design-optimality`

- **Module:** [`formal/Formal/Stats/ExperimentalDesign.lean`](../../formal/Formal/Stats/ExperimentalDesign.lean)
- **Namespace:** `Solved.Stats.Design`
- **Toolchain:** Lean 4.34.1 + Mathlib (commit pinned in `formal/lake-manifest.json`)

Definitions: `rankOne v = vecMulVec v v`; `quadForm A u v = u ⬝ᵥ (A *ᵥ v)`;
`mutualInfoGain A B = (1/2) * Real.log (B.det / A.det)`; `infoMatrix φ w = ∑ x, w x • rankOne (φ x)`;
`precisionOf A v S = A + ∑ i ∈ S, rankOne (v i)`; `gaussianMI A v S = mutualInfoGain A (precisionOf A v S)`.

| PROOF.md result | Lean theorem (`Solved.Stats.Design.*`) | Exact content of the Lean statement |
|---|---|---|
| 1 | `sherman_morrison_update` | `A.PosDef`; with `s = quadForm A⁻¹ v v`, `B = A + rankOne v`: `B⁻¹ = A⁻¹ - (1/(1+s)) • rankOne (A⁻¹ *ᵥ v)`, `quadForm A⁻¹ u u - quadForm B⁻¹ u u = quadForm A⁻¹ u v ^ 2 / (1+s)`, and this drop is `≥ 0`. |
| 2 | `matrix_det_lemma` | (i) for all `u v`: `(1 + vecMulVec u v).det = 1 + v ⬝ᵥ u`; (ii) for `A.PosDef`: `(A + rankOne v).det = A.det * (1 + quadForm A⁻¹ v v)` and `mutualInfoGain A (A + rankOne v) = (1/2) * log (1 + quadForm A⁻¹ v v)`. |
| 3 | `mi_monotone_submodular` | `A.PosDef`: `0 ≤ mutualInfoGain A (A + rankOne v)`; `mutualInfoGain (A + rankOne w) (A + rankOne w + rankOne v) ≤ mutualInfoGain A (A + rankOne v)`; and equality of the last pair iff `quadForm A⁻¹ v w = 0`. (One-step statement only; not the set-function statement.) |
| 3' | `gaussian_mi_set_function_monotone_submodular` | `A.PosDef`, `v : ι → n → ℝ`, `[DecidableEq ι]`: `gaussianMI A v ∅ = 0`; `S ⊆ T → gaussianMI A v S ≤ gaussianMI A v T`; and `S ⊆ T → ∀ x, gaussianMI A v (insert x T) - gaussianMI A v T ≤ gaussianMI A v (insert x S) - gaussianMI A v S`. Auxiliary lemmas: `precisionOf_posDef`, `gaussianMI_insert`, `quadForm_inv_precisionOf_anti`, `gaussianMI_mono_union`. |
| 4 | `two_candidate_corr_loss` | `A.PosDef`: `(A + rankOne v₁ + rankOne v₂).det / A.det = (1+s₁)(1+s₂) - c^2` and `mutualInfoGain A (A + rankOne v₁ + rankOne v₂) ≤ (1/2) log (1+s₁) + (1/2) log (1+s₂)`. |
| 5 | `batch_mi_subadditive` | for all `k`, `A.PosDef`, `v : Fin k → n → ℝ`: `mutualInfoGain A (A + ∑ i, rankOne (v i)) ≤ ∑ i, (1/2) * log (1 + quadForm A⁻¹ (v i) (v i))`. |
| 6 | `equicorrelated_batch_mi` | `0 < k`, `0 < s`: for all `ρ` with `0 < 1 + (1-ρ)s`, `det (1 + equicorrGram k s ρ) = (1+(1-ρ)s)^(k-1) * (1+(1+(k-1)ρ)s)`; and for `2 ≤ k`, `0 ≤ ρ₁ < ρ₂ ≤ 1` the determinant at `ρ₂` is strictly smaller than at `ρ₁`. |
| 7 | `kiefer_wolfowitz_equiv` | `α` finite nonempty, `n` finite, `w ≥ 0`, `∑ w = 1`, `(infoMatrix φ w).PosDef`, `M = infoMatrix φ w`, `d = card n`: `∑ x, w x * quadForm M⁻¹ (φ x) (φ x) = d`; `∃ x, d ≤ quadForm M⁻¹ (φ x) (φ x)`; for each `x`, `HasDerivAt (fun t => log ((1-t)•M + t•rankOne (φ x)).det) (quadForm M⁻¹ (φ x) (φ x) - d) 0`; and [for every simplex `w'` with `(infoMatrix φ w').PosDef`, `det (infoMatrix φ w') ≤ det M`] `↔` [`∀ x, quadForm M⁻¹ (φ x) (φ x) ≤ d`]. |
| 7' | `exists_d_optimal_design` | `α` finite nonempty; if `∃ w₀ ≥ 0, ∑ w₀ = 1, (infoMatrix φ w₀).PosDef`, then `∃ w ≥ 0, ∑ w = 1, (infoMatrix φ w).PosDef` with `det (infoMatrix φ w') ≤ det (infoMatrix φ w)` for **every** `w' ≥ 0, ∑ w' = 1`. |
| 8 | `a_opt_d_opt_trace_chain` | `n` finite nonempty, `Λ.PosDef`, `d = card n`: `(Λ.trace / d)⁻¹ ≤ Λ.det ^ (-(1/d)) ≤ Λ⁻¹.trace / d`. |
| 9 | `greedy_submodular_ratio` | `f : Finset α → ℝ`, `f ∅ = 0`, monotone, diminishing returns (`A ⊆ B → f (insert x B) - f B ≤ f (insert x A) - f A`); `O ⊆ U`, `0 < |O|`, `S 0 = ∅`, and `hgreedy : ∀ t, ∀ x ∈ U, f (insert x (S t)) - f (S t) ≤ f (S (t+1)) - f (S t)`: with `k = |O|`, `f O - f (S (t+1)) ≤ (1-1/k)(f O - f (S t))`; `(1-(1-1/k)^m) * f O ≤ f (S m)`; `(1 - exp (-1)) * f O ≤ f (S |O|)`. |
| 9' | `greedy_gaussian_mi_ratio` | Result 9 specialised to `f = gaussianMI A v`, for `A.PosDef`; the hypotheses `f ∅ = 0`, monotone, submodular are discharged by result 3'. |

## Modelling assumptions taken as hypotheses

None are used as hypotheses. The Gaussian reading of `mutualInfoGain` (precision update of a Gaussian
prior) is motivation only: Lean defines `mutualInfoGain A B` as `(1/2) log (det B / det A)`, and nothing is
proved about Gaussian measures.

## Not formalized

- Kiefer–Wolfowitz for continuous (compact) design spaces and the general Equivalence Theorem for other
  optimality criteria.
- Uniqueness of the D-optimal information matrix.
- Approximate/lazy greedy, and any statement about expected information gain of a sequential experiment.
- The source results are cited from Kiefer–Wolfowitz (1960), Nemhauser–Wolsey–Fisher (1978),
  Srinivas et al. (2012), Pukelsheim (2006); their proofs are not reproduced
  from those sources.

## Trust

All theorems are kernel-checked. The generated file
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) records for each theorem listed in
the catalogue that it depends only on `propext`, `Classical.choice`, `Quot.sound`. The repository checker
rejects `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `unsafe` and
`debug.skipKernelTC`.
