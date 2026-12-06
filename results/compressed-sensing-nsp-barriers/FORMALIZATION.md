# Statement Correspondence — `compressed-sensing-nsp-barriers`

Module: [SparseNSP.lean](../../formal/Formal/Geometry/SparseNSP.lean), namespace `Formal.Geometry.SparseNSP`.  Toolchain: Lean 4.34.1 with Mathlib (pinned by `formal/lake-manifest.json`).

Objects: the sensing matrix is `A : Matrix κ ι ℝ` (`[Fintype ι] [Fintype κ] [DecidableEq ι]`); `supp x` is `Finset.univ.filter (x · ≠ 0)`; `NSP A s`, `RobustNSP A s ρ`, `RIP A k δ`, `L0Unique A s` are `def`s quantifying over `h : ι → ℝ` with `A.mulVec h = 0` exactly as in PROOF.md (Setting).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1 NSP ⇒ recovery | `Formal.Geometry.SparseNSP.nsp_recovery` | `NSP A s`, `(supp x).card ≤ s`, `A.mulVec z = A.mulVec x`, `z ≠ x` ⊢ `Σ|x i| < Σ|z i|`. |
| (core of 1) | `Formal.Geometry.SparseNSP.l1_lt_of_nsp_split` | `x` zero off `S`, `Σ_{S}|h| < Σ_{Sᶜ}|h|` ⊢ `Σ|x i| < Σ|x i + h i|`. |
| 2 recovery ⇒ NSP | `Formal.Geometry.SparseNSP.nsp_of_unique_l1` | (∀ `s`-sparse `x`, ∀ `z`, `A z = A x → z ≠ x → ‖x‖₁ < ‖z‖₁`) ⊢ `NSP A s`. |
| 3 stable-NSP stability | `Formal.Geometry.SparseNSP.robust_nsp_stability` | `0 ≤ ρ < 1`, `RobustNSP A s ρ`, `S.card ≤ s`, `A x̂ = A x`, `‖x̂‖₁ ≤ ‖x‖₁` ⊢ `Σ|x̂ i − x i| ≤ ((1+ρ)/(1−ρ)) · (2 Σ_{Sᶜ}|x j|)`. |
| 4 RIP ⇒ injective / ℓ₀-unique | `Formal.Geometry.SparseNSP.rip_injective`, `Formal.Geometry.SparseNSP.l0_unique_of_rip` | `δ < 1`, `RIP A m δ`, `(supp z).card ≤ m`, `z ≠ 0` ⊢ `A.mulVec z ≠ 0`; and `RIP A (2s) δ` ⊢ `L0Unique A s`. |
| 5 spark criterion | `Formal.Geometry.SparseNSP.l0_unique_iff_no_sparse_kernel` | `L0Unique A s ↔ ∀ z, (supp z).card ≤ 2s → z ≠ 0 → A.mulVec z ≠ 0`. |
| 6 measurement bound | `Formal.Geometry.SparseNSP.measurements_lower_bound`, `Formal.Geometry.SparseNSP.measurements_lower_bound_of_rip` | `L0Unique A s` ⊢ `min (2s) (card ι) ≤ card κ`; `δ < 1`, `RIP A (2s) δ` ⊢ the same. |
| 7 ℓ₁/ℓ₂ cap | `Formal.Geometry.SparseNSP.l1_l2_sparsity_cap` | any `x`, `S`: `(Σ_S|x i|)² ≤ |S| Σ_S x i²` and `Σ_S|x i| ≤ √|S| √(Σ_S x i²)`. |

## Modelling assumptions taken as hypotheses

* In `robust_nsp_stability`, `A x̂ = A x` and `‖x̂‖₁ ≤ ‖x‖₁` are hypotheses on `x̂` (satisfied by any ℓ₁-minimiser).
* `RobustNSP A s ρ` is a hypothesis on the matrix, not derived from RIP.

## Not formalized

* RIP ⇒ NSP / ℓ₁ recovery from RIP (Candès 2008; Foucart–Rauhut Ch. 6).  The earlier statement "RIP sandwich" is replaced by `rip_injective`.
* Noisy recovery, random-matrix constructions, existence of an ℓ₁-minimiser.

## Trust

All theorems are checked by the Lean kernel; `#print axioms` on `measurements_lower_bound_of_rip`, `nsp_of_unique_l1`, `robust_nsp_stability` reports only `propext`, `Classical.choice`, `Quot.sound` (2026-12-06).  The registered theorems are audited in the generated [formal/FormalTests/Axioms.lean](../../formal/FormalTests/Axioms.lean).
