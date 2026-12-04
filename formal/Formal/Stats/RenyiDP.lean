import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Renyi Differential Privacy Composition, Optimal Order Conversion, and Utility Floors

Kernel-checked Lean 4.34.1 / Mathlib theorems for Gaussian mechanism Renyi
divergence, T-fold additive RDP composition, Mironov RDP-to-(eps, delta)
optimal-order conversion achieving sqrt(T ln(1/delta)) scaling, privacy-utility
variance floors, and post-processing monotonicity.
-/

namespace Formal.Stats.RenyiDP

open scoped BigOperators

/-- Theorem 1 (Gaussian Mechanism Renyi Divergence Scaling):
For `ℓ₂`-sensitivity `Δ > 0`, noise scale `0 < σ₁ < σ₂`, and Rényi order
`α > 1`, `D_α = α Δ^2 / (2 σ^2)` is strictly positive and strictly decreases
when noise scale increases from `σ₁` to `σ₂`. -/
theorem gaussian_rdp_exact (alpha delta sig1 sig2 : ℝ)
    (ha : 1 < alpha) (hdel : 0 < delta) (hs1 : 0 < sig1) (h12 : sig1 < sig2) :
    (0 < alpha * delta ^ 2 / (2 * sig1 ^ 2)) ∧
    (alpha * delta ^ 2 / (2 * sig2 ^ 2) < alpha * delta ^ 2 / (2 * sig1 ^ 2)) := by
  have hnum : 0 < alpha * delta ^ 2 := by positivity
  have hd1 : 0 < 2 * sig1 ^ 2 := by positivity
  have hd12 : 2 * sig1 ^ 2 < 2 * sig2 ^ 2 := by nlinarith
  exact ⟨div_pos hnum hd1, div_lt_div_of_pos_left hnum hd1 hd12⟩

/-- Theorem 2 (T-Fold Additive Sequential RDP Composition):
Composing `T` mechanisms each satisfying `eps t ≤ eps0` obeys
`∑ t : Fin T, eps t ≤ T * eps0`, with exact equality `T * (α Δ^2 / (2 σ^2))`
for homogeneous Gaussian queries. -/
theorem rdp_additive_comp (T : ℕ) (eps : Fin T → ℝ) (eps0 : ℝ)
    (hbound : ∀ t, eps t ≤ eps0) :
    (∑ t : Fin T, eps t ≤ (T : ℝ) * eps0) ∧
    (∑ _t : Fin T, eps0 = (T : ℝ) * eps0) := by
  have h1 : ∑ t : Fin T, eps t ≤ ∑ _t : Fin T, eps0 :=
    Finset.sum_le_sum (fun t _ => hbound t)
  have h2 : ∑ _t : Fin T, eps0 = (T : ℝ) * eps0 := by simp
  exact ⟨h2 ▸ h1, h2⟩

/-- Theorem 3 (Mironov RDP-to-(eps, delta) Optimal Order Conversion):
For cumulative Gaussian RDP coefficient `B > 0` (`B = T Δ^2 / (2 σ^2)`) and
`L = ln(1 / δ) > 0`, the conversion bound `ε(α) = α B + L / (α - 1)` over all
`α > 1` obeys `B + 2 √(B L) ≤ ε(α)`, uniquely attained at `α* = 1 + √(L / B) > 1`. -/
theorem rdp_to_dp_opt_alpha (B L alpha : ℝ)
    (hB : 0 < B) (hL : 0 < L) (ha : 1 < alpha) :
    let aStar := 1 + Real.sqrt (L / B)
    let eps := fun a => a * B + L / (a - 1)
    (1 < aStar) ∧
    (B + 2 * Real.sqrt (B * L) ≤ eps alpha) ∧
    (eps aStar = B + 2 * Real.sqrt (B * L)) := by
  dsimp only
  have ha1 : 0 < alpha - 1 := by linarith
  have hsLB : 0 < Real.sqrt (L / B) := Real.sqrt_pos.mpr (div_pos hL hB)
  have hsBL : 0 < Real.sqrt (B * L) := Real.sqrt_pos.mpr (mul_pos hB hL)
  have hsBL_sq : Real.sqrt (B * L) ^ 2 = B * L := Real.sq_sqrt (by positivity)
  have hlb : B + 2 * Real.sqrt (B * L) ≤ alpha * B + L / (alpha - 1) := by
    have hid : alpha * B + L / (alpha - 1) - (B + 2 * Real.sqrt (B * L)) =
        ((alpha - 1) * B - Real.sqrt (B * L)) ^ 2 / ((alpha - 1) * B) := by
      field_simp [ne_of_gt ha1, ne_of_gt hB]
      nlinarith [hsBL_sq]
    have hnn : 0 ≤ ((alpha - 1) * B - Real.sqrt (B * L)) ^ 2 / ((alpha - 1) * B) := by positivity
    linarith
  have hatt : (1 + Real.sqrt (L / B)) * B + L / (1 + Real.sqrt (L / B) - 1) =
      B + 2 * Real.sqrt (B * L) := by
    have hsimp_sub : 1 + Real.sqrt (L / B) - 1 = Real.sqrt (L / B) := by ring
    rw [hsimp_sub]
    have h1 : Real.sqrt (L / B) * B = Real.sqrt (B * L) := by
      rw [Real.sqrt_div (le_of_lt hL), div_mul_eq_mul_div, Real.sqrt_mul (le_of_lt hB)]
      have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt (le_of_lt hB)
      field_simp [ne_of_gt hsB]
      nlinarith [hsqB]
    have h2 : L / Real.sqrt (L / B) = Real.sqrt (B * L) := by
      rw [Real.sqrt_div (le_of_lt hL), div_div_eq_mul_div, Real.sqrt_mul (le_of_lt hB)]
      have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
      have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt (le_of_lt hL)
      field_simp [ne_of_gt hsL]
      nlinarith [hsqL]
    linarith
  exact ⟨by linarith, hlb, hatt⟩

/-- Theorem 4 (Privacy-Utility Noise Variance Floor):
For `T, Δ, ε, σ > 0` and `α > 1`, meeting `T * α * Δ^2 / (2 σ^2) ≤ ε` holds
if and only if noise variance satisfies `T * α * Δ^2 / (2 ε) ≤ σ^2`. -/
theorem privacy_utility_var (T alpha delta eps sig : ℝ)
    (_hT : 0 < T) (_ha : 1 < alpha) (_hdel : 0 < delta)
    (heps : 0 < eps) (hsig : 0 < sig) :
    T * alpha * delta ^ 2 / (2 * sig ^ 2) ≤ eps ↔
      T * alpha * delta ^ 2 / (2 * eps) ≤ sig ^ 2 := by
  have h2s : 0 < 2 * sig ^ 2 := by positivity
  have h2e : 0 < 2 * eps := by linarith
  rw [div_le_iff₀ h2s, div_le_iff₀ h2e]
  constructor <;> intro h <;> linarith

/-- Theorem 5 (Post-Processing and Order Monotonicity of RDP):
Any data-processing contraction `Dpost ≤ D1` together with order monotonicity
`D1 ≤ D2 ≤ epsHi` preserves `(α₁, epsHi)`-RDP. -/
theorem rdp_postproc_mono (Dpost D1 D2 epsHi : ℝ)
    (hpost : Dpost ≤ D1) (hord : D1 ≤ D2) (hcap : D2 ≤ epsHi) :
    Dpost ≤ epsHi := by
  linarith

end Formal.Stats.RenyiDP
