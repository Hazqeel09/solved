import Mathlib
import Formal.Geometry.Kissing.KissingDelsarte

/-!
# Stage 1 of the kissing number 12 in dimension 3: Glazyrin's certificate in Delsarte form

The certificate polynomial is the exact rational polynomial
`ff = c₀ + c₁P₁ + c₂P₂ + c₃P₃ + c₄P₄ + c₅P₅ + c₉P₉` of `solved/kissing_three.py` (`COEFFS`):
Glazyrin's rounded coefficients `c₁..c₉`, with `c₀` lowered to `0.09464`.  The degree-9 positive
definiteness comes from the generated addition theorem (`KissingHarmonics.addition9`).

The theorem `card_le_twelve_of_local` reduces `N ≤ 12` to the *local bound*
`∑_v ff ⟪u, v⟫ ≤ 1.2303` for every `u ∈ S` (the geometric part, proved in later stages).
-/

open Finset

namespace Formal.Geometry.Kissing
namespace KissingTwelve

open KissingHarmonics KissingDelsarte

noncomputable def leg9 (t : ℝ) : ℝ :=
  (12155 * t ^ 9 - 25740 * t ^ 7 + 18018 * t ^ 5 - 4620 * t ^ 3 + 315 * t) / 128

theorem psd9 (S : Finset V3) (hS : ∀ u ∈ S, ‖u‖ = 1) :
    0 ≤ ∑ u ∈ S, ∑ v ∈ S, leg9 (inner ℝ u v) := by
  have key : ∀ u ∈ S, ∀ v ∈ S, leg9 (inner ℝ u v) =
      ∑ b, coef9 b * harm9 b (u 0) (u 1) (u 2) * harm9 b (v 0) (v 1) (v 2) := by
    intro u hu v hv
    rw [inner3]
    have := addition9 (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) (norm3 (hS u hu)) (norm3 (hS v hv))
    simp only [leg9]
    linear_combination this
  rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => key u hu v hv]
  exact psd_sum S _ (fun b => (coef9_pos b).le) _

/-- The certificate: `c₀ + c₁P₁ + c₂P₂ + c₃P₃ + c₄P₄ + c₅P₅ + c₉P₉`. -/
noncomputable def ff (t : ℝ) : ℝ :=
  1183 / 12500 + 17273741 / 100000000 * leg1 t + 16564219 / 50000000 * leg2 t +
    4318807 / 25000000 * leg3 t + 1181599 / 6250000 * leg4 t + 66853 / 20000000 * leg5 t +
    452091 / 12500000 * leg9 t

theorem sum_ff_lower (S : Finset V3) (h1 : ∀ u ∈ S, ‖u‖ = 1) :
    1183 / 12500 * (S.card : ℝ) ^ 2 ≤ ∑ u ∈ S, ∑ v ∈ S, ff (inner ℝ u v) := by
  classical
  simp only [ff, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have a1 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 17273741 / 100000000) (psd1 S h1)
  have a2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 16564219 / 50000000) (psd2 S h1)
  have a3 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4318807 / 25000000) (psd3 S h1)
  have a4 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1181599 / 6250000) (psd4 S h1)
  have a5 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 66853 / 20000000) (psd5 S h1)
  have a9 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 452091 / 12500000) (psd9 S h1)
  nlinarith

/-- **Reduction.** If every point of a unit-vector set has local sum `∑_v ff ⟪u,v⟫ ≤ 1.2303`,
then the set has at most 12 elements (`1.2303 / 0.09464 < 13`). -/
theorem card_le_twelve_of_local (S : Finset V3) (h1 : ∀ u ∈ S, ‖u‖ = 1)
    (hloc : ∀ u ∈ S, ∑ v ∈ S, ff (inner ℝ u v) ≤ 12303 / 10000) : S.card ≤ 12 := by
  have lower := sum_ff_lower S h1
  have upper : ∑ u ∈ S, ∑ v ∈ S, ff (inner ℝ u v) ≤ S.card * (12303 / 10000) := by
    calc _ ≤ ∑ _u ∈ S, (12303 / 10000 : ℝ) := Finset.sum_le_sum hloc
      _ = _ := by simp
  by_contra hcon
  push Not at hcon
  have hN : (13 : ℝ) ≤ S.card := by exact_mod_cast hcon
  nlinarith

end KissingTwelve
end Formal.Geometry.Kissing
