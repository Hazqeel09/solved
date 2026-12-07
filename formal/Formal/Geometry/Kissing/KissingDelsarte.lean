import Mathlib
import Formal.Geometry.Kissing.KissingHarmonics

/-!
# A Delsarte linear-programming bound for the kissing number in dimension 3

The generated addition theorem identities (`KissingHarmonics`) give positive semidefiniteness of the
Legendre kernels `P_k(<u,v>)`, `k = 1..5`, on finite sets of unit vectors in `ℝ³`.  With the
certificate polynomial `F(t) = (t - 1/2)(t + 7/8)²(t + 5/16)²` (which is `≤ 0` for `t ≤ 1/2`, and
whose Legendre expansion has positive coefficients) this yields `N ≤ F(1)/F₀ = 59535/4481 < 14`,
i.e. `N ≤ 13`.
-/

open Finset

namespace Formal.Geometry.Kissing
namespace KissingDelsarte

open KissingHarmonics

abbrev V3 := EuclideanSpace ℝ (Fin 3)

theorem inner3 (u v : V3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem norm3 {u : V3} (h : ‖u‖ = 1) : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  have := EuclideanSpace.norm_sq_eq u
  rw [h] at this
  simp [Fin.sum_univ_three] at this
  linarith

/-- Sums of squares: the generic positive semidefiniteness step. -/
theorem psd_sum (S : Finset V3) {m : ℕ} (c : Fin m → ℝ) (hc : ∀ b, 0 ≤ c b)
    (g : Fin m → ℝ → ℝ → ℝ → ℝ) :
    0 ≤ ∑ u ∈ S, ∑ v ∈ S, ∑ b, c b * g b (u 0) (u 1) (u 2) * g b (v 0) (v 1) (v 2) := by
  have h1 : ∀ u : V3, ∑ v ∈ S, ∑ b, c b * g b (u 0) (u 1) (u 2) * g b (v 0) (v 1) (v 2) =
      ∑ b, ∑ v ∈ S, c b * g b (u 0) (u 1) (u 2) * g b (v 0) (v 1) (v 2) :=
    fun u => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro b _
  have : ∑ u ∈ S, ∑ v ∈ S, c b * g b (u 0) (u 1) (u 2) * g b (v 0) (v 1) (v 2) =
      c b * (∑ u ∈ S, g b (u 0) (u 1) (u 2)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [this]
  exact mul_nonneg (hc b) (sq_nonneg _)

noncomputable def leg1 (t : ℝ) : ℝ := t
noncomputable def leg2 (t : ℝ) : ℝ := (3 * t ^ 2 - 1) / 2
noncomputable def leg3 (t : ℝ) : ℝ := (5 * t ^ 3 - 3 * t) / 2
noncomputable def leg4 (t : ℝ) : ℝ := (35 * t ^ 4 - 30 * t ^ 2 + 3) / 8
noncomputable def leg5 (t : ℝ) : ℝ := (63 * t ^ 5 - 70 * t ^ 3 + 15 * t) / 8

theorem psd1 (S : Finset V3) (hS : ∀ u ∈ S, ‖u‖ = 1) :
    0 ≤ ∑ u ∈ S, ∑ v ∈ S, leg1 (inner ℝ u v) := by
  have key : ∀ u ∈ S, ∀ v ∈ S, leg1 (inner ℝ u v) =
      ∑ b, coef1 b * harm1 b (u 0) (u 1) (u 2) * harm1 b (v 0) (v 1) (v 2) := by
    intro u hu v hv
    rw [inner3]
    have := addition1 (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) (norm3 (hS u hu)) (norm3 (hS v hv))
    simp only [leg1]
    linear_combination this
  rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => key u hu v hv]
  exact psd_sum S _ (fun b => (coef1_pos b).le) _

theorem psd2 (S : Finset V3) (hS : ∀ u ∈ S, ‖u‖ = 1) :
    0 ≤ ∑ u ∈ S, ∑ v ∈ S, leg2 (inner ℝ u v) := by
  have key : ∀ u ∈ S, ∀ v ∈ S, leg2 (inner ℝ u v) =
      ∑ b, coef2 b * harm2 b (u 0) (u 1) (u 2) * harm2 b (v 0) (v 1) (v 2) := by
    intro u hu v hv
    rw [inner3]
    have := addition2 (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) (norm3 (hS u hu)) (norm3 (hS v hv))
    simp only [leg2]
    linear_combination this
  rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => key u hu v hv]
  exact psd_sum S _ (fun b => (coef2_pos b).le) _

theorem psd3 (S : Finset V3) (hS : ∀ u ∈ S, ‖u‖ = 1) :
    0 ≤ ∑ u ∈ S, ∑ v ∈ S, leg3 (inner ℝ u v) := by
  have key : ∀ u ∈ S, ∀ v ∈ S, leg3 (inner ℝ u v) =
      ∑ b, coef3 b * harm3 b (u 0) (u 1) (u 2) * harm3 b (v 0) (v 1) (v 2) := by
    intro u hu v hv
    rw [inner3]
    have := addition3 (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) (norm3 (hS u hu)) (norm3 (hS v hv))
    simp only [leg3]
    linear_combination this
  rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => key u hu v hv]
  exact psd_sum S _ (fun b => (coef3_pos b).le) _

theorem psd4 (S : Finset V3) (hS : ∀ u ∈ S, ‖u‖ = 1) :
    0 ≤ ∑ u ∈ S, ∑ v ∈ S, leg4 (inner ℝ u v) := by
  have key : ∀ u ∈ S, ∀ v ∈ S, leg4 (inner ℝ u v) =
      ∑ b, coef4 b * harm4 b (u 0) (u 1) (u 2) * harm4 b (v 0) (v 1) (v 2) := by
    intro u hu v hv
    rw [inner3]
    have := addition4 (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) (norm3 (hS u hu)) (norm3 (hS v hv))
    simp only [leg4]
    linear_combination this
  rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => key u hu v hv]
  exact psd_sum S _ (fun b => (coef4_pos b).le) _

theorem psd5 (S : Finset V3) (hS : ∀ u ∈ S, ‖u‖ = 1) :
    0 ≤ ∑ u ∈ S, ∑ v ∈ S, leg5 (inner ℝ u v) := by
  have key : ∀ u ∈ S, ∀ v ∈ S, leg5 (inner ℝ u v) =
      ∑ b, coef5 b * harm5 b (u 0) (u 1) (u 2) * harm5 b (v 0) (v 1) (v 2) := by
    intro u hu v hv
    rw [inner3]
    have := addition5 (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) (norm3 (hS u hu)) (norm3 (hS v hv))
    simp only [leg5]
    linear_combination this
  rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => key u hu v hv]
  exact psd_sum S _ (fun b => (coef5_pos b).le) _

/-- The certificate polynomial. -/
noncomputable def Fc (t : ℝ) : ℝ := (t - 1 / 2) * (t + 7 / 8) ^ 2 * (t + 5 / 16) ^ 2

theorem Fc_expand (t : ℝ) : Fc t = 22405 / 98304 + 367203 / 573440 * leg1 t +
    9161 / 10752 * leg2 t + 4333 / 5760 * leg3 t + 3 / 7 * leg4 t + 8 / 63 * leg5 t := by
  simp only [Fc, leg1, leg2, leg3, leg4, leg5]; ring

theorem Fc_nonpos {t : ℝ} (h : t ≤ 1 / 2) : Fc t ≤ 0 := by
  unfold Fc
  have : t - 1 / 2 ≤ 0 := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg _))
    (sq_nonneg _)

theorem inner_le_half {u v : V3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : 1 ≤ ‖u - v‖) :
    inner ℝ u v ≤ 1 / 2 := by
  have := norm_sub_sq_real u v
  rw [hu, hv] at this
  nlinarith [norm_nonneg (u - v)]

theorem delsarte_aux (S : Finset V3) (h1 : ∀ u ∈ S, ‖u‖ = 1)
    (h2 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) :
    22405 / 98304 * (S.card : ℝ) ^ 2 ≤ S.card * Fc 1 := by
  classical
  have lower : 22405 / 98304 * (S.card : ℝ) ^ 2 ≤ ∑ u ∈ S, ∑ v ∈ S, Fc (inner ℝ u v) := by
    simp only [Fc_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have a1 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 367203 / 573440) (psd1 S h1)
    have a2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 9161 / 10752) (psd2 S h1)
    have a3 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4333 / 5760) (psd3 S h1)
    have a4 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 7) (psd4 S h1)
    have a5 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 63) (psd5 S h1)
    nlinarith
  have hle : ∀ u ∈ S, ∑ v ∈ S, Fc (inner ℝ u v) ≤ Fc 1 := by
    intro u hu
    rw [← Finset.add_sum_erase S _ hu, real_inner_self_eq_norm_sq, h1 u hu]
    have : ∑ v ∈ S.erase u, Fc (inner ℝ u v) ≤ 0 := by
      apply Finset.sum_nonpos
      intro v hv
      obtain ⟨hne, hvS⟩ := Finset.mem_erase.1 hv
      exact Fc_nonpos (inner_le_half (h1 u hu) (h1 v hvS) (h2 u hu v hvS (Ne.symm hne)))
    norm_num
    linarith
  have upper : ∑ u ∈ S, ∑ v ∈ S, Fc (inner ℝ u v) ≤ S.card * Fc 1 := by
    calc _ ≤ ∑ _u ∈ S, Fc 1 := Finset.sum_le_sum hle
      _ = _ := by simp
  linarith

/-- **Delsarte bound.** At most `13` unit vectors in `ℝ³` have pairwise distances `≥ 1`. -/
theorem card_le_thirteen (S : Finset V3) (h1 : ∀ u ∈ S, ‖u‖ = 1)
    (h2 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) : S.card ≤ 13 := by
  have key := delsarte_aux S h1 h2
  have hF : Fc 1 = 99225 / 32768 := by simp only [Fc]; norm_num
  rw [hF] at key
  by_contra hcon
  push Not at hcon
  have hN : (14 : ℝ) ≤ S.card := by exact_mod_cast hcon
  nlinarith

end KissingDelsarte
end Formal.Geometry.Kissing
