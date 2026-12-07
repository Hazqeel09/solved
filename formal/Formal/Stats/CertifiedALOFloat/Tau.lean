import Mathlib
import Formal.Stats.CertifiedALO
import Formal.Stats.CertifiedALOFloat.Enclose

/-!
# Certified ALO in floating point, part 6: bounding `τ` and the `ℓ²` triangle inequality
-/

namespace Formal.Stats.CertifiedALOFloat

open Finset Matrix Formal.Stats.CertifiedALO

/-- `-ln(1-a) ≤ a + a²/2 + a³/(1-a)` for `0 ≤ a < 1`. -/
lemma neg_log_le (a : ℝ) (h0 : 0 ≤ a) (h1 : a < 1) :
    -Real.log (1 - a) ≤ a + a ^ 2 / 2 + a ^ 3 / (1 - a) := by
  have hx : |a| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have h := Real.abs_log_sub_add_sum_range_le hx 2
  rw [abs_of_nonneg h0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have := abs_le.mp h
  norm_num at this
  linarith [this.1, this.2]

variable {n m K : ℕ} [NeZero K] {A : Fin n → Matrix (Fin K) (Fin m) ℝ} {y : Fin n → Fin K}
  {lam : Fin m → ℝ} {i : Fin n} {φh : Fin m → ℝ}

lemma gam_nonneg : 0 ≤ gam A y lam i φh := Real.sqrt_nonneg _

/-- `τ ≤ γ̄ Ē (1 + ā/2 + ā²/(1-ā))` with `ā = q̄ γ̄ Ē < 1`. -/
lemma tau_le {qB γB ρB E : ℝ} (hq : qbar A lam i φh ≤ qB) (hg : gam A y lam i φh ≤ γB)
    (hρ : rho A y lam i φh ≤ ρB) (hE : Real.exp ρB ≤ E) (haB : qB * γB * E < 1) :
    tau A y lam i φh ≤ γB * E * (1 + qB * γB * E / 2 + (qB * γB * E) ^ 2 / (1 - qB * γB * E)) := by
  have hq0 : 0 ≤ qbar A lam i φh := qbar_nonneg
  have hg0 : 0 ≤ gam A y lam i φh := gam_nonneg
  have he0 : 0 < Real.exp (rho A y lam i φh) := Real.exp_pos _
  have he : Real.exp (rho A y lam i φh) ≤ E := (Real.exp_le_exp.mpr hρ).trans hE
  have hqB : 0 ≤ qB := hq0.trans hq
  have hγB : 0 ≤ γB := hg0.trans hg
  set a := qbar A lam i φh * gam A y lam i φh * Real.exp (rho A y lam i φh) with ha
  set aB := qB * γB * E with haBdef
  have ha0 : 0 ≤ a := by positivity
  have haaB : a ≤ aB :=
    mul_le_mul (mul_le_mul hq hg hg0 hqB) he he0.le (mul_nonneg hqB hγB)
  have hlt : a < 1 := lt_of_le_of_lt haaB haB
  have hge : gam A y lam i φh * Real.exp (rho A y lam i φh) ≤ γB * E :=
    mul_le_mul hg he he0.le hγB
  have hBmono : 1 + a / 2 + a ^ 2 / (1 - a) ≤ 1 + aB / 2 + aB ^ 2 / (1 - aB) := by
    have h1 : a ^ 2 / (1 - a) ≤ aB ^ 2 / (1 - aB) :=
      div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ha0 haaB 2) (by linarith) (by linarith)
    linarith
  have hB1 : 1 ≤ 1 + a / 2 + a ^ 2 / (1 - a) := by
    have : 0 ≤ a ^ 2 / (1 - a) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hBpos : 0 ≤ 1 + a / 2 + a ^ 2 / (1 - a) := by linarith
  have hmain : gam A y lam i φh * Real.exp (rho A y lam i φh) * (1 + a / 2 + a ^ 2 / (1 - a)) ≤
      γB * E * (1 + aB / 2 + aB ^ 2 / (1 - aB)) :=
    mul_le_mul hge hBmono hBpos (mul_nonneg hγB (he0.le.trans he))
  refine le_trans ?_ hmain
  unfold tau
  by_cases hq00 : qbar A lam i φh = 0
  · rw [if_pos hq00]
    have := mul_le_mul_of_nonneg_left hB1 (mul_nonneg hg0 he0.le)
    simpa using this
  · rw [if_neg hq00]
    have hqpos : 0 < qbar A lam i φh := lt_of_le_of_ne hq0 (Ne.symm hq00)
    rw [div_le_iff₀ hqpos]
    have h1 := neg_log_le a ha0 hlt
    have e : gam A y lam i φh * Real.exp (rho A y lam i φh) * (1 + a / 2 + a ^ 2 / (1 - a)) *
        qbar A lam i φh = a + a ^ 2 / 2 + a ^ 3 / (1 - a) := by
      rw [ha]; ring
    rw [e]
    exact h1

/-- Triangle inequality for `l2`. -/
lemma l2_triangle {p : ℕ} (a b c : Fin p → ℝ) : l2 (a - c) ≤ l2 (a - b) + l2 (b - c) := by
  unfold l2
  have : (WithLp.toLp 2 (a - c) : EuclideanSpace ℝ (Fin p)) =
      WithLp.toLp 2 (a - b) + WithLp.toLp 2 (b - c) := by
    ext k; simp
  rw [this]
  exact norm_add_le _ _

lemma l2_le_of_abs {p : ℕ} (v w : Fin p → ℝ) {X : ℝ} (hX : 0 ≤ X) (h : ∀ c, |v c| ≤ w c)
    (hw : ∑ c, w c ^ 2 ≤ X ^ 2) : l2 v ≤ X := by
  rw [l2_eq_sqrt]
  have : v ⬝ᵥ v ≤ X ^ 2 := by
    refine le_trans ?_ hw
    simp only [dotProduct]
    refine Finset.sum_le_sum fun c _ => ?_
    have := h c
    nlinarith [abs_nonneg (v c), sq_abs (v c)]
  calc Real.sqrt (v ⬝ᵥ v) ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt this
    _ = X := Real.sqrt_sq hX

end Formal.Stats.CertifiedALOFloat
