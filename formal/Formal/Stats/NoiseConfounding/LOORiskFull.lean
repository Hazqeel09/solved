import Mathlib
import Formal.Stats.NoiseConfounding.LOORisk

/-!
# The risk of the ridge fit on all `n` points (Result L1 (vi), formalized)

Companion to `Formal.Stats.NoiseConfounding.LOORisk`. The theorem `loo_risk_ci` there centres the
LOO risk at `E R(fhat_{n-1})`. The model one deploys is the fit on all `n = N + 1` points. Here:

* **Removal stability** (`ridge_remove_stab`): the ridge fit on `N + 1` points and the fit on its
  first `N` points differ in prediction by at most
  `β_rm(N) = √κ (b √λ / 2 + (F + b) √κ) / (N λ)`.
* **Bounded differences of `R(fhat_S) - LOO(S)`** (`RidgeSetup.fitDiff_bdd_diff`): replacing one of
  the `N + 1` points moves it by at most `(B + 2Q)/(N + 1)`.
* **Mean shift** (`RidgeSetup.fitDiff_mean_le`): `|E[R(fhat_{N+1}) - LOO]| ≤ σ_g β_rm(N)`,
  `σ_g = 2 (M + b)`.
* **Main theorem** (`RidgeSetup.fit_risk_ci_delta`): with probability at least `1 - δ`,
  `|R(fhat_{N+1}) - LOO_{N+1}| ≤ (B + 2Q) √(log(2/δ)/(2 (N+1))) + σ_g β_rm(N)`.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Formal.Stats.NoiseConfounding

namespace LOORisk

/-! ### Removal stability -/

section Removal

variable {𝒳 : Type*} {m : ℕ}

/-- **Removal stability.** `w` solves the normal equations on `N + 1` points (labels within `b` of
`c₀`), `w'` on the first `N`: every prediction differs by at most
`√κ (b √λ / 2 + (F + b) √κ) / (N λ)`. -/
theorem ridge_remove_stab {φ : 𝒳 → Fin m → ℝ} {lam c₀ b κ F : ℝ} {N : ℕ} (hN : 0 < N)
    (hlam : 0 < lam) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hF : 0 ≤ F)
    (hFκ : κ * (b ^ 2 / (4 * lam)) ≤ F ^ 2) (hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ)
    {T : Fin (N + 1) → 𝒳 × ℝ} {w w' : Fin m → ℝ} (hy : ∀ j, |(T j).2 - c₀| ≤ b)
    (hw : NormalEq φ lam c₀ T w) (hw' : NormalEq φ lam c₀ (fun j : Fin N => T j.castSucc) w')
    (x : 𝒳) :
    |φ x ⬝ᵥ w - φ x ⬝ᵥ w'| ≤
      Real.sqrt κ * (b * Real.sqrt lam / 2 + (F + b) * Real.sqrt κ) / (N * lam) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set Δ : Fin m → ℝ := w - w' with hΔ
  set d := nrm Δ with hd
  set s := Real.sqrt κ with hs
  have hss : s * s = κ := Real.mul_self_sqrt hκ
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hd0 : 0 ≤ d := nrm_nonneg _
  have e1 := hw Δ
  have e2 := hw' Δ
  rw [Fin.sum_univ_castSucc] at e1
  have hcast : (((N + 1 : ℕ)) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcast] at e1
  have hdd : w ⬝ᵥ Δ - w' ⬝ᵥ Δ = d ^ 2 := by
    rw [← sub_dotProduct, ← dot_self_eq_nrm_sq]
  -- residual identity on the common points
  have hres : ∀ j : Fin N,
      ((φ (T j.castSucc).1 ⬝ᵥ w) - ((T j.castSucc).2 - c₀)) * (φ (T j.castSucc).1 ⬝ᵥ Δ) -
        ((φ (T j.castSucc).1 ⬝ᵥ w') - ((T j.castSucc).2 - c₀)) * (φ (T j.castSucc).1 ⬝ᵥ Δ)
        = (φ (T j.castSucc).1 ⬝ᵥ Δ) ^ 2 := by
    intro j
    have : (φ (T j.castSucc).1 ⬝ᵥ w) - (φ (T j.castSucc).1 ⬝ᵥ w') = φ (T j.castSucc).1 ⬝ᵥ Δ := by
      rw [hΔ, dotProduct_sub]
    rw [← sub_mul]
    have h2 : (φ (T j.castSucc).1 ⬝ᵥ w - ((T j.castSucc).2 - c₀)) -
        (φ (T j.castSucc).1 ⬝ᵥ w' - ((T j.castSucc).2 - c₀)) = φ (T j.castSucc).1 ⬝ᵥ Δ := by
      linarith
    rw [h2, sq]
  set rl : ℝ := (φ (T (Fin.last N)).1 ⬝ᵥ w) - ((T (Fin.last N)).2 - c₀) with hrl
  have hsq : 0 ≤ ∑ j : Fin N, (φ (T j.castSucc).1 ⬝ᵥ Δ) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsumeq : ∑ j : Fin N,
      (((φ (T j.castSucc).1 ⬝ᵥ w) - ((T j.castSucc).2 - c₀)) * (φ (T j.castSucc).1 ⬝ᵥ Δ)) -
      ∑ j : Fin N,
      (((φ (T j.castSucc).1 ⬝ᵥ w') - ((T j.castSucc).2 - c₀)) * (φ (T j.castSucc).1 ⬝ᵥ Δ)) =
      ∑ j : Fin N, (φ (T j.castSucc).1 ⬝ᵥ Δ) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hres j
  -- N λ d² + sum + rl (φ_last . Δ) + λ w . Δ = 0
  have hkey : (N : ℝ) * lam * d ^ 2 + ∑ j : Fin N, (φ (T j.castSucc).1 ⬝ᵥ Δ) ^ 2 +
      rl * (φ (T (Fin.last N)).1 ⬝ᵥ Δ) + lam * (w ⬝ᵥ Δ) = 0 := by
    have : (N : ℝ) * lam * d ^ 2 = (N : ℝ) * lam * (w ⬝ᵥ Δ) - (N : ℝ) * lam * (w' ⬝ᵥ Δ) := by
      rw [← hdd]; ring
    rw [this, ← hsumeq]
    linarith
  have hrl_le : |rl| ≤ F + b := by
    have h1 := ridge_pred_abs_le (N := N + 1) (Nat.succ_pos N) hlam hF hFκ hφ hw hy (T (Fin.last N)).1
    have h2 := hy (Fin.last N)
    calc |rl| ≤ |φ (T (Fin.last N)).1 ⬝ᵥ w| + |(T (Fin.last N)).2 - c₀| := by
          rw [hrl]; exact abs_sub _ _
      _ ≤ F + b := add_le_add h1 h2
  have hpl : |φ (T (Fin.last N)).1 ⬝ᵥ Δ| ≤ s * d :=
    (abs_dot_le_nrm _ _).trans (mul_le_mul_of_nonneg_right (nrm_le_sqrt (hφ _)) hd0)
  have hwΔ : |lam * (w ⬝ᵥ Δ)| ≤ (b * Real.sqrt lam / 2) * d := by
    have hw2 := ridge_w_sq_le (N := N + 1) (Nat.succ_pos N) hlam hw hy
    rw [dot_self_eq_nrm_sq] at hw2
    have hsl : 0 ≤ b * Real.sqrt lam / 2 := by positivity
    have hnw : lam * nrm w ≤ b * Real.sqrt lam / 2 := by
      have h3 : (lam * nrm w) ^ 2 ≤ (b * Real.sqrt lam / 2) ^ 2 := by
        have e : (b * Real.sqrt lam / 2) ^ 2 = b ^ 2 * lam / 4 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hlam.le]; ring
        rw [e, mul_pow]
        have : lam ^ 2 * nrm w ^ 2 ≤ lam ^ 2 * (b ^ 2 / (4 * lam)) :=
          mul_le_mul_of_nonneg_left hw2 (by positivity)
        calc lam ^ 2 * nrm w ^ 2 ≤ lam ^ 2 * (b ^ 2 / (4 * lam)) := this
          _ = b ^ 2 * lam / 4 := by field_simp
      exact (abs_le_of_sq_le_sq' h3 hsl).2
    calc |lam * (w ⬝ᵥ Δ)| = lam * |w ⬝ᵥ Δ| := by rw [abs_mul, abs_of_pos hlam]
      _ ≤ lam * (nrm w * d) := mul_le_mul_of_nonneg_left (abs_dot_le_nrm _ _) hlam.le
      _ = (lam * nrm w) * d := by ring
      _ ≤ (b * Real.sqrt lam / 2) * d := mul_le_mul_of_nonneg_right hnw hd0
  have hmain : (N : ℝ) * lam * d ^ 2 ≤
      ((F + b) * s + b * Real.sqrt lam / 2) * d := by
    have h1 : |rl * (φ (T (Fin.last N)).1 ⬝ᵥ Δ)| ≤ (F + b) * (s * d) := by
      rw [abs_mul]; exact mul_le_mul hrl_le hpl (abs_nonneg _) (by linarith)
    have h2 := neg_abs_le (rl * (φ (T (Fin.last N)).1 ⬝ᵥ Δ))
    have h3 := neg_abs_le (lam * (w ⬝ᵥ Δ))
    nlinarith [abs_nonneg (rl * (φ (T (Fin.last N)).1 ⬝ᵥ Δ)), abs_nonneg (lam * (w ⬝ᵥ Δ))]
  have hdb : d ≤ ((F + b) * s + b * Real.sqrt lam / 2) / (N * lam) := by
    rw [le_div_iff₀ (by positivity)]
    by_cases hd' : d = 0
    · rw [hd', zero_mul]; positivity
    · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd')
      have : (N : ℝ) * lam * d * d ≤ ((F + b) * s + b * Real.sqrt lam / 2) * d := by
        nlinarith [hmain]
      nlinarith [this]
  have hx : |φ x ⬝ᵥ w - φ x ⬝ᵥ w'| ≤ s * d := by
    have : φ x ⬝ᵥ w - φ x ⬝ᵥ w' = φ x ⬝ᵥ Δ := by rw [hΔ, dotProduct_sub]
    rw [this]
    exact (abs_dot_le_nrm _ _).trans (mul_le_mul_of_nonneg_right (nrm_le_sqrt (hφ _)) hd0)
  calc |φ x ⬝ᵥ w - φ x ⬝ᵥ w'| ≤ s * d := hx
    _ ≤ s * (((F + b) * s + b * Real.sqrt lam / 2) / (N * lam)) :=
        mul_le_mul_of_nonneg_left hdb hs0
    _ = s * (b * Real.sqrt lam / 2 + (F + b) * s) / (N * lam) := by ring

end Removal

/-! ### The fit on all `n = N + 1` points -/

namespace RidgeSetup

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m N : ℕ} (R : RidgeSetup 𝒳 m N)

/-- The same ridge setting on one more point (weights `W` on `N + 1` points satisfying the normal
equations). -/
@[reducible] noncomputable def succ (W : (Fin (N + 1) → 𝒳 × ℝ) → Fin m → ℝ) (hWm : Measurable W)
    (hW : ∀ T, (∀ j, |(T j).2 - R.c₀| ≤ R.b) → NormalEq R.φ R.lam R.c₀ T (W T)) :
    RidgeSetup 𝒳 m (N + 1) where
  φ := R.φ
  lam := R.lam
  c₀ := R.c₀
  b := R.b
  κ := R.κ
  F := R.F
  M := R.M
  τ := R.τ
  W := W
  hN := Nat.succ_pos N
  hlam := R.hlam
  hκ := R.hκ
  hb := R.hb
  hF := R.hF
  hM := R.hM
  hFκ := R.hFκ
  hφ := R.hφ
  hφm := R.hφm
  hτl := R.hτl
  hτM := R.hτM
  hτm := R.hτm
  hWm := hWm
  hW := hW

/-- Removal stability constant `β_rm(N) = √κ (b √λ / 2 + (F + b) √κ) / (N λ)`. -/
noncomputable def betaRm : ℝ :=
  Real.sqrt R.κ * (R.b * Real.sqrt R.lam / 2 + (R.F + R.b) * Real.sqrt R.κ) / (N * R.lam)

lemma betaRm_nonneg : 0 ≤ R.betaRm := by
  have := R.hb; have := R.hF; have := R.hlam; unfold betaRm; positivity

lemma pred_le' {N : ℕ} (R : RidgeSetup 𝒳 m N)
    (T : Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) (x : 𝒳) :
    |R.φ x ⬝ᵥ R.W (fun j => toPair (T j))| ≤ R.F :=
  ridge_pred_abs_le R.hN R.hlam R.hF R.hFκ R.hφ (R.hW _ (fun j => toPair_label_le (T j)))
    (fun j => toPair_label_le (T j)) x

/-- Pointwise loss `(y - ghat_T(x))²`, jointly measurable in `((x, y), T)`. -/
lemma loss_measurable {N : ℕ} (R : RidgeSetup 𝒳 m N) :
    Measurable (fun p : (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) ×
      (Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) =>
        ((p.1.2 : ℝ) - R.learner (fun j => toPair (p.2 j)) p.1.1) ^ 2) := by
  have hT : Measurable fun p : (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) ×
      (Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) => fun j => toPair (p.2 j) :=
    measurable_pi_iff.2 fun j => measurable_toPair.comp ((measurable_pi_apply j).comp measurable_snd)
  have hd : Measurable fun p : (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) ×
      (Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) =>
        R.φ p.1.1 ⬝ᵥ R.W (fun j => toPair (p.2 j)) :=
    measurable_dot (R.hφm.comp (measurable_fst.comp measurable_fst)) (R.hWm.comp hT)
  unfold learner ridgePred
  exact ((measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).sub
    (measurable_const.add (R.hτm.comp hd))).pow_const 2

lemma loss_le {N : ℕ} (R : RidgeSetup 𝒳 m N)
    (T : Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b))
    (z : 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) :
    |((z.2 : ℝ) - R.learner (fun j => toPair (T j)) z.1) ^ 2| ≤ R.B := by
  rw [abs_of_nonneg (sq_nonneg _)]
  exact loss_bound R.hb.le R.hM (R.hτM _ (pred_le' R T z.1)) (toPair_label_le z)

lemma loss_integrable {N : ℕ} (R : RidgeSetup 𝒳 m N)
    (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b))) [IsProbabilityMeasure P]
    (T : Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) :
    Integrable (fun z : 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b) =>
      ((z.2 : ℝ) - R.learner (fun j => toPair (T j)) z.1) ^ 2) P := by
  have hm : Measurable fun z : 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b) =>
      ((z.2 : ℝ) - R.learner (fun j => toPair (T j)) z.1) ^ 2 :=
    R.loss_measurable.comp (measurable_id.prodMk measurable_const)
  exact Integrable.of_bound hm.aestronglyMeasurable R.B
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact R.loss_le T z)

lemma abs_integral_le {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {f : α → ℝ} {C : ℝ} (h : ∀ z, |f z| ≤ C) : |∫ z, f z ∂P| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := C)
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h z)
  simpa using this

lemma fitRisk_measurable {N : ℕ} (R : RidgeSetup 𝒳 m N)
    (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b))) [IsProbabilityMeasure P] :
    Measurable (R.fitRisk P) := by
  have := (R.loss_measurable.stronglyMeasurable).integral_prod_left' (μ := P)
  exact this.measurable

lemma fitRisk_abs_le {N : ℕ} (R : RidgeSetup 𝒳 m N)
    (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b))) [IsProbabilityMeasure P]
    (T : Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) : |R.fitRisk P T| ≤ R.B :=
  abs_integral_le P (fun z => R.loss_le T z)

/-- Replacing one of the `N` training points moves the risk of the fit by at most `Q / N`. -/
lemma fitRisk_bdd_diff {N : ℕ} (R : RidgeSetup 𝒳 m N)
    (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b))) [IsProbabilityMeasure P]
    (T T' : Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) (k : Fin N)
    (hk : ∀ i, i ≠ k → T i = T' i) :
    |R.fitRisk P T - R.fitRisk P T'| ≤ R.Q / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast R.hN
  unfold fitRisk
  rw [← integral_sub (R.loss_integrable P T) (R.loss_integrable P T')]
  refine abs_integral_le P (fun z => ?_)
  have hstab := ridge_replace_stab (φ := R.φ) (lam := R.lam) (c₀ := R.c₀) (b := R.b) (κ := R.κ)
    (F := R.F) R.hN R.hlam R.hκ R.hb.le R.hF R.hFκ R.hφ (T := fun j => toPair (T j))
    (T' := fun j => toPair (T' j)) (k := k) (fun j hj => by simp only [hk j hj])
    (fun j => toPair_label_le (T j)) (fun j => toPair_label_le (T' j))
    (R.hW _ (fun j => toPair_label_le (T j))) (R.hW _ (fun j => toPair_label_le (T' j))) z.1
  have hl := loss_lip (τ := R.τ) (c₀ := R.c₀) (b := R.b) (M := R.M) (y := (z.2 : ℝ))
    (a := R.φ z.1 ⬝ᵥ R.W (fun j => toPair (T j)))
    (a' := R.φ z.1 ⬝ᵥ R.W (fun j => toPair (T' j))) R.hb.le R.hM R.hτl
    (R.hτM _ (pred_le' R T z.1)) (R.hτM _ (pred_le' R T' z.1)) (toPair_label_le z)
  have e : R.Q / N = 2 * (R.M + R.b) * (2 * (R.F + R.b) * R.κ / (N * R.lam)) := by
    unfold Q; field_simp
  rw [e]
  have hh : |((z.2 : ℝ) - R.learner (fun j => toPair (T j)) z.1) ^ 2 -
      ((z.2 : ℝ) - R.learner (fun j => toPair (T' j)) z.1) ^ 2| ≤
      2 * (R.M + R.b) * |R.φ z.1 ⬝ᵥ R.W (fun j => toPair (T j)) -
        R.φ z.1 ⬝ᵥ R.W (fun j => toPair (T' j))| := hl
  refine hh.trans (mul_le_mul_of_nonneg_left hstab ?_)
  have := R.hM; have := R.hb; positivity

/-- Removal stability of the risk: the risk of the fit on all `N + 1` points differs from the risk
of the fit on its first `N` points by at most `σ_g β_rm(N)`, `σ_g = 2 (M + b)`. -/
lemma fitRisk_removal {N : ℕ} (R : RidgeSetup 𝒳 m N) (W : (Fin (N + 1) → 𝒳 × ℝ) → Fin m → ℝ)
    (hWm : Measurable W)
    (hW : ∀ T, (∀ j, |(T j).2 - R.c₀| ≤ R.b) → NormalEq R.φ R.lam R.c₀ T (W T))
    (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b))) [IsProbabilityMeasure P]
    (S : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) :
    |(R.succ W hWm hW).fitRisk P S - R.fitRisk P (fun j => S j.castSucc)| ≤
      2 * (R.M + R.b) * R.betaRm := by
  have h1 := @loss_integrable 𝒳 _ m (N + 1) (R.succ W hWm hW) P ‹_› S
  have h2 := R.loss_integrable P (fun j => S j.castSucc)
  have hint : (R.succ W hWm hW).fitRisk P S - R.fitRisk P (fun j => S j.castSucc) =
      ∫ z : 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b),
        (((z.2 : ℝ) - (R.succ W hWm hW).learner (fun j => toPair (S j)) z.1) ^ 2 -
          ((z.2 : ℝ) - R.learner (fun j => toPair (S j.castSucc)) z.1) ^ 2) ∂P :=
    (integral_sub h1 h2).symm
  rw [hint]
  refine abs_integral_le P (fun z => ?_)
  have hstab := ridge_remove_stab (φ := R.φ) (lam := R.lam) (c₀ := R.c₀) (b := R.b) (κ := R.κ)
    (F := R.F) R.hN R.hlam R.hκ R.hb.le R.hF R.hFκ R.hφ (T := fun j => toPair (S j))
    (w := W (fun j => toPair (S j))) (w' := R.W (fun j => toPair (S j.castSucc)))
    (fun j => toPair_label_le (S j)) (hW _ (fun j => toPair_label_le (S j)))
    (R.hW _ (fun j => toPair_label_le (S j.castSucc))) z.1
  have hp1 : |R.φ z.1 ⬝ᵥ W (fun j => toPair (S j))| ≤ R.F :=
    ridge_pred_abs_le (N := N + 1) (Nat.succ_pos N) R.hlam R.hF R.hFκ R.hφ
      (hW _ (fun j => toPair_label_le (S j))) (fun j => toPair_label_le (S j)) z.1
  have hl := loss_lip (τ := R.τ) (c₀ := R.c₀) (b := R.b) (M := R.M) (y := (z.2 : ℝ))
    (a := R.φ z.1 ⬝ᵥ W (fun j => toPair (S j)))
    (a' := R.φ z.1 ⬝ᵥ R.W (fun j => toPair (S j.castSucc))) R.hb.le R.hM R.hτl
    (R.hτM _ hp1) (R.hτM _ (pred_le' R (fun j => S j.castSucc) z.1)) (toPair_label_le z)
  have hh : |((z.2 : ℝ) - (R.succ W hWm hW).learner (fun j => toPair (S j)) z.1) ^ 2 -
      ((z.2 : ℝ) - R.learner (fun j => toPair (S j.castSucc)) z.1) ^ 2| ≤
      2 * (R.M + R.b) * |R.φ z.1 ⬝ᵥ W (fun j => toPair (S j)) -
        R.φ z.1 ⬝ᵥ R.W (fun j => toPair (S j.castSucc))| := hl
  refine hh.trans (mul_le_mul_of_nonneg_left hstab ?_)
  have := R.hM; have := R.hb; positivity

end RidgeSetup


/-! ### Concentration of `R(fhat_{N+1}) - LOO` and the interval -/

namespace RidgeSetup

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m N : ℕ} (R : RidgeSetup 𝒳 m N)
  (W : (Fin (N + 1) → 𝒳 × ℝ) → Fin m → ℝ) (hWm : Measurable W)
  (hW : ∀ T, (∀ j, |(T j).2 - R.c₀| ≤ R.b) → NormalEq R.φ R.lam R.c₀ T (W T))

/-- The gap `R(fhat_{N+1}) - LOO_{N+1}` between the risk of the fit on all `N + 1` points and the
leave-one-out risk (whose fits use `N` points). -/
noncomputable def fitDiff (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    (S : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) : ℝ :=
  (R.succ W hWm hW).fitRisk P S - R.looF S

lemma fitDiff_measurable (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] : Measurable (R.fitDiff W hWm hW P) := by
  have h1 : Measurable ((R.succ W hWm hW).fitRisk P) :=
    @fitRisk_measurable 𝒳 _ m (N + 1) (R.succ W hWm hW) P ‹_›
  exact h1.sub R.looF_measurable

lemma fitDiff_abs_le (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] (S : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) :
    |R.fitDiff W hWm hW P S| ≤ 2 * R.B := by
  have h1 : |(R.succ W hWm hW).fitRisk P S| ≤ R.B :=
    @fitRisk_abs_le 𝒳 _ m (N + 1) (R.succ W hWm hW) P ‹_› S
  have h2 := R.looF_bound S
  unfold fitDiff
  calc |(R.succ W hWm hW).fitRisk P S - R.looF S|
      ≤ |(R.succ W hWm hW).fitRisk P S| + |R.looF S| := abs_sub _ _
    _ ≤ 2 * R.B := by linarith

/-- **Bounded differences of `R(fhat_{N+1}) - LOO`**: at most `(B + 2Q)/(N + 1)`. -/
lemma fitDiff_bdd_diff (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] (S S' : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b))
    (k : Fin (N + 1)) (hk : ∀ i, i ≠ k → S i = S' i) :
    |R.fitDiff W hWm hW P S - R.fitDiff W hWm hW P S'| ≤
      (R.B + 2 * R.Q) / ((N : ℝ) + 1) := by
  have h1 : |(R.succ W hWm hW).fitRisk P S - (R.succ W hWm hW).fitRisk P S'| ≤
      R.Q / ((N : ℝ) + 1) := by
    have := @fitRisk_bdd_diff 𝒳 _ m (N + 1) (R.succ W hWm hW) P ‹_› S S' k hk
    push_cast at this
    exact this
  have h2 := R.looF_bdd_diff S S' k hk
  unfold fitDiff
  have e : (R.B + 2 * R.Q) / ((N : ℝ) + 1) =
      R.Q / ((N : ℝ) + 1) + (R.B + R.Q) / ((N : ℝ) + 1) := by ring
  rw [e]
  calc |(R.succ W hWm hW).fitRisk P S - R.looF S -
        ((R.succ W hWm hW).fitRisk P S' - R.looF S')|
      = |((R.succ W hWm hW).fitRisk P S - (R.succ W hWm hW).fitRisk P S') -
        (R.looF S - R.looF S')| := by ring_nf
    _ ≤ |(R.succ W hWm hW).fitRisk P S - (R.succ W hWm hW).fitRisk P S'| +
        |R.looF S - R.looF S'| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

/-- The risk of the fit on the first `N` points of an `(N + 1)`-sample has the law of the risk of
the fit on `N` points. -/
lemma marginal_fitRisk (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] :
    ∫ S, R.fitRisk P (fun j => S j.castSucc) ∂(Measure.pi fun _ : Fin (N + 1) => P) =
      ∫ T, R.fitRisk P T ∂(Measure.pi fun _ : Fin N => P) := by
  have hg : Measurable (fun p : (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) ×
      (Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) => R.fitRisk P p.2) :=
    (R.fitRisk_measurable P).comp measurable_snd
  have := loo_term_integral P (fun T _ => R.fitRisk P T) hg (C := R.B)
    (fun T z => R.fitRisk_abs_le P T) (Fin.last N)
  simpa [Fin.succAbove_last] using this

/-- **Mean shift**: `|E[R(fhat_{N+1}) - LOO]| ≤ σ_g β_rm(N)`, `σ_g = 2 (M + b)`. -/
lemma fitDiff_mean_le (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] :
    |∫ S, R.fitDiff W hWm hW P S ∂(Measure.pi fun _ : Fin (N + 1) => P)| ≤
      2 * (R.M + R.b) * R.betaRm := by
  set μ := Measure.pi fun _ : Fin (N + 1) => P with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hm1 : Measurable ((R.succ W hWm hW).fitRisk P) :=
    @fitRisk_measurable 𝒳 _ m (N + 1) (R.succ W hWm hW) P ‹_›
  have hi1 : Integrable ((R.succ W hWm hW).fitRisk P) μ :=
    Integrable.of_bound hm1.aestronglyMeasurable R.B
      (Filter.Eventually.of_forall fun S => by
        rw [Real.norm_eq_abs]; exact @fitRisk_abs_le 𝒳 _ m (N + 1) (R.succ W hWm hW) P ‹_› S)
  have hi2 : Integrable R.looF μ :=
    Integrable.of_bound R.looF_measurable.aestronglyMeasurable R.B
      (Filter.Eventually.of_forall fun S => by rw [Real.norm_eq_abs]; exact R.looF_bound S)
  have hm0 : Measurable (fun S : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b) =>
      R.fitRisk P (fun j => S j.castSucc)) :=
    (R.fitRisk_measurable P).comp (measurable_pi_iff.2 fun j => measurable_pi_apply _)
  have hi0 : Integrable (fun S : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b) =>
      R.fitRisk P (fun j => S j.castSucc)) μ :=
    Integrable.of_bound hm0.aestronglyMeasurable R.B
      (Filter.Eventually.of_forall fun S => by
        rw [Real.norm_eq_abs]; exact R.fitRisk_abs_le P _)
  have hE : ∫ S, R.looF S ∂μ = ∫ S, R.fitRisk P (fun j => S j.castSucc) ∂μ := by
    rw [R.loo_expectation_eq_risk P, R.marginal_fitRisk P]
  have hD : ∫ S, R.fitDiff W hWm hW P S ∂μ =
      ∫ S, ((R.succ W hWm hW).fitRisk P S - R.fitRisk P (fun j => S j.castSucc)) ∂μ := by
    have e1 : ∫ S, R.fitDiff W hWm hW P S ∂μ =
        ∫ S, (R.succ W hWm hW).fitRisk P S ∂μ - ∫ S, R.looF S ∂μ := integral_sub hi1 hi2
    have e2 : ∫ S, ((R.succ W hWm hW).fitRisk P S - R.fitRisk P (fun j => S j.castSucc)) ∂μ =
        ∫ S, (R.succ W hWm hW).fitRisk P S ∂μ -
          ∫ S, R.fitRisk P (fun j => S j.castSucc) ∂μ := integral_sub hi1 hi0
    rw [e1, e2, hE]
  rw [hD]
  exact abs_integral_le μ (fun S => R.fitRisk_removal W hWm hW P S)

/-- **Main theorem (risk of the deployed fit, two-sided).** For any law `P` on
`𝒳 × [c₀ - b, c₀ + b]` and `N + 1` i.i.d. points,
`P(|R(fhat_{N+1}) - LOO| ≥ t + σ_g β_rm(N)) ≤ 2 exp(-2 (N+1) t² / (B + 2Q)²)`. -/
theorem fit_risk_ci (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin (N + 1) => P)
        {S | t + 2 * (R.M + R.b) * R.betaRm ≤
          |(R.succ W hWm hW).fitRisk P S - R.looF S|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * ((N : ℝ) + 1) * t ^ 2 / (R.B + 2 * R.Q) ^ 2)) := by
  set μ := Measure.pi fun _ : Fin (N + 1) => P with hμ
  have hc : 0 ≤ (R.B + 2 * R.Q) / ((N : ℝ) + 1) :=
    div_nonneg (add_nonneg R.B_pos.le (mul_nonneg (by norm_num) R.Q_nonneg)) (by positivity)
  have h := mcdiarmid_two_sided P (R.fitDiff W hWm hW P) (R.fitDiff_measurable W hWm hW P)
    (fun S => R.fitDiff_abs_le W hWm hW P S) hc
    (fun S S' k hk => R.fitDiff_bdd_diff W hWm hW P S S' k hk) ht
  have e : -2 * t ^ 2 / ((N + 1 : ℕ) * ((R.B + 2 * R.Q) / ((N : ℝ) + 1)) ^ 2) =
      -2 * ((N : ℝ) + 1) * t ^ 2 / (R.B + 2 * R.Q) ^ 2 := by
    push_cast
    have : ((N : ℝ) + 1) ≠ 0 := by positivity
    rw [div_pow, mul_div_assoc', div_div_eq_mul_div]
    field_simp
  rw [e] at h
  have hmean := R.fitDiff_mean_le W hWm hW P
  refine le_trans (measure_mono ?_) h
  intro S hS
  have hS' : t + 2 * (R.M + R.b) * R.betaRm ≤ |R.fitDiff W hWm hW P S| := hS
  show t ≤ |R.fitDiff W hWm hW P S - ∫ x', R.fitDiff W hWm hW P x' ∂μ|
  have htri : |R.fitDiff W hWm hW P S| ≤
      |R.fitDiff W hWm hW P S - ∫ x', R.fitDiff W hWm hW P x' ∂μ| +
        |∫ x', R.fitDiff W hWm hW P x' ∂μ| := by
    have := abs_add_le (R.fitDiff W hWm hW P S - ∫ x', R.fitDiff W hWm hW P x' ∂μ)
      (∫ x', R.fitDiff W hWm hW P x' ∂μ)
    simpa using this
  linarith

/-- **Confidence interval form.** With probability at least `1 - δ`,
`|R(fhat_{N+1}) - LOO| < (B + 2Q) √(log(2/δ)/(2 (N+1))) + σ_g β_rm(N)`. -/
theorem fit_risk_ci_delta (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Measure.pi fun _ : Fin (N + 1) => P)
        {S | (R.B + 2 * R.Q) * Real.sqrt (Real.log (2 / δ) / (2 * ((N : ℝ) + 1))) +
            2 * (R.M + R.b) * R.betaRm ≤
          |(R.succ W hWm hW).fitRisk P S - R.looF S|} ≤ ENNReal.ofReal δ := by
  set t := (R.B + 2 * R.Q) * Real.sqrt (Real.log (2 / δ) / (2 * ((N : ℝ) + 1))) with ht
  have hBQ : 0 < R.B + 2 * R.Q :=
    add_pos_of_pos_of_nonneg R.B_pos (mul_nonneg (by norm_num) R.Q_nonneg)
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have h := R.fit_risk_ci W hWm hW P ht0
  refine h.trans (le_of_eq ?_)
  congr 1
  have hsq : t ^ 2 = (R.B + 2 * R.Q) ^ 2 * (Real.log (2 / δ) / (2 * ((N : ℝ) + 1))) := by
    rw [ht, mul_pow, Real.sq_sqrt (by positivity)]
  have hexp : -2 * ((N : ℝ) + 1) * t ^ 2 / (R.B + 2 * R.Q) ^ 2 = -Real.log (2 / δ) := by
    rw [hsq]
    have : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hexp, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

end RidgeSetup


/-! ### Non-vacuity: explicit clipped ridge on all `N + 1` points -/

section Concrete

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}

/-- **Explicit statement.** Clipped ridge with the explicit weights `(ΦᵀΦ + NλI)⁻¹ Φᵀ(y - c₀)`:
for every law `P` on `𝒳 × [c₀ - b, c₀ + b]` and `N + 1` i.i.d. points, with probability at least
`1 - δ` the risk of the clipped ridge fit on all `N + 1` points is within
`(B + 2Q) √(log(2/δ)/(2 (N+1))) + σ_g β_rm(N)` of the LOO risk (`B = (2b)²`, `M = b`). -/
theorem ridge_clip_fit_risk_ci (φ : 𝒳 → Fin m → ℝ) (hφm : Measurable φ) {lam c₀ b κ F : ℝ}
    (N : ℕ) (hN : 0 < N) (hlam : 0 < lam) (hκ : 0 ≤ κ) (hb : 0 < b) (hF : 0 ≤ F)
    (hFκ : κ * (b ^ 2 / (4 * lam)) ≤ F ^ 2) (hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ)
    (P : Measure (𝒳 × Set.Icc (c₀ - b) (c₀ + b))) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let R := ridgeSetupClip (𝒳 := 𝒳) (m := m) φ hφm (lam := lam) (c₀ := c₀) (b := b) (κ := κ)
      (F := F) N hN hlam hκ hb hF hFκ hφ
    (Measure.pi fun _ : Fin (N + 1) => P)
        {S | (R.B + 2 * R.Q) * Real.sqrt (Real.log (2 / δ) / (2 * ((N : ℝ) + 1))) +
            2 * (R.M + R.b) * R.betaRm ≤
          |(R.succ (ridgeW φ lam c₀) (measurable_ridgeW φ hφm lam c₀ (N + 1))
              (fun T _ => ridgeW_normalEq φ hlam (Nat.succ_pos N) T)).fitRisk P S -
            R.looF S|} ≤ ENNReal.ofReal δ := by
  intro R
  exact @RidgeSetup.fit_risk_ci_delta 𝒳 _ m N R _ _ _ P ‹_› δ hδ0 hδ1

end Concrete

end LOORisk

end Formal.Stats.NoiseConfounding
