import Mathlib
import Formal.Stats.NoiseConfounding

/-!
# A finite-sample, distribution-free confidence interval for the risk of ridge regression from
# its leave-one-out errors

Companion to `Formal.Stats.NoiseConfounding` (entry `noise-misspecification-confounding`, result
L1 of `PROOF.md`). Ridge regression with an explicit finite feature map `φ : 𝒳 → ℝ^m`
(`‖φ x‖² ≤ κ`; a random-feature bank with normalised kernel `k_m = φ ⬝ φ'`) on labels in
`[c₀ - b, c₀ + b]` (`b = R/2`, `c₀ = c + R/2`), penalty `λ` in the normalised objective
`(1/N) ∑ (φ(x_j) ⬝ w - (y_j - c₀))² + λ ‖w‖²`.

* **Uniform stability** (`ridge_replace_stab`): replacing one of the `N` points moves every
  prediction by at most `2(F + b) κ / (N λ)`, where `F² ≥ κ b²/(4λ)` bounds the prediction size
  (`ridge_pred_abs_le`).
* **Bounded differences of the LOO risk** (`loo_bdd_diff`): replacing one of the `N + 1` points
  changes `LOO` by at most `(B + Q)/(N + 1)`, `B = (M + b)²`, `Q = 2(M + b) · 2(F + b) κ / λ`.
* **McDiarmid, two-sided, no atomless assumption** (`mcdiarmid_two_sided`), obtained from the
  injective-domain version `mcdiarmid_lower_tail` by adjoining an independent uniform coordinate.
* **Main theorem** (`loo_risk_ci`, `loo_risk_ci_delta`): `P(|LOO - E LOO| ≥ t) ≤ 2 exp(-2 (N+1) t²/(B+Q)²)`,
  where `E LOO = E R(fhat_N)` is the expected risk of the fit on `N = n - 1` points
  (`loo_expectation_eq_risk`).
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Formal.Stats.NoiseConfounding

namespace LOORisk

/-! ### McDiarmid, two-sided, without an atomless coordinate -/

section McD2

variable {α : Type*} [MeasurableSpace α]

/-- One-sided McDiarmid for bounded differences valid on every pair of configurations. -/
lemma mcdiarmid_lower_free (P : Measure α) [IsProbabilityMeasure P] {n : ℕ}
    (G : (Fin n → α) → ℝ) {C c t : ℝ} (hG : Measurable G) (hC : ∀ x, |G x| ≤ C) (hc : 0 ≤ c)
    (hbd : ∀ x x' k, (∀ i, i ≠ k → x i = x' i) → |G x - G x'| ≤ c) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P) {x | G x - ∫ x', G x' ∂(Measure.pi fun _ : Fin n => P) ≤ -t} ≤
      ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (n * c ^ 2))) := by
  set P' : Measure (α × unitInterval) := P.prod (volume : Measure unitInterval) with hP'
  have hdiag : MeasurableSet (Set.diagonal unitInterval) := by
    have := measurableSet_eq_fun (measurable_fst (α := unitInterval) (β := unitInterval))
      measurable_snd
    simpa [Set.diagonal] using this
  have hnull : ∀ b : unitInterval, P' (Prod.snd ⁻¹' {b}) = 0 := by
    intro b
    have : (Prod.snd : α × unitInterval → unitInterval) ⁻¹' {b} =
        (Set.univ : Set α) ×ˢ {b} := by ext; simp
    rw [hP', this, Measure.prod_prod]
    simp
  set proj : (Fin n → α × unitInterval) → (Fin n → α) := fun x i => (x i).1 with hproj
  have hprojm : Measurable proj :=
    measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
  have hmap : (Measure.pi fun _ : Fin n => P').map proj = Measure.pi fun _ : Fin n => P := by
    rw [hproj, Measure.pi_map_pi (μ := fun _ : Fin n => P') (f := fun _ => Prod.fst)
      (fun _ => measurable_fst.aemeasurable)]
    congr 1; funext i
    rw [hP', Measure.map_fst_prod, measure_univ, one_smul]
  have hG' : Measurable (G ∘ proj) := hG.comp hprojm
  have hmain := mcdiarmid_lower_tail P' Prod.snd measurable_snd hdiag hnull (G ∘ proj)
    (fun _ : Fin n => c) (C := C) hG' (fun x => hC _) (fun _ => hc)
    (fun x x' k _ _ h => hbd _ _ k (fun i hi => by simp only [hproj, h i hi])) ht
  have hsum : ∑ _k : Fin n, c ^ 2 = n * c ^ 2 := by simp
  rw [hsum] at hmain
  have hint : ∫ x, (G ∘ proj) x ∂(Measure.pi fun _ : Fin n => P') =
      ∫ x', G x' ∂(Measure.pi fun _ : Fin n => P) := by
    rw [← hmap, integral_map hprojm.aemeasurable hG.aestronglyMeasurable]; rfl
  rw [hint] at hmain
  have hset : MeasurableSet {x | G x - ∫ x', G x' ∂(Measure.pi fun _ : Fin n => P) ≤ -t} :=
    measurableSet_le (hG.sub_const _) measurable_const
  have : (Measure.pi fun _ : Fin n => P) {x | G x - ∫ x', G x' ∂(Measure.pi fun _ : Fin n => P) ≤ -t}
      = (Measure.pi fun _ : Fin n => P')
        {x | (G ∘ proj) x - ∫ x', G x' ∂(Measure.pi fun _ : Fin n => P) ≤ -t} := by
    have h := Measure.map_apply (μ := Measure.pi fun _ : Fin n => P') hprojm hset
    rw [hmap] at h
    exact h
  rw [this]
  exact hmain

/-- **McDiarmid's inequality, two-sided.** `F` measurable with `|F| ≤ C` and bounded differences
`c` (for every pair of configurations that differ in one coordinate, atoms allowed):
`P^n(|F - E F| ≥ t) ≤ 2 exp(-2 t² / (n c²))`. -/
theorem mcdiarmid_two_sided (P : Measure α) [IsProbabilityMeasure P] {n : ℕ}
    (F : (Fin n → α) → ℝ) {C c t : ℝ} (hF : Measurable F) (hC : ∀ x, |F x| ≤ C) (hc : 0 ≤ c)
    (hbd : ∀ x x' k, (∀ i, i ≠ k → x i = x' i) → |F x - F x'| ≤ c) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
        {x | t ≤ |F x - ∫ x', F x' ∂(Measure.pi fun _ : Fin n => P)|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / (n * c ^ 2))) := by
  set μ : Measure (Fin n → α) := Measure.pi fun _ : Fin n => P with hμ
  have h1 := mcdiarmid_lower_free P F hF hC hc hbd ht
  have h2 := mcdiarmid_lower_free P (fun x => -F x) hF.neg (fun x => by simpa using hC x) hc
    (fun x x' k h => by
      have := hbd x x' k h
      rw [show -F x - -F x' = -(F x - F x') by ring, abs_neg]; exact this) ht
  have hneg : ∫ x', (-F x') ∂μ = -∫ x', F x' ∂μ := integral_neg _
  rw [hneg] at h2
  have hsub : {x | t ≤ |F x - ∫ x', F x' ∂μ|} ⊆
      {x | F x - ∫ x', F x' ∂μ ≤ -t} ∪ {x | -F x - -∫ x', F x' ∂μ ≤ -t} := by
    intro x hx
    have hx' : t ≤ |F x - ∫ x', F x' ∂μ| := hx
    rcases le_abs'.1 hx' with h | h
    · left; exact h
    · right
      show -F x - -∫ x', F x' ∂μ ≤ -t
      linarith
  calc μ {x | t ≤ |F x - ∫ x', F x' ∂μ|}
      ≤ μ ({x | F x - ∫ x', F x' ∂μ ≤ -t} ∪ {x | -F x - -∫ x', F x' ∂μ ≤ -t}) := measure_mono hsub
    _ ≤ μ {x | F x - ∫ x', F x' ∂μ ≤ -t} + μ {x | -F x - -∫ x', F x' ∂μ ≤ -t} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (n * c ^ 2))) +
        ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (n * c ^ 2))) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / (n * c ^ 2))) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, two_mul]

end McD2

/-! ### Ridge regression on an explicit feature map: norm bound and uniform stability -/

section Ridge

variable {𝒳 : Type*} {m : ℕ}

/-- First-order (normal) equation of ridge regression on the points `T`, in weak form: `w`
minimises `(1/N) ∑_j (φ(x_j) ⬝ w - (y_j - c₀))² + λ ‖w‖²` iff for every direction `v`,
`∑_j (φ(x_j) ⬝ w - (y_j - c₀)) (φ(x_j) ⬝ v) + N λ (w ⬝ v) = 0`. -/
def NormalEq (φ : 𝒳 → Fin m → ℝ) (lam c₀ : ℝ) {N : ℕ} (T : Fin N → 𝒳 × ℝ) (w : Fin m → ℝ) :
    Prop :=
  ∀ v : Fin m → ℝ, ∑ j, ((φ (T j).1 ⬝ᵥ w) - ((T j).2 - c₀)) * (φ (T j).1 ⬝ᵥ v) +
    (N : ℝ) * lam * (w ⬝ᵥ v) = 0

lemma dot_self_eq_nrm_sq (w : Fin m → ℝ) : w ⬝ᵥ w = nrm w ^ 2 := by
  rw [nrm_sq]; simp [dotProduct, sq]

/-- `‖w‖² ≤ b²/(4λ)`: the sharp norm bound of ridge regression with labels `|y - c₀| ≤ b`. -/
lemma ridge_w_sq_le {φ : 𝒳 → Fin m → ℝ} {lam c₀ b : ℝ} {N : ℕ} (hN : 0 < N) (hlam : 0 < lam)
    {T : Fin N → 𝒳 × ℝ} {w : Fin m → ℝ} (hw : NormalEq φ lam c₀ T w)
    (hy : ∀ j, |(T j).2 - c₀| ≤ b) : w ⬝ᵥ w ≤ b ^ 2 / (4 * lam) := by
  have h := hw w
  have hterm : ∀ j, -(b ^ 2 / 4) ≤ ((φ (T j).1 ⬝ᵥ w) - ((T j).2 - c₀)) * (φ (T j).1 ⬝ᵥ w) := by
    intro j
    have h1 : ((T j).2 - c₀) ^ 2 ≤ b ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
      rwa [sq_abs] at this
    nlinarith [sq_nonneg ((φ (T j).1 ⬝ᵥ w) - ((T j).2 - c₀) / 2)]
  have hsum : ∑ j : Fin N, -(b ^ 2 / 4) ≤
      ∑ j, ((φ (T j).1 ⬝ᵥ w) - ((T j).2 - c₀)) * (φ (T j).1 ⬝ᵥ w) :=
    Finset.sum_le_sum fun j _ => hterm j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Prediction bound: `|φ(x) ⬝ w| ≤ F` whenever `κ b²/(4λ) ≤ F²`. -/
lemma ridge_pred_abs_le {φ : 𝒳 → Fin m → ℝ} {lam c₀ b κ F : ℝ} {N : ℕ} (hN : 0 < N)
    (hlam : 0 < lam) (hF : 0 ≤ F) (hFκ : κ * (b ^ 2 / (4 * lam)) ≤ F ^ 2)
    (hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ) {T : Fin N → 𝒳 × ℝ} {w : Fin m → ℝ}
    (hw : NormalEq φ lam c₀ T w) (hy : ∀ j, |(T j).2 - c₀| ≤ b) (x : 𝒳) :
    |φ x ⬝ᵥ w| ≤ F := by
  have h1 := ridge_w_sq_le hN hlam hw hy
  rw [dot_self_eq_nrm_sq] at h1
  have h2 := abs_dot_le_nrm (φ x) w
  have h3 : (nrm (φ x) * nrm w) ^ 2 ≤ F ^ 2 := by
    rw [mul_pow]
    calc nrm (φ x) ^ 2 * nrm w ^ 2 ≤ κ * (b ^ 2 / (4 * lam)) :=
          mul_le_mul (hφ x) h1 (sq_nonneg _) (le_trans (sq_nonneg _) (hφ x))
      _ ≤ F ^ 2 := hFκ
  have h4 : nrm (φ x) * nrm w ≤ F := by
    have := abs_le_of_sq_le_sq' h3 hF
    exact this.2
  exact h2.trans h4

lemma nrm_le_sqrt {v : Fin m → ℝ} {κ : ℝ} (h : nrm v ^ 2 ≤ κ) : nrm v ≤ Real.sqrt κ := by
  calc nrm v = Real.sqrt (nrm v ^ 2) := (Real.sqrt_sq (nrm_nonneg v)).symm
    _ ≤ Real.sqrt κ := Real.sqrt_le_sqrt h

/-- **Uniform stability of ridge regression (replace one of `N` points).** Both fits satisfy the
normal equations; the points agree off `k`; labels `|y - c₀| ≤ b`. Then every prediction moves by at
most `2 (F + b) κ / (N λ)`. -/
theorem ridge_replace_stab {φ : 𝒳 → Fin m → ℝ} {lam c₀ b κ F : ℝ} {N : ℕ} (hN : 0 < N)
    (hlam : 0 < lam) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hF : 0 ≤ F)
    (hFκ : κ * (b ^ 2 / (4 * lam)) ≤ F ^ 2) (hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ)
    {T T' : Fin N → 𝒳 × ℝ} {k : Fin N} (hk : ∀ j, j ≠ k → T j = T' j)
    (hy : ∀ j, |(T j).2 - c₀| ≤ b) (hy' : ∀ j, |(T' j).2 - c₀| ≤ b)
    {w w' : Fin m → ℝ} (hw : NormalEq φ lam c₀ T w) (hw' : NormalEq φ lam c₀ T' w') (x : 𝒳) :
    |φ x ⬝ᵥ w - φ x ⬝ᵥ w'| ≤ 2 * (F + b) * κ / (N * lam) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set Δ : Fin m → ℝ := w - w' with hΔ
  set d := nrm Δ with hd
  set s := Real.sqrt κ with hs
  have hss : s * s = κ := Real.mul_self_sqrt hκ
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have e1 := hw Δ
  have e2 := hw' Δ
  set r : Fin N → ℝ := fun j => (φ (T j).1 ⬝ᵥ w) - ((T j).2 - c₀) with hr
  set r' : Fin N → ℝ := fun j => (φ (T' j).1 ⬝ᵥ w') - ((T' j).2 - c₀) with hr'
  set g : Fin N → ℝ := fun j => r j * (φ (T j).1 ⬝ᵥ Δ) - r' j * (φ (T' j).1 ⬝ᵥ Δ) with hg
  have hdd : w ⬝ᵥ Δ - w' ⬝ᵥ Δ = nrm Δ ^ 2 := by
    rw [← sub_dotProduct, ← dot_self_eq_nrm_sq]
  have hsumg : ∑ j, g j = -((N : ℝ) * lam * nrm Δ ^ 2) := by
    have : ∑ j, g j = ∑ j, r j * (φ (T j).1 ⬝ᵥ Δ) - ∑ j, r' j * (φ (T' j).1 ⬝ᵥ Δ) := by
      simp only [hg, Finset.sum_sub_distrib]
    rw [this]
    have e1' : ∑ j, r j * (φ (T j).1 ⬝ᵥ Δ) = -((N : ℝ) * lam * (w ⬝ᵥ Δ)) := by
      have := e1; simp only [hr]; linarith
    have e2' : ∑ j, r' j * (φ (T' j).1 ⬝ᵥ Δ) = -((N : ℝ) * lam * (w' ⬝ᵥ Δ)) := by
      have := e2; simp only [hr']; linarith
    rw [e1', e2']
    have : -((N : ℝ) * lam * (w ⬝ᵥ Δ)) - -((N : ℝ) * lam * (w' ⬝ᵥ Δ)) =
        -((N : ℝ) * lam * (w ⬝ᵥ Δ - w' ⬝ᵥ Δ)) := by ring
    rw [this, hdd]
  have hgnn : ∀ j, j ≠ k → 0 ≤ g j := by
    intro j hj
    have hT := hk j hj
    have h1 : r j - r' j = φ (T j).1 ⬝ᵥ Δ := by
      have e : r' j = (φ (T j).1 ⬝ᵥ w') - ((T j).2 - c₀) := by simp only [hr', ← hT]
      have h2 : r j = (φ (T j).1 ⬝ᵥ w) - ((T j).2 - c₀) := rfl
      rw [e, h2, hΔ, dotProduct_sub]; ring
    have : g j = (φ (T j).1 ⬝ᵥ Δ) ^ 2 := by
      have hg' : g j = r j * (φ (T j).1 ⬝ᵥ Δ) - r' j * (φ (T' j).1 ⬝ᵥ Δ) := rfl
      rw [hg', ← hT, ← sub_mul, h1, sq]
    rw [this]; exact sq_nonneg _
  have hge : g k ≤ ∑ j, g j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have : 0 ≤ ∑ j ∈ Finset.univ.erase k, g j :=
      Finset.sum_nonneg fun j hj => hgnn j (Finset.ne_of_mem_erase hj)
    linarith
  have hrk : |r k| ≤ F + b := by
    have h1 := ridge_pred_abs_le hN hlam hF hFκ hφ hw hy (T k).1
    have h2 := hy k
    calc |r k| ≤ |φ (T k).1 ⬝ᵥ w| + |(T k).2 - c₀| := by simp only [hr]; exact abs_sub _ _
      _ ≤ F + b := add_le_add h1 h2
  have hrk' : |r' k| ≤ F + b := by
    have h1 := ridge_pred_abs_le hN hlam hF hFκ hφ hw' hy' (T' k).1
    have h2 := hy' k
    calc |r' k| ≤ |φ (T' k).1 ⬝ᵥ w'| + |(T' k).2 - c₀| := by simp only [hr']; exact abs_sub _ _
      _ ≤ F + b := add_le_add h1 h2
  have hpk : |φ (T k).1 ⬝ᵥ Δ| ≤ s * d :=
    (abs_dot_le_nrm _ _).trans (mul_le_mul_of_nonneg_right (nrm_le_sqrt (hφ _)) (nrm_nonneg _))
  have hpk' : |φ (T' k).1 ⬝ᵥ Δ| ≤ s * d :=
    (abs_dot_le_nrm _ _).trans (mul_le_mul_of_nonneg_right (nrm_le_sqrt (hφ _)) (nrm_nonneg _))
  have hgk : |g k| ≤ 2 * (F + b) * (s * d) := by
    have h1 : |r k * (φ (T k).1 ⬝ᵥ Δ)| ≤ (F + b) * (s * d) := by
      rw [abs_mul]; exact mul_le_mul hrk hpk (abs_nonneg _) (by linarith)
    have h2 : |r' k * (φ (T' k).1 ⬝ᵥ Δ)| ≤ (F + b) * (s * d) := by
      rw [abs_mul]; exact mul_le_mul hrk' hpk' (abs_nonneg _) (by linarith)
    calc |g k| ≤ |r k * (φ (T k).1 ⬝ᵥ Δ)| + |r' k * (φ (T' k).1 ⬝ᵥ Δ)| := by
          simp only [hg]; exact abs_sub _ _
      _ ≤ 2 * (F + b) * (s * d) := by linarith
  -- N λ d² ≤ 2 (F + b) s d
  have hmain : (N : ℝ) * lam * d ^ 2 ≤ 2 * (F + b) * (s * d) := by
    have : -((N : ℝ) * lam * d ^ 2) ≥ g k := by rw [hd]; rw [← hsumg]; exact hge
    have := neg_abs_le (g k)
    have := le_abs_self (g k)
    nlinarith [abs_nonneg (g k)]
  have hd0 : 0 ≤ d := nrm_nonneg _
  have hdb : d ≤ 2 * (F + b) * s / (N * lam) := by
    rw [le_div_iff₀ (by positivity)]
    by_cases hd' : d = 0
    · rw [hd', zero_mul]; exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hF hb)) hs0
    · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd')
      have : (N : ℝ) * lam * d * d ≤ 2 * (F + b) * s * d := by nlinarith [hmain]
      nlinarith [this]
  have hx : |φ x ⬝ᵥ w - φ x ⬝ᵥ w'| ≤ s * d := by
    have : φ x ⬝ᵥ w - φ x ⬝ᵥ w' = φ x ⬝ᵥ Δ := by rw [hΔ, dotProduct_sub]
    rw [this]
    exact (abs_dot_le_nrm _ _).trans (mul_le_mul_of_nonneg_right (nrm_le_sqrt (hφ _)) hd0)
  calc |φ x ⬝ᵥ w - φ x ⬝ᵥ w'| ≤ s * d := hx
    _ ≤ s * (2 * (F + b) * s / (N * lam)) := mul_le_mul_of_nonneg_left hdb hs0
    _ = 2 * (F + b) * κ / (N * lam) := by rw [← hss]; ring

end Ridge

/-! ### Bounded differences of the leave-one-out risk of ridge regression -/

section LOOBdd

variable {𝒳 : Type*} {m : ℕ}

/-- The ridge predictor `x ↦ c₀ + τ(φ(x) ⬝ w)`; `τ = id` is plain ridge, `τ = clip` clips to the
label interval. -/
noncomputable def ridgePred (φ : 𝒳 → Fin m → ℝ) (c₀ : ℝ) (τ : ℝ → ℝ) (w : Fin m → ℝ) (x : 𝒳) :
    ℝ :=
  c₀ + τ (φ x ⬝ᵥ w)

lemma loss_bound {τ : ℝ → ℝ} {c₀ b M a y : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) (hτ : |τ a| ≤ M)
    (hy : |y - c₀| ≤ b) : (y - (c₀ + τ a)) ^ 2 ≤ (M + b) ^ 2 := by
  have : |y - (c₀ + τ a)| ≤ M + b := by
    have h1 : y - (c₀ + τ a) = (y - c₀) - τ a := by ring
    rw [h1]; exact (abs_sub _ _).trans (by linarith)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  rwa [sq_abs] at h2

lemma loss_lip {τ : ℝ → ℝ} {c₀ b M a a' y : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hτl : ∀ a a', |τ a - τ a'| ≤ |a - a'|) (hτ : |τ a| ≤ M) (hτ' : |τ a'| ≤ M)
    (hy : |y - c₀| ≤ b) :
    |(y - (c₀ + τ a)) ^ 2 - (y - (c₀ + τ a')) ^ 2| ≤ 2 * (M + b) * |a - a'| := by
  have h1 : (y - (c₀ + τ a)) ^ 2 - (y - (c₀ + τ a')) ^ 2 =
      (τ a' - τ a) * (2 * (y - c₀) - τ a - τ a') := by ring
  rw [h1, abs_mul]
  have h2 : |τ a' - τ a| ≤ |a - a'| := by rw [abs_sub_comm]; exact hτl a a'
  have h3 : |2 * (y - c₀) - τ a - τ a'| ≤ 2 * (M + b) := by
    have : 2 * (y - c₀) - τ a - τ a' = 2 * (y - c₀) - τ a - τ a' := rfl
    calc |2 * (y - c₀) - τ a - τ a'| ≤ |2 * (y - c₀) - τ a| + |τ a'| := abs_sub _ _
      _ ≤ |2 * (y - c₀)| + |τ a| + |τ a'| := by linarith [abs_sub (2 * (y - c₀)) (τ a)]
      _ ≤ 2 * (M + b) := by rw [abs_mul]; norm_num; linarith [abs_nonneg (y - c₀)]
  calc |τ a' - τ a| * |2 * (y - c₀) - τ a - τ a'| ≤ |a - a'| * (2 * (M + b)) :=
        mul_le_mul h2 h3 (abs_nonneg _) (abs_nonneg _)
    _ = 2 * (M + b) * |a - a'| := by ring

/-- **Bounded differences of the leave-one-out risk.** Learner `A T = ridgePred φ c₀ τ (W T)` where
`W T` solves the normal equations on `T`; `τ` is 1-Lipschitz with `|τ a| ≤ M` for `|a| ≤ F`.
Replacing one of `N + 1` points (labels within `b` of `c₀`) changes the LOO risk by at most
`((M+b)² + 2(M+b) · 2(F+b)κ/λ)/(N+1)`. -/
theorem loo_bdd_diff {φ : 𝒳 → Fin m → ℝ} {lam c₀ b κ F M : ℝ} {N : ℕ} (hN : 0 < N)
    (hlam : 0 < lam) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hF : 0 ≤ F) (hM0 : 0 ≤ M)
    (hFκ : κ * (b ^ 2 / (4 * lam)) ≤ F ^ 2) (hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ)
    (W : (Fin N → 𝒳 × ℝ) → Fin m → ℝ)
    (hW : ∀ T, (∀ j, |(T j).2 - c₀| ≤ b) → NormalEq φ lam c₀ T (W T))
    {τ : ℝ → ℝ} (hτl : ∀ a a', |τ a - τ a'| ≤ |a - a'|) (hτM : ∀ a, |a| ≤ F → |τ a| ≤ M)
    {s s' : Fin (N + 1) → 𝒳 × ℝ} (hs : ∀ i, |(s i).2 - c₀| ≤ b) (hs' : ∀ i, |(s' i).2 - c₀| ≤ b)
    {k : Fin (N + 1)} (hk : ∀ i, i ≠ k → s i = s' i) :
    |looRisk (fun T => ridgePred φ c₀ τ (W T)) s - looRisk (fun T => ridgePred φ c₀ τ (W T)) s'| ≤
      ((M + b) ^ 2 + 2 * (M + b) * (2 * (F + b) * κ / lam)) / ((N : ℝ) + 1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set A : (Fin N → 𝒳 × ℝ) → 𝒳 → ℝ := fun T => ridgePred φ c₀ τ (W T) with hA
  set β : ℝ := 2 * (F + b) * κ / (N * lam) with hβ
  have hpredF : ∀ (T : Fin N → 𝒳 × ℝ), (∀ j, |(T j).2 - c₀| ≤ b) → ∀ x, |φ x ⬝ᵥ W T| ≤ F :=
    fun T hT x => ridge_pred_abs_le hN hlam hF hFκ hφ (hW T hT) hT x
  -- every term lies in [0, (M+b)^2]
  have hterm_bd : ∀ i, 0 ≤ looTerm A s i ∧ looTerm A s i ≤ (M + b) ^ 2 := by
    intro i
    refine ⟨sq_nonneg _, ?_⟩
    exact loss_bound hb hM0 (hτM _ (hpredF _ (fun j => hs _) _)) (hs i)
  have hterm_bd' : ∀ i, 0 ≤ looTerm A s' i ∧ looTerm A s' i ≤ (M + b) ^ 2 := by
    intro i
    refine ⟨sq_nonneg _, ?_⟩
    exact loss_bound hb hM0 (hτM _ (hpredF _ (fun j => hs' _) _)) (hs' i)
  have hk_eq : (fun j => s (k.succAbove j)) = (fun j => s' (k.succAbove j)) := by
    funext j; exact hk _ (Fin.succAbove_ne k j)
  have hdk : |looTerm A s k - looTerm A s' k| ≤ (M + b) ^ 2 := by
    have h1 := hterm_bd k
    have h2 := hterm_bd' k
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hdi : ∀ i, i ≠ k → |looTerm A s i - looTerm A s' i| ≤ 2 * (M + b) * β := by
    intro i hi
    obtain ⟨j0, hj0⟩ := Fin.exists_succAbove_eq (x := k) (y := i) (Ne.symm hi)
    have hstab := ridge_replace_stab (φ := φ) (lam := lam) (c₀ := c₀) (b := b) (κ := κ) (F := F)
      hN hlam hκ hb hF hFκ hφ (T := fun j => s (i.succAbove j)) (T' := fun j => s' (i.succAbove j))
      (k := j0) (fun j hj => hk _ (by
        intro h; apply hj; exact Fin.succAbove_right_injective (h.trans hj0.symm)))
      (fun j => hs _) (fun j => hs' _) (hW _ (fun j => hs _)) (hW _ (fun j => hs' _)) (s i).1
    have hsi : s i = s' i := hk i hi
    have hl := loss_lip (τ := τ) (c₀ := c₀) (b := b) (M := M) (y := (s i).2)
      (a := φ (s i).1 ⬝ᵥ W (fun j => s (i.succAbove j)))
      (a' := φ (s i).1 ⬝ᵥ W (fun j => s' (i.succAbove j))) hb hM0 hτl
      (hτM _ (hpredF (fun j => s (i.succAbove j)) (fun j => hs _) (s i).1))
      (hτM _ (hpredF (fun j => s' (i.succAbove j)) (fun j => hs' _) (s i).1)) (hs i)
    have : looTerm A s i - looTerm A s' i =
        ((s i).2 - (c₀ + τ (φ (s i).1 ⬝ᵥ W (fun j => s (i.succAbove j))))) ^ 2 -
        ((s i).2 - (c₀ + τ (φ (s i).1 ⬝ᵥ W (fun j => s' (i.succAbove j))))) ^ 2 := by
      simp only [looTerm, hA, ridgePred, ← hsi]
    rw [this]
    refine hl.trans ?_
    exact mul_le_mul_of_nonneg_left hstab (by positivity)
  have hsum : |∑ i, looTerm A s i - ∑ i, looTerm A s' i| ≤
      (M + b) ^ 2 + N * (2 * (M + b) * β) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    calc |looTerm A s k - looTerm A s' k +
          ∑ i ∈ Finset.univ.erase k, (looTerm A s i - looTerm A s' i)|
        ≤ |looTerm A s k - looTerm A s' k| +
          |∑ i ∈ Finset.univ.erase k, (looTerm A s i - looTerm A s' i)| := abs_add_le _ _
      _ ≤ (M + b) ^ 2 + ∑ i ∈ Finset.univ.erase k, |looTerm A s i - looTerm A s' i| :=
          add_le_add hdk (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (M + b) ^ 2 + ∑ _i ∈ Finset.univ.erase k, 2 * (M + b) * β :=
          add_le_add le_rfl (Finset.sum_le_sum fun i hi => hdi i (Finset.ne_of_mem_erase hi))
      _ = (M + b) ^ 2 + N * (2 * (M + b) * β) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          simp
  have hNβ : (N : ℝ) * (2 * (M + b) * β) = 2 * (M + b) * (2 * (F + b) * κ / lam) := by
    rw [hβ]; field_simp
  unfold looRisk
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1))]
  calc 1 / ((N : ℝ) + 1) * |∑ i, looTerm A s i - ∑ i, looTerm A s' i|
      ≤ 1 / ((N : ℝ) + 1) * ((M + b) ^ 2 + 2 * (M + b) * (2 * (F + b) * κ / lam)) :=
        mul_le_mul_of_nonneg_left (hsum.trans (le_of_eq (by rw [hNβ]))) (by positivity)
    _ = _ := by ring

end LOOBdd

/-! ### The finite-sample interval -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}

/-- Measurability of a dot product of measurable vector fields. -/
lemma measurable_dot {β : Type*} [MeasurableSpace β] {f g : β → Fin m → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => f x ⬝ᵥ g x := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun a _ =>
    ((measurable_pi_apply a).comp hf).mul ((measurable_pi_apply a).comp hg)

/-- Forget the interval constraint on labels. -/
def toPair {c₀ b : ℝ} (z : 𝒳 × Set.Icc (c₀ - b) (c₀ + b)) : 𝒳 × ℝ := (z.1, (z.2 : ℝ))

lemma measurable_toPair {c₀ b : ℝ} : Measurable (toPair (𝒳 := 𝒳) (c₀ := c₀) (b := b)) :=
  measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)

lemma toPair_label_le {c₀ b : ℝ} (z : 𝒳 × Set.Icc (c₀ - b) (c₀ + b)) :
    |(toPair z).2 - c₀| ≤ b := by
  have h1 := z.2.2.1
  have h2 := z.2.2.2
  show |(z.2 : ℝ) - c₀| ≤ b
  rw [abs_le]; constructor <;> linarith

lemma measurable_looRisk {c₀ : ℝ} {N : ℕ} {φ : 𝒳 → Fin m → ℝ} (hφ : Measurable φ) {τ : ℝ → ℝ}
    (hτ : Measurable τ) {W : (Fin N → 𝒳 × ℝ) → Fin m → ℝ} (hW : Measurable W) :
    Measurable (looRisk (fun T => ridgePred φ c₀ τ (W T))) := by
  unfold looRisk looTerm ridgePred
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
  have hsi : Measurable fun s : Fin (N + 1) → 𝒳 × ℝ => s i := measurable_pi_apply i
  have hT : Measurable fun s : Fin (N + 1) → 𝒳 × ℝ => fun j => s (i.succAbove j) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hd : Measurable fun s : Fin (N + 1) → 𝒳 × ℝ =>
      φ (s i).1 ⬝ᵥ W (fun j => s (i.succAbove j)) :=
    measurable_dot (hφ.comp (measurable_fst.comp hsi)) (hW.comp hT)
  exact ((measurable_snd.comp hsi).sub (measurable_const.add (hτ.comp hd))).pow_const 2

lemma looTerm_bounds {φ : 𝒳 → Fin m → ℝ} {lam c₀ b κ F M : ℝ} {N : ℕ} (hN : 0 < N)
    (hlam : 0 < lam) (hb : 0 ≤ b) (hF : 0 ≤ F) (hM0 : 0 ≤ M)
    (hFκ : κ * (b ^ 2 / (4 * lam)) ≤ F ^ 2) (hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ)
    (W : (Fin N → 𝒳 × ℝ) → Fin m → ℝ)
    (hW : ∀ T, (∀ j, |(T j).2 - c₀| ≤ b) → NormalEq φ lam c₀ T (W T))
    {τ : ℝ → ℝ} (hτM : ∀ a, |a| ≤ F → |τ a| ≤ M)
    {s : Fin (N + 1) → 𝒳 × ℝ} (hs : ∀ i, |(s i).2 - c₀| ≤ b) (i : Fin (N + 1)) :
    0 ≤ looTerm (fun T => ridgePred φ c₀ τ (W T)) s i ∧
      looTerm (fun T => ridgePred φ c₀ τ (W T)) s i ≤ (M + b) ^ 2 := by
  refine ⟨sq_nonneg _, ?_⟩
  have hp := ridge_pred_abs_le hN hlam hF hFκ hφ (hW (fun j => s (i.succAbove j)) (fun j => hs _))
    (fun j => hs _) (s i).1
  exact loss_bound hb hM0 (hτM _ hp) (hs i)

/-- Integral of one leave-one-out term: a fresh-point loss of the fit on the other `N` points. -/
lemma loo_term_integral {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {N : ℕ} (g : (Fin N → α) → α → ℝ)
    (hg : Measurable (fun p : α × (Fin N → α) => g p.2 p.1)) {C : ℝ} (hC : ∀ T z, |g T z| ≤ C)
    (i : Fin (N + 1)) :
    ∫ S, g (fun j => S (i.succAbove j)) (S i) ∂(Measure.pi fun _ : Fin (N + 1) => P) =
      ∫ T, ∫ z, g T z ∂P ∂(Measure.pi fun _ : Fin N => P) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α) i)
      (Measure.pi fun _ : Fin (N + 1) => P) (P.prod (Measure.pi fun _ : Fin N => P)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => P) i
  have h := hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)
    (fun p : α × (Fin N → α) => g p.2 p.1)
  have hint : Integrable (fun p : α × (Fin N → α) => g p.2 p.1)
      (P.prod (Measure.pi fun _ : Fin N => P)) :=
    Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun p => by
      simpa using hC p.2 p.1)
  have hl : ∫ S, g (fun j => S (i.succAbove j)) (S i) ∂(Measure.pi fun _ : Fin (N + 1) => P) =
      ∫ p, g p.2 p.1 ∂(P.prod (Measure.pi fun _ : Fin N => P)) := by
    rw [← h]; rfl
  rw [hl, integral_prod_symm _ hint]

end Main

/-! ### Main theorem -/

/-- A ridge-regression setting on an explicit feature map, with all hypotheses of the theorem:
`φ` measurable with `‖φ x‖² ≤ κ`; labels within `b` of the centre `c₀` (`[c, c+R]` with
`c₀ = c + R/2`, `b = R/2`); `W T` the ridge weights on the sample `T` (normal equations for
penalty `λ`); `F² ≥ κ b²/(4λ)` the prediction bound; `τ` the output map (`id` or clipping), 1-Lipschitz,
`|τ a| ≤ M` for `|a| ≤ F`. -/
structure RidgeSetup (𝒳 : Type*) [MeasurableSpace 𝒳] (m N : ℕ) where
  φ : 𝒳 → Fin m → ℝ
  lam : ℝ
  c₀ : ℝ
  b : ℝ
  κ : ℝ
  F : ℝ
  M : ℝ
  τ : ℝ → ℝ
  W : (Fin N → 𝒳 × ℝ) → Fin m → ℝ
  hN : 0 < N
  hlam : 0 < lam
  hκ : 0 ≤ κ
  hb : 0 < b
  hF : 0 ≤ F
  hM : 0 ≤ M
  hFκ : κ * (b ^ 2 / (4 * lam)) ≤ F ^ 2
  hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ
  hφm : Measurable φ
  hτl : ∀ a a', |τ a - τ a'| ≤ |a - a'|
  hτM : ∀ a, |a| ≤ F → |τ a| ≤ M
  hτm : Measurable τ
  hWm : Measurable W
  hW : ∀ T, (∀ j, |(T j).2 - c₀| ≤ b) → NormalEq φ lam c₀ T (W T)

namespace RidgeSetup

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m N : ℕ} (R : RidgeSetup 𝒳 m N)

/-- Range `B = (M + b)²` of a single squared error. -/
noncomputable def B : ℝ := (R.M + R.b) ^ 2

/-- Stability term `Q = 2 (M + b) · 2 (F + b) κ / λ`. -/
noncomputable def Q : ℝ := 2 * (R.M + R.b) * (2 * (R.F + R.b) * R.κ / R.lam)

/-- The ridge learner on `N` points. -/
noncomputable def learner : (Fin N → 𝒳 × ℝ) → 𝒳 → ℝ := fun T => ridgePred R.φ R.c₀ R.τ (R.W T)

/-- The leave-one-out risk of the `N + 1` points `S` (labels in `[c₀ - b, c₀ + b]`). -/
noncomputable def looF (S : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) : ℝ :=
  looRisk R.learner (fun i => toPair (S i))

/-- Risk of the fit trained on `T` (`N` points), on a fresh point from `P`. -/
noncomputable def fitRisk (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    (T : Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) : ℝ :=
  ∫ z, ((z.2 : ℝ) - R.learner (fun j => toPair (T j)) z.1) ^ 2 ∂P

lemma B_pos : 0 < R.B := by
  have := R.hb; have := R.hM; unfold B; positivity

lemma Q_nonneg : 0 ≤ R.Q := by
  have := R.hb; have := R.hM; have := R.hF; have := R.hκ; have := R.hlam; unfold Q; positivity

private lemma pred_le (T : Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) (x : 𝒳) :
    |R.φ x ⬝ᵥ R.W (fun j => toPair (T j))| ≤ R.F :=
  ridge_pred_abs_le R.hN R.hlam R.hF R.hFκ R.hφ (R.hW _ (fun j => toPair_label_le (T j)))
    (fun j => toPair_label_le (T j)) x

lemma looF_measurable : Measurable R.looF := by
  have h := measurable_looRisk (c₀ := R.c₀) (N := N) R.hφm R.hτm R.hWm
  have h2 : Measurable fun (S : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) i =>
      toPair (S i) := measurable_pi_iff.2 fun i => measurable_toPair.comp (measurable_pi_apply i)
  exact h.comp h2

lemma looF_bound (S : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) :
    |R.looF S| ≤ R.B := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hb := fun i => looTerm_bounds (φ := R.φ) (κ := R.κ) (F := R.F) (M := R.M) R.hN R.hlam R.hb.le
    R.hF R.hM R.hFκ R.hφ R.W R.hW R.hτM (s := fun i => toPair (S i))
    (fun i => toPair_label_le (S i)) i
  unfold looF looRisk
  have h0 : 0 ≤ ∑ i, looTerm R.learner (fun i => toPair (S i)) i :=
    Finset.sum_nonneg fun i _ => (hb i).1
  have h1 : ∑ i, looTerm R.learner (fun i => toPair (S i)) i ≤ ((N : ℝ) + 1) * R.B := by
    calc ∑ i, looTerm R.learner (fun i => toPair (S i)) i ≤ ∑ _i : Fin (N + 1), R.B :=
          Finset.sum_le_sum fun i _ => (hb i).2
      _ = ((N : ℝ) + 1) * R.B := by simp
  rw [abs_of_nonneg (by positivity)]
  calc 1 / ((N : ℝ) + 1) * ∑ i, looTerm R.learner (fun i => toPair (S i)) i
      ≤ 1 / ((N : ℝ) + 1) * (((N : ℝ) + 1) * R.B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = R.B := by field_simp

/-- **Bounded differences**: replacing one of the `N + 1` points changes `LOO` by at most
`(B + Q)/(N + 1)`. -/
lemma looF_bdd_diff (S S' : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b))
    (k : Fin (N + 1)) (hk : ∀ i, i ≠ k → S i = S' i) :
    |R.looF S - R.looF S'| ≤ (R.B + R.Q) / ((N : ℝ) + 1) := by
  have := loo_bdd_diff (φ := R.φ) (lam := R.lam) (c₀ := R.c₀) (b := R.b) (κ := R.κ) (F := R.F)
    (M := R.M) R.hN R.hlam R.hκ R.hb.le R.hF R.hM R.hFκ R.hφ R.W R.hW R.hτl R.hτM
    (s := fun i => toPair (S i)) (s' := fun i => toPair (S' i))
    (fun i => toPair_label_le (S i)) (fun i => toPair_label_le (S' i)) (k := k)
    (fun i hi => by simp only [hk i hi])
  exact this

private lemma g_measurable :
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

private lemma g_bound (T : Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b))
    (z : 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) :
    |((z.2 : ℝ) - R.learner (fun j => toPair (T j)) z.1) ^ 2| ≤ R.B := by
  rw [abs_of_nonneg (sq_nonneg _)]
  exact loss_bound R.hb.le R.hM (R.hτM _ (R.pred_le T z.1)) (toPair_label_le z)

/-- **Which risk.** `E[LOO]` over `N + 1` i.i.d. points equals the expected risk of the ridge fit
on `N` i.i.d. points: `E R(fhat_N)`. -/
theorem loo_expectation_eq_risk (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] :
    ∫ S, R.looF S ∂(Measure.pi fun _ : Fin (N + 1) => P) =
      ∫ T, R.fitRisk P T ∂(Measure.pi fun _ : Fin N => P) := by
  set μ := Measure.pi fun _ : Fin (N + 1) => P with hμ
  set g : (Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) →
      𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b) → ℝ :=
    fun T z => ((z.2 : ℝ) - R.learner (fun j => toPair (T j)) z.1) ^ 2 with hg
  have hgm : Measurable (fun p : (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) ×
      (Fin N → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) => g p.2 p.1) := R.g_measurable
  have hterm : ∀ i : Fin (N + 1), ∫ S, g (fun j => S (i.succAbove j)) (S i) ∂μ =
      ∫ T, R.fitRisk P T ∂(Measure.pi fun _ : Fin N => P) := fun i =>
    loo_term_integral P g hgm (C := R.B) (fun T z => R.g_bound T z) i
  have hint : ∀ i : Fin (N + 1), Integrable (fun S => g (fun j => S (i.succAbove j)) (S i)) μ := by
    intro i
    have hm : Measurable fun S : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b) =>
        (S i, fun j => S (i.succAbove j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_iff.2 fun j => measurable_pi_apply _)
    exact Integrable.of_bound (hgm.comp hm).aestronglyMeasurable R.B
      (Filter.Eventually.of_forall fun S => by
        rw [Real.norm_eq_abs]; exact R.g_bound (fun j => S (i.succAbove j)) (S i))
  unfold looF looRisk
  rw [integral_const_mul]
  have e : ∫ S, ∑ i, looTerm R.learner (fun i => toPair (S i)) i ∂μ =
      ∑ i, ∫ S, g (fun j => S (i.succAbove j)) (S i) ∂μ :=
    integral_finsetSum _ (fun i _ => hint i)
  rw [e]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((N : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Main theorem (finite-sample, distribution-free, two-sided).** For any law `P` on
`𝒳 × [c₀ - b, c₀ + b]` and `N + 1` i.i.d. points,
`P(|LOO - E R(fhat_N)| ≥ t) ≤ 2 exp(-2 (N+1) t² / (B + Q)²)`,
`B = (M + b)²`, `Q = 2(M + b) · 2(F + b) κ / λ`. -/
theorem loo_risk_ci (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin (N + 1) => P)
        {S | t ≤ |R.looF S - ∫ T, R.fitRisk P T ∂(Measure.pi fun _ : Fin N => P)|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * ((N : ℝ) + 1) * t ^ 2 / (R.B + R.Q) ^ 2)) := by
  rw [← R.loo_expectation_eq_risk P]
  have hc : 0 ≤ (R.B + R.Q) / ((N : ℝ) + 1) :=
    div_nonneg (add_nonneg R.B_pos.le R.Q_nonneg) (by positivity)
  have h := mcdiarmid_two_sided P R.looF R.looF_measurable (fun S => R.looF_bound S) hc
    (fun S S' k hk => R.looF_bdd_diff S S' k hk) ht
  have e : -2 * t ^ 2 / ((N + 1 : ℕ) * ((R.B + R.Q) / ((N : ℝ) + 1)) ^ 2) =
      -2 * ((N : ℝ) + 1) * t ^ 2 / (R.B + R.Q) ^ 2 := by
    push_cast
    have : ((N : ℝ) + 1) ≠ 0 := by positivity
    rw [div_pow, mul_div_assoc', div_div_eq_mul_div]
    field_simp
  rw [e] at h
  exact h

/-- **Confidence interval form.** With `t = (B + Q) √(log(2/δ) / (2 (N + 1)))`,
`P(|LOO - E R(fhat_N)| ≥ t) ≤ δ`, for `0 < δ < 1`. -/
theorem loo_risk_ci_delta (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Measure.pi fun _ : Fin (N + 1) => P)
        {S | (R.B + R.Q) * Real.sqrt (Real.log (2 / δ) / (2 * ((N : ℝ) + 1))) ≤
          |R.looF S - ∫ T, R.fitRisk P T ∂(Measure.pi fun _ : Fin N => P)|} ≤
      ENNReal.ofReal δ := by
  set t := (R.B + R.Q) * Real.sqrt (Real.log (2 / δ) / (2 * ((N : ℝ) + 1))) with ht
  have hBQ : 0 < R.B + R.Q := add_pos_of_pos_of_nonneg R.B_pos R.Q_nonneg
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have h := R.loo_risk_ci P ht0
  refine h.trans (le_of_eq ?_)
  congr 1
  have hsq : t ^ 2 = (R.B + R.Q) ^ 2 * (Real.log (2 / δ) / (2 * ((N : ℝ) + 1))) := by
    rw [ht, mul_pow, Real.sq_sqrt (by positivity)]
  have hexp : -2 * ((N : ℝ) + 1) * t ^ 2 / (R.B + R.Q) ^ 2 = -Real.log (2 / δ) := by
    rw [hsq]
    have : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hexp, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

end RidgeSetup

/-! ### The ridge solution exists, is measurable, and the theorem is non-vacuous -/

section Concrete

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}

/-- Design matrix `Φ_{j a} = φ(x_j)_a`. -/
def designMat (φ : 𝒳 → Fin m → ℝ) {N : ℕ} (T : Fin N → 𝒳 × ℝ) : Matrix (Fin N) (Fin m) ℝ :=
  Matrix.of fun j a => φ (T j).1 a

/-- System matrix `Φᵀ Φ + N λ I`. -/
noncomputable def sysMat (φ : 𝒳 → Fin m → ℝ) (lam : ℝ) {N : ℕ} (T : Fin N → 𝒳 × ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (designMat φ T)ᵀ * designMat φ T + ((N : ℝ) * lam) • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- The ridge weights: `(Φᵀ Φ + N λ I)⁻¹ Φᵀ (y - c₀)`. -/
noncomputable def ridgeW (φ : 𝒳 → Fin m → ℝ) (lam c₀ : ℝ) {N : ℕ} (T : Fin N → 𝒳 × ℝ) :
    Fin m → ℝ :=
  (sysMat φ lam T)⁻¹ *ᵥ ((designMat φ T)ᵀ *ᵥ fun j => (T j).2 - c₀)

lemma ridgeW_normalEq (φ : 𝒳 → Fin m → ℝ) {lam c₀ : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 0 < N)
    (T : Fin N → 𝒳 × ℝ) : NormalEq φ lam c₀ T (ridgeW φ lam c₀ T) := by
  intro v
  set Φ := designMat φ T with hΦ
  set y' : Fin N → ℝ := fun j => (T j).2 - c₀ with hy'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : ∀ u : Fin m → ℝ, 0 ≤ u ⬝ᵥ ((Φᵀ * Φ) *ᵥ u) := by
    intro u
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hsolve := solve_exists (Φᵀ * Φ) hK (μ := (N : ℝ) * lam) (by positivity) (Φᵀ *ᵥ y')
  set w := ridgeW φ lam c₀ T with hw
  have hAw : sysMat φ lam T *ᵥ w = Φᵀ *ᵥ y' := by
    rw [hw]; exact hsolve
  have h1 : v ⬝ᵥ (sysMat φ lam T *ᵥ w) = v ⬝ᵥ (Φᵀ *ᵥ y') := by rw [hAw]
  have e1 : v ⬝ᵥ (sysMat φ lam T *ᵥ w) = (Φ *ᵥ v) ⬝ᵥ (Φ *ᵥ w) + ((N : ℝ) * lam) * (v ⬝ᵥ w) := by
    unfold sysMat
    rw [Matrix.add_mulVec, dotProduct_add, ← hΦ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have e2 : v ⬝ᵥ (Φᵀ *ᵥ y') = (Φ *ᵥ v) ⬝ᵥ y' := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [e1, e2] at h1
  have e3 : ∑ j, ((φ (T j).1 ⬝ᵥ w) - ((T j).2 - c₀)) * (φ (T j).1 ⬝ᵥ v) =
      (Φ *ᵥ v) ⬝ᵥ (Φ *ᵥ w) - (Φ *ᵥ v) ⬝ᵥ y' := by
    simp only [dotProduct, Matrix.mulVec, hΦ, designMat, hy', Matrix.of_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e3, dotProduct_comm w v]
  linarith

lemma measurable_det_of {β : Type*} [MeasurableSpace β] (M : β → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a c, Measurable fun x => M x a c) : Measurable fun x => (M x).det := by
  simp only [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => measurable_const.mul ?_
  exact Finset.measurable_prod _ fun i _ => hM _ _

lemma measurable_ridgeW (φ : 𝒳 → Fin m → ℝ) (hφ : Measurable φ) (lam c₀ : ℝ) (N : ℕ) :
    Measurable (fun T : Fin N → 𝒳 × ℝ => ridgeW φ lam c₀ T) := by
  have hΦ : ∀ j a, Measurable fun T : Fin N → 𝒳 × ℝ => designMat φ T j a := fun j a =>
    (measurable_pi_apply a).comp (hφ.comp (measurable_fst.comp (measurable_pi_apply j)))
  have hA : ∀ a c, Measurable fun T : Fin N → 𝒳 × ℝ => sysMat φ lam T a c := by
    intro a c
    simp only [sysMat, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply]
    refine (Finset.measurable_sum _ fun j _ => (hΦ j a).mul (hΦ j c)).add ?_
    by_cases h : a = c <;> simp [h]
  have hdet : Measurable fun T : Fin N → 𝒳 × ℝ => (sysMat φ lam T).det := measurable_det_of _ hA
  have hadj : ∀ a c, Measurable fun T : Fin N → 𝒳 × ℝ => (sysMat φ lam T).adjugate a c := by
    intro a c
    simp only [Matrix.adjugate_apply]
    refine measurable_det_of _ fun a' c' => ?_
    by_cases h : a' = c
    · simp [Matrix.updateRow_apply, h]
    · simp only [Matrix.updateRow_apply, h, ite_false]; exact hA _ _
  have hq : ∀ a, Measurable fun T : Fin N → 𝒳 × ℝ =>
      ((designMat φ T)ᵀ *ᵥ fun j => (T j).2 - c₀) a := by
    intro a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun j _ => (hΦ j a).mul
      ((measurable_snd.comp (measurable_pi_apply j)).sub_const _)
  refine measurable_pi_iff.2 fun a => ?_
  simp only [ridgeW, Matrix.mulVec, dotProduct, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  refine Finset.measurable_sum _ fun c _ => ?_
  refine (Measurable.mul ?_ (hadj a c)).mul (hq c)
  have : Measurable fun T : Fin N → 𝒳 × ℝ => (sysMat φ lam T).det⁻¹ := hdet.inv
  simpa [Ring.inverse_eq_inv'] using this

end Concrete

/-! ### Concrete instances: plain ridge and clipped ridge -/

section Instances

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}

/-- Plain ridge regression (`τ = id`, `M = F`, `F² ≥ κ b²/(4λ)`) on `N` points. -/
noncomputable def ridgeSetupId (φ : 𝒳 → Fin m → ℝ) (hφm : Measurable φ) {lam c₀ b κ F : ℝ}
    (N : ℕ) (hN : 0 < N) (hlam : 0 < lam) (hκ : 0 ≤ κ) (hb : 0 < b) (hF : 0 ≤ F)
    (hFκ : κ * (b ^ 2 / (4 * lam)) ≤ F ^ 2) (hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ) :
    RidgeSetup 𝒳 m N where
  φ := φ
  lam := lam
  c₀ := c₀
  b := b
  κ := κ
  F := F
  M := F
  τ := id
  W := ridgeW φ lam c₀
  hN := hN
  hlam := hlam
  hκ := hκ
  hb := hb
  hF := hF
  hM := hF
  hFκ := hFκ
  hφ := hφ
  hφm := hφm
  hτl := fun _ _ => le_rfl
  hτM := fun _ h => h
  hτm := measurable_id
  hWm := measurable_ridgeW φ hφm lam c₀ N
  hW := fun T _ => ridgeW_normalEq φ hlam hN T

/-- Ridge regression with predictions clipped to the label interval (`τ = clip`, `M = b`). -/
noncomputable def ridgeSetupClip (φ : 𝒳 → Fin m → ℝ) (hφm : Measurable φ) {lam c₀ b κ F : ℝ}
    (N : ℕ) (hN : 0 < N) (hlam : 0 < lam) (hκ : 0 ≤ κ) (hb : 0 < b) (hF : 0 ≤ F)
    (hFκ : κ * (b ^ 2 / (4 * lam)) ≤ F ^ 2) (hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ) :
    RidgeSetup 𝒳 m N where
  φ := φ
  lam := lam
  c₀ := c₀
  b := b
  κ := κ
  F := F
  M := b
  τ := fun a => max (-b) (min b a)
  W := ridgeW φ lam c₀
  hN := hN
  hlam := hlam
  hκ := hκ
  hb := hb
  hF := hF
  hM := hb.le
  hFκ := hFκ
  hφ := hφ
  hφm := hφm
  hτl := by
    intro a a'
    have h1 := le_abs_self (a - a')
    have h2 := neg_abs_le (a - a')
    rw [abs_le]
    simp only [max_def, min_def]
    split_ifs <;> constructor <;> linarith
  hτM := fun a _ => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  hτm := measurable_const.max (measurable_const.min measurable_id)
  hWm := measurable_ridgeW φ hφm lam c₀ N
  hW := fun T _ => ridgeW_normalEq φ hlam hN T

end Instances

end LOORisk

end Formal.Stats.NoiseConfounding
