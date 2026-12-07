import Mathlib

/-!
# A sphere-sector packing bound for the kissing number in dimension 3

Disjoint open sectors of half-angle `30°` (inside the unit ball) are attached to the vectors of a
kissing set in `ℝ³`; comparing volumes gives `|S| ≤ 14`.  The sector volume
`π (2 - √3) / 3` is computed by Fubini slicing.
-/

open MeasureTheory Metric Module InnerProductGeometry

namespace Formal.Geometry.Kissing
namespace KissingSector

section Disjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open sector of half-angle `30°` around `u` inside the unit ball. -/
def sector (u : E) : Set E := {y | ‖y‖ < 1 ∧ (√3 / 2) * ‖y‖ < inner ℝ y u}

theorem angle_lt_of_inner {u y : E} (hu : ‖u‖ = 1) (hy : 0 < ‖y‖)
    (h : (√3 / 2) * ‖y‖ < inner ℝ y u) : angle u y < Real.pi / 6 := by
  by_contra hge
  push Not at hge
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (angle_le_pi u y) hge
  rw [cos_angle, hu, one_mul, Real.cos_pi_div_six, real_inner_comm] at hcos
  rw [div_le_iff₀ hy] at hcos
  linarith

theorem inner_gt_half {u v y : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hy : 0 < ‖y‖)
    (h1 : (√3 / 2) * ‖y‖ < inner ℝ y u) (h2 : (√3 / 2) * ‖y‖ < inner ℝ y v) :
    1 / 2 < inner ℝ u v := by
  have a1 := angle_lt_of_inner hu hy h1
  have a2 := angle_lt_of_inner hv hy h2
  have a3 : angle u v < Real.pi / 3 := by
    have := angle_le_angle_add_angle u y v
    rw [angle_comm y v] at this
    linarith
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg u v) (by linarith [Real.pi_pos]) a3
  rw [cos_angle, hu, hv, mul_one, div_one] at hcos
  rw [Real.cos_pi_div_three] at hcos
  exact hcos

theorem sector_disjoint {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : 1 ≤ ‖u - v‖) :
    Disjoint (sector u) (sector v) := by
  rw [Set.disjoint_left]
  intro y hyu hyv
  obtain ⟨-, h1⟩ := hyu
  obtain ⟨-, h2⟩ := hyv
  have hy : 0 < ‖y‖ := by
    rcases (norm_nonneg y).lt_or_eq with h | h
    · exact h
    · have : y = 0 := norm_eq_zero.1 h.symm
      subst this
      simp at h1
  have hin := inner_gt_half hu hv hy h1 h2
  have : ‖u - v‖ ^ 2 = 2 - 2 * inner ℝ u v := by
    rw [norm_sub_sq_real, hu, hv]; ring
  nlinarith [norm_nonneg (u - v)]

theorem sector_subset_ball (u : E) : sector u ⊆ ball (0 : E) 1 := by
  intro y hy
  simpa using hy.1

end Disjoint

section Volume

theorem vol_disc (r : ℝ) (hr : 0 < r) :
    volume {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 < r} = ENNReal.ofReal (r * Real.pi) := by
  have hset : {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 < r} =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (√r) := by
    ext w
    simp only [Set.mem_preimage, mem_ball_zero_iff]
    rw [Real.lt_sqrt (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  rw [hset, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    measurableSet_ball.nullMeasurableSet, EuclideanSpace.volume_ball_fin_two]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hr.le,
    ← ENNReal.ofReal_mul hr.le]

/-- The squared radius of the slice of the sector at height `z`. -/
noncomputable def mrad (z : ℝ) : ℝ := min (z ^ 2 / 3) (1 - z ^ 2)

theorem continuous_mrad : Continuous mrad := by unfold mrad; fun_prop

theorem integral_mrad :
    ∫ x in (0 : ℝ)..1, mrad x * Real.pi = Real.pi * (2 - √3) / 3 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hc0 : (0 : ℝ) ≤ √3 / 2 := by positivity
  have hc1 : √3 / 2 ≤ 1 := by nlinarith
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => mrad x * Real.pi) MeasureTheory.volume a b :=
    fun a b => (continuous_mrad.mul continuous_const).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (√3 / 2)) (hint (√3 / 2) 1)]
  have e1 : ∫ x in (0 : ℝ)..(√3 / 2), mrad x * Real.pi =
      ∫ x in (0 : ℝ)..(√3 / 2), (x ^ 2 / 3) * Real.pi := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hc0] at hx
    obtain ⟨hx0, hx1⟩ := hx
    have : x ^ 2 ≤ 3 / 4 := by nlinarith
    simp only [mrad]
    rw [min_eq_left (by linarith)]
  have e2 : ∫ x in (√3 / 2)..1, mrad x * Real.pi =
      ∫ x in (√3 / 2)..1, (1 - x ^ 2) * Real.pi := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hc1] at hx
    obtain ⟨hx0, hx1⟩ := hx
    have : 3 / 4 ≤ x ^ 2 := by nlinarith
    simp only [mrad]
    rw [min_eq_right (by linarith)]
  rw [e1, e2]
  simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    intervalIntegral.integral_sub, integral_pow, intervalIntegral.integral_sub,
    intervalIntegrable_const, intervalIntegral.intervalIntegrable_pow]
  have hc3 : (√3 / 2) ^ 3 = (√3 / 2) * (3 / 4) := by nlinarith
  norm_num
  rw [hc3]
  nlinarith

/-- The part of the sector in coordinates `(height, horizontal)`. -/
def Bset : Set (ℝ × (Fin 2 → ℝ)) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ p.2 0 ^ 2 + p.2 1 ^ 2 < mrad p.1}

theorem measurableSet_Bset : MeasurableSet Bset := by
  have hm : Measurable mrad := continuous_mrad.measurable
  unfold Bset
  refine (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt ?_ (hm.comp measurable_fst)))
  fun_prop

theorem vol_Bset :
    ENNReal.ofReal (Real.pi * (2 - √3) / 3) ≤ volume Bset := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_Bset]
  have hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < mrad x := by
    intro x hx
    unfold mrad
    apply lt_min
    · have := hx.1; positivity
    · nlinarith [hx.1, hx.2]
  calc ENNReal.ofReal (Real.pi * (2 - √3) / 3)
      = ENNReal.ofReal (∫ x in Set.Ioo (0 : ℝ) 1, mrad x * Real.pi) := by
        rw [← integral_mrad, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo]
    _ = ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (mrad x * Real.pi) := by
        apply ofReal_integral_eq_lintegral_ofReal
        · exact (continuous_mrad.mul continuous_const).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact (mul_pos (hpos x hx) Real.pi_pos).le
    _ = ∫⁻ x in Set.Ioo (0 : ℝ) 1, volume (Prod.mk x ⁻¹' Bset) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro x hx
        have : Prod.mk x ⁻¹' Bset = {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 < mrad x} := by
          ext w; simp [Bset, hx.1, hx.2]
        show ENNReal.ofReal (mrad x * Real.pi) = volume (Prod.mk x ⁻¹' Bset)
        rw [this, vol_disc _ (hpos x hx)]
    _ ≤ ∫⁻ x, volume (Prod.mk x ⁻¹' Bset) := setLIntegral_le_lintegral _ _

/-- The `z`-axis unit vector. -/
noncomputable def e3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

theorem vol_sector_e3 :
    ENNReal.ofReal (Real.pi * (2 - √3) / 3) ≤ volume (sector e3) := by
  let Φ : EuclideanSpace ℝ (Fin 3) → ℝ × (Fin 2 → ℝ) :=
    fun y => (y 2, fun j : Fin 2 => y ((2 : Fin 3).succAbove j))
  have hΦ : MeasurePreserving Φ volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
      (PiLp.volume_preserving_ofLp (Fin 3))
  have hsub : Φ ⁻¹' Bset ⊆ sector e3 := by
    intro y hy
    obtain ⟨h0, h1, h2⟩ := hy
    have f0 : (2 : Fin 3).succAbove 0 = 0 := by decide
    have f1 : (2 : Fin 3).succAbove 1 = 1 := by decide
    simp only [Φ, f0, f1] at h0 h1 h2
    have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    have hm1 : mrad (y 2) ≤ 1 - y 2 ^ 2 := min_le_right _ _
    have hm2 : mrad (y 2) ≤ y 2 ^ 2 / 3 := min_le_left _ _
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hin : inner ℝ y e3 = y 2 := by
      simp only [e3, EuclideanSpace.inner_single_right]; simp
    refine ⟨?_, ?_⟩
    · nlinarith [norm_nonneg y]
    · rw [hin]
      have hz : 0 < y 2 := h0
      have : ((√3 / 2) * ‖y‖) ^ 2 < y 2 ^ 2 := by
        have : ((√3 / 2) * ‖y‖) ^ 2 = 3 / 4 * ‖y‖ ^ 2 := by nlinarith
        rw [this, hn]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hz.le this
  calc ENNReal.ofReal (Real.pi * (2 - √3) / 3) ≤ volume Bset := vol_Bset
    _ = volume (Φ ⁻¹' Bset) := (hΦ.measure_preimage measurableSet_Bset.nullMeasurableSet).symm
    _ ≤ volume (sector e3) := measure_mono hsub

theorem isOpen_sector (u : EuclideanSpace ℝ (Fin 3)) : IsOpen (sector u) :=
  show IsOpen ({y : EuclideanSpace ℝ (Fin 3) | ‖y‖ < 1} ∩
      {y | (√3 / 2) * ‖y‖ < inner ℝ y u}) from
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_const.mul continuous_norm) (continuous_id.inner continuous_const))

theorem vol_sector_eq {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    volume (sector u) = volume (sector e3) := by
  have he : ‖e3‖ = 1 := by simp [e3]
  let ρ := (Submodule.orthogonal (ℝ ∙ (e3 - u))).reflection
  have hρ : ρ e3 = u := Submodule.reflection_sub (he.trans hu.symm)
  have hpre : ρ ⁻¹' sector u = sector e3 := by
    ext y
    simp only [sector, Set.mem_preimage, Set.mem_ofPred_eq, LinearIsometryEquiv.norm_map]
    have : inner ℝ (ρ y) u = inner ℝ y e3 := by
      conv_lhs => rw [← hρ]
      exact LinearIsometryEquiv.inner_map_map ρ y e3
    rw [this]
  rw [← hpre]
  exact (ρ.measurePreserving.measure_preimage (isOpen_sector u).measurableSet.nullMeasurableSet).symm

/-- **Sector packing bound.** A finite set of unit vectors in `ℝ³` with pairwise distances at
least `1` has at most `14` elements. -/
theorem card_le_fourteen (S : Finset (EuclideanSpace ℝ (Fin 3))) (h1 : ∀ u ∈ S, ‖u‖ = 1)
    (h2 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) : S.card ≤ 14 := by
  have hdisj : Set.PairwiseDisjoint (↑S : Set (EuclideanSpace ℝ (Fin 3))) (fun u => sector u) := by
    intro u hu v hv huv
    exact sector_disjoint (h1 u hu) (h1 v hv) (h2 u hu v hv huv)
  have hsub : (⋃ u ∈ S, sector u) ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Set.iUnion₂_subset fun u _ => sector_subset_ball u
  have hvol := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisj (fun u _ => (isOpen_sector u).measurableSet)] at hvol
  have hterm : ∀ u ∈ S, ENNReal.ofReal (Real.pi * (2 - √3) / 3) ≤ volume (sector u) := by
    intro u hu
    rw [vol_sector_eq (h1 u hu)]; exact vol_sector_e3
  have hlow : (S.card : ENNReal) * ENNReal.ofReal (Real.pi * (2 - √3) / 3) ≤
      ∑ u ∈ S, volume (sector u) := by
    calc (S.card : ENNReal) * ENNReal.ofReal (Real.pi * (2 - √3) / 3)
        = ∑ _u ∈ S, ENNReal.ofReal (Real.pi * (2 - √3) / 3) := by simp
      _ ≤ _ := Finset.sum_le_sum hterm
  have hball : volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = ENNReal.ofReal (Real.pi * 4 / 3) := by
    simp
  have key := hlow.trans (hvol.trans_eq hball)
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h3lt : √3 < 26 / 15 := by nlinarith
  have hs : 0 ≤ Real.pi * (2 - √3) / 3 := by
    have : √3 ≤ 2 := by nlinarith
    have := Real.pi_pos
    positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  by_contra hcon
  push Not at hcon
  have hN : (15 : ℝ) ≤ S.card := by exact_mod_cast hcon
  have hpi := Real.pi_pos
  nlinarith

end Volume

end KissingSector
end Formal.Geometry.Kissing
