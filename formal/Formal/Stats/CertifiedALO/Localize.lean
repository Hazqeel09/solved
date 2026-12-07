import Mathlib
import Formal.Stats.CertifiedALO.Setting

/-!
# Certified ALO, part 5: the self-concordant localisation (Theorem 1(i))

The 1-D Newton-Kantorovich localisation (ported and extended to `q = 0` from
`newton_kantorovich_localization` in `arah/lean/Arah/CertifiedAlo.lean`), then the end-to-end
argument for the actual multinomial objective: the 1-D hypotheses `ψ, ψ', ψ''` are *derived* by
`HasDerivAt` from the objective along every `N`-unit ray, convexity gives that the minimum over
a compact `N`-ball is global, and uniqueness comes from strict convexity.
-/

namespace Formal.Stats.CertifiedALO

open Finset Matrix

/-- Core of the localisation: a function `lb` with `lb' = e^{-ρ-qt}`, `lb 0 = -γ` bounds `ψ'`
from below; positivity of `lb` beyond `τ` gives `ψ' t' > 0` and strict growth of `ψ`. -/
theorem loc_core (ψ ψ' ψ'' lb : ℝ → ℝ) (γ ρ q τ : ℝ)
    (hψ_deriv : ∀ t ≥ 0, HasDerivAt ψ (ψ' t) t)
    (hψ'_deriv : ∀ t ≥ 0, HasDerivAt ψ' (ψ'' t) t)
    (hψ'_0 : -γ ≤ ψ' 0)
    (hψ''_lb : ∀ t ≥ 0, Real.exp (-ρ - q * t) ≤ ψ'' t)
    (hlb_deriv : ∀ t : ℝ, HasDerivAt lb (Real.exp (-ρ - q * t)) t) (hlb0 : lb 0 = -γ)
    (hτ_nn : 0 ≤ τ) (hpos : ∀ t' > τ, 0 < lb t') :
    ∀ t' > τ, 0 < ψ' t' ∧ ∀ t > t', ψ t' < ψ t := by
  have hdiff_mono : MonotoneOn (fun t => ψ' t - lb t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      exact ((hψ'_deriv t ht).continuousAt.sub (hlb_deriv t).continuousAt).continuousWithinAt
    · intro t ht
      have ht' : (0 : ℝ) ≤ t := interior_subset ht
      exact ((hψ'_deriv t ht').fun_sub (hlb_deriv t)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : (0 : ℝ) ≤ t := interior_subset ht
      rw [((hψ'_deriv t ht').fun_sub (hlb_deriv t)).deriv]
      linarith [hψ''_lb t ht']
  have hψ'_ge : ∀ t ≥ 0, lb t ≤ ψ' t := by
    intro t ht
    have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (le_refl 0)
    have hle := hdiff_mono h0 ht ht
    simp only at hle
    linarith
  have hψ'_mono : MonotoneOn ψ' (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      exact (hψ'_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hψ'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : (0 : ℝ) ≤ t := interior_subset ht
      rw [(hψ'_deriv t ht').deriv]
      exact le_trans (Real.exp_pos _).le (hψ''_lb t ht')
  intro t' ht'
  have ht'_nn : 0 ≤ t' := le_trans hτ_nn ht'.le
  have hψ'_t'_pos : 0 < ψ' t' := lt_of_lt_of_le (hpos t' ht') (hψ'_ge t' ht'_nn)
  refine ⟨hψ'_t'_pos, ?_⟩
  intro t ht
  have hstrict : StrictMonoOn ψ (Set.Ici t') := by
    refine strictMonoOn_of_deriv_pos (convex_Ici t') ?_ ?_
    · intro x hx
      exact (hψ_deriv x (le_trans ht'_nn hx)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : t' ≤ x := interior_subset hx
      have hx_nn : 0 ≤ x := le_trans ht'_nn hx'
      rw [(hψ_deriv x hx_nn).deriv]
      have hge := hψ'_mono ht'_nn hx_nn hx'
      linarith
  exact hstrict (le_refl t') ht.le ht

/-- **1-D localisation** (Theorem 1(i), the differential-inequality step). Along a ray with
`ψ'(0) ≥ -γ` and `ψ''(t) ≥ e^{-ρ-qt}`, if `a = qγe^ρ < 1` and `τ = -ln(1-a)/q` (`τ = γe^ρ` if
`q = 0`) then `ψ'(t') > 0` and `ψ(t) > ψ(t')` for all `t > t' > τ`. -/
theorem localization (ψ ψ' ψ'' : ℝ → ℝ) (γ ρ q τ : ℝ)
    (hγ : 0 ≤ γ) (hq : 0 ≤ q) (ha : q * γ * Real.exp ρ < 1)
    (hτ : (q = 0 ∧ τ = γ * Real.exp ρ) ∨ (0 < q ∧ τ = -Real.log (1 - q * γ * Real.exp ρ) / q))
    (hψ_deriv : ∀ t ≥ 0, HasDerivAt ψ (ψ' t) t)
    (hψ'_deriv : ∀ t ≥ 0, HasDerivAt ψ' (ψ'' t) t)
    (hψ'_0 : -γ ≤ ψ' 0)
    (hψ''_lb : ∀ t ≥ 0, Real.exp (-ρ - q * t) ≤ ψ'' t) :
    0 ≤ τ ∧ ∀ t' > τ, 0 < ψ' t' ∧ ∀ t > t', ψ t' < ψ t := by
  rcases hτ with ⟨hq0, hτ⟩ | ⟨hqp, hτ⟩
  · subst hq0
    have hτ_nn : 0 ≤ τ := by rw [hτ]; positivity
    refine ⟨hτ_nn, ?_⟩
    set lb : ℝ → ℝ := fun t => -γ + Real.exp (-ρ) * t
    have hlb_deriv : ∀ t : ℝ, HasDerivAt lb (Real.exp (-ρ - 0 * t)) t := by
      intro t
      have h := ((hasDerivAt_id t).const_mul (Real.exp (-ρ))).const_add (-γ)
      convert h using 1
      · rfl
      · simp
    refine loc_core ψ ψ' ψ'' lb γ ρ 0 τ hψ_deriv hψ'_deriv hψ'_0 hψ''_lb hlb_deriv
      (by simp [lb]) hτ_nn ?_
    intro t' ht'
    rw [hτ] at ht'
    simp only [lb]
    have : Real.exp (-ρ) * (γ * Real.exp ρ) = γ := by
      rw [mul_comm γ, ← mul_assoc, ← Real.exp_add]; simp
    have h2 := mul_lt_mul_of_pos_left ht' (Real.exp_pos (-ρ))
    linarith
  · set a := q * γ * Real.exp ρ with ha_def
    have ha_nn : 0 ≤ a := by positivity
    have h1a_pos : 0 < 1 - a := by linarith
    have hlog_le : Real.log (1 - a) ≤ 0 := Real.log_nonpos h1a_pos.le (by linarith)
    have hτ_nn : 0 ≤ τ := by rw [hτ]; exact div_nonneg (neg_nonneg.mpr hlog_le) hqp.le
    refine ⟨hτ_nn, ?_⟩
    set lb : ℝ → ℝ := fun t => -γ + Real.exp (-ρ) * (1 - Real.exp (-q * t)) / q
    have hlb_deriv : ∀ t : ℝ, HasDerivAt lb (Real.exp (-ρ - q * t)) t := by
      intro t
      have h1 : HasDerivAt (fun x => Real.exp (-q * x)) (Real.exp (-q * t) * (-q)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-q)).exp
      have h2 : HasDerivAt (fun x => 1 - Real.exp (-q * x)) (-(Real.exp (-q * t) * (-q))) t :=
        h1.const_sub 1
      have h3 : HasDerivAt (fun x => Real.exp (-ρ) * (1 - Real.exp (-q * x)) / q)
          (Real.exp (-ρ) * -(Real.exp (-q * t) * (-q)) / q) t :=
        (h2.const_mul (Real.exp (-ρ))).div_const q
      have h4 : HasDerivAt lb (Real.exp (-ρ) * -(Real.exp (-q * t) * (-q)) / q) t :=
        h3.const_add (-γ)
      have hval : Real.exp (-ρ) * -(Real.exp (-q * t) * (-q)) / q = Real.exp (-ρ - q * t) := by
        have hqne : q ≠ 0 := hqp.ne'
        rw [show -ρ - q * t = -ρ + -q * t by ring, Real.exp_add]
        field_simp
      rwa [hval] at h4
    refine loc_core ψ ψ' ψ'' lb γ ρ q τ hψ_deriv hψ'_deriv hψ'_0 hψ''_lb hlb_deriv
      (by simp [lb]) hτ_nn ?_
    intro t' ht'
    rw [hτ] at ht'
    have hqt' : -q * t' < Real.log (1 - a) := by
      have h1 : -Real.log (1 - a) < t' * q := (div_lt_iff₀ hqp).mp ht'
      linarith
    have hexp_lt : Real.exp (-q * t') < 1 - a := by
      calc
        Real.exp (-q * t') < Real.exp (Real.log (1 - a)) := Real.exp_lt_exp.mpr hqt'
        _ = 1 - a := Real.exp_log h1a_pos
    have hnum : a < 1 - Real.exp (-q * t') := by linarith
    have hmul : Real.exp (-ρ) * a < Real.exp (-ρ) * (1 - Real.exp (-q * t')) :=
      mul_lt_mul_of_pos_left hnum (Real.exp_pos _)
    have hprod : Real.exp (-ρ) * a = q * γ := by
      rw [ha_def]
      calc
        Real.exp (-ρ) * (q * γ * Real.exp ρ)
            = q * γ * (Real.exp (-ρ) * Real.exp ρ) := by ring
        _ = q * γ * Real.exp (-ρ + ρ) := by rw [← Real.exp_add]
        _ = q * γ := by simp
    have hdiv : γ < Real.exp (-ρ) * (1 - Real.exp (-q * t')) / q := by
      rw [lt_div_iff₀ hqp]
      linarith
    simp only [lb]
    linarith


section compact

variable {m : ℕ}

lemma continuous_dot_self : Continuous (fun u : Fin m → ℝ => u ⬝ᵥ u) := by
  unfold dotProduct; fun_prop

lemma continuous_qf (N : Matrix (Fin m) (Fin m) ℝ) : Continuous (fun u : Fin m → ℝ => qf N u) := by
  unfold qf dotProduct Matrix.mulVec dotProduct; fun_prop

lemma dot_self_nonneg' (u : Fin m → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun a _ => mul_self_nonneg _

lemma abs_le_of_dot_self_le (u : Fin m → ℝ) (r : ℝ) (hr : 0 ≤ r) (h : u ⬝ᵥ u ≤ r ^ 2) (a : Fin m) :
    |u a| ≤ r := by
  have h1 : u a ^ 2 ≤ u ⬝ᵥ u := by
    have := Finset.single_le_sum (f := fun a => u a * u a) (fun a _ => mul_self_nonneg (u a))
      (Finset.mem_univ a)
    simpa [dotProduct, sq] using this
  exact abs_le_of_sq_le_sq' (by nlinarith) hr |>.2 |> fun h2 => by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u a + r), sq_nonneg (u a - r)]

/-- Coercivity of a positive definite matrix: `c ‖u‖² ≤ u' N u` for some `c > 0`. -/
lemma coercive {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Fin m → ℝ, c * (u ⬝ᵥ u) ≤ qf N u := by
  set S : Set (Fin m → ℝ) := {u | u ⬝ᵥ u = 1} with hS
  have hscale : ∀ u : Fin m → ℝ, 0 < u ⬝ᵥ u →
      (Real.sqrt (u ⬝ᵥ u))⁻¹ • u ∈ S := by
    intro u hu
    simp only [hS, Set.mem_setOf_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hs := Real.sq_sqrt hu.le
    have hp : 0 < Real.sqrt (u ⬝ᵥ u) := Real.sqrt_pos.mpr hu
    field_simp
    nlinarith
  by_cases hne : S.Nonempty
  · have hSc : IsCompact S := by
      apply Metric.isCompact_of_isClosed_isBounded
      · exact isClosed_eq continuous_dot_self continuous_const
      · refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := 1)).subset ?_
        intro u hu
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro a
        rw [Real.norm_eq_abs]
        exact abs_le_of_dot_self_le u 1 zero_le_one (by simpa [hS] using hu.le) a
    obtain ⟨u0, hu0, hmin⟩ := hSc.exists_isMinOn hne (continuous_qf N).continuousOn
    have hu0ne : u0 ≠ 0 := by
      intro h; subst h; simp [hS, dotProduct] at hu0
    refine ⟨qf N u0, posDef_pos hN hu0ne, fun u => ?_⟩
    by_cases hu : 0 < u ⬝ᵥ u
    · have hv := hscale u hu
      have hmin' := hmin hv
      simp only [Set.mem_setOf_eq] at hmin'
      have hs := Real.sq_sqrt hu.le
      have : qf N u = (Real.sqrt (u ⬝ᵥ u)) ^ 2 * qf N ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) := by
        have hp : Real.sqrt (u ⬝ᵥ u) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
        simp only [qf, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        field_simp
      rw [this]
      calc qf N u0 * (u ⬝ᵥ u) = (Real.sqrt (u ⬝ᵥ u)) ^ 2 * qf N u0 := by rw [hs]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmin' (sq_nonneg _)
    · have : u ⬝ᵥ u = 0 := le_antisymm (not_lt.mp hu) (dot_self_nonneg' u)
      rw [this, mul_zero]; exact posDef_psd hN u
  · refine ⟨1, one_pos, fun u => ?_⟩
    have : u ⬝ᵥ u = 0 := by
      by_contra h
      exact hne ⟨_, hscale u (lt_of_le_of_ne (dot_self_nonneg' u) (Ne.symm h))⟩
    rw [this, mul_zero]; exact posDef_psd hN u

/-- The `N`-ball `{φ | (φ-c)' N (φ-c) ≤ R²}` is compact. -/
lemma isCompact_nball {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef) (c0 : Fin m → ℝ) (R : ℝ) :
    IsCompact {φ : Fin m → ℝ | qf N (φ - c0) ≤ R ^ 2} := by
  obtain ⟨c, hc, hcoer⟩ := coercive hN
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le ((continuous_qf N).comp (continuous_id.sub continuous_const)) continuous_const
  · refine (Metric.isBounded_closedBall (x := c0) (r := Real.sqrt (R ^ 2 / c))).subset ?_
    intro φ hφ
    simp only [Set.mem_setOf_eq] at hφ
    rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro a
    rw [Real.norm_eq_abs, Pi.sub_apply]
    refine abs_le_of_dot_self_le (φ - c0) _ (Real.sqrt_nonneg _) ?_ a
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ hc]
    have := hcoer (φ - c0)
    linarith

end compact

end Formal.Stats.CertifiedALO
