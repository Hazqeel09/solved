import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Morrison tight-binding kinetics, pulse-plus-washout occupancy, toy delayed suppression, dosing

Contents (see `results/kinetics-residence-barriers/PROOF.md`):
1. `morrison_resolution`, `morrison_root_unique`: the quadratic-formula root solves
   `(E - x)(I - x) = K x` in `[0, min(E, I)]`, is the only solution with `x ≤ I`, `x = E/2` iff
   `I = K + E/2`, and the `IC₅₀` ratio is compressed.
2. `residence_auo_law`, `totalAUO_eq_integral`, `pulseOcc_ode`: closed form of the area under
   occupancy for a pulse plus washout, shown to be the integral of the explicit solution of the
   one-site ODE; sandwich bounds; opposite monotonicity of peak and total area in `k_off`.
3. `delayed_growth_suppression`: toy exponential model with a reduced growth rate from time `t₀`.
   No claim about any real system.
4. `dosing_window_ceiling`: steady-state peak/trough for repeated first-order decay and the
   interval ceiling for a concentration window.
5. `infusion_dominance`: Jensen gap of the Langmuir isotherm.
-/

namespace Formal.Biophysics.KineticsResidence

open Real
open scoped BigOperators

/-! ## Section 1: Morrison Tight-Binding Quadratic Root & Resolution Wall -/

/-- Physical Morrison tight-binding complex concentration solving `(E - x)(I - x) = K x`. -/
noncomputable def morrisonComplex (E I K : ℝ) : ℝ :=
  (E + I + K - √((E + I + K) ^ 2 - 4 * E * I)) / 2

lemma morrison_disc_pos (E I K : ℝ) (hE : 0 < E) (hI : 0 ≤ I) (hK : 0 < K) :
    0 < (E + I + K) ^ 2 - 4 * E * I := by
  have h1 : (E + I + K) ^ 2 - 4 * E * I = (E - I) ^ 2 + 2 * K * (E + I) + K ^ 2 := by ring
  rw [h1]
  nlinarith [sq_nonneg (E - I), mul_pos hK hE, mul_nonneg (le_of_lt hK) hI, sq_pos_of_pos hK]

/-- Exact Morrison tight-binding root, `IC₅₀ = K_i + E_T / 2`, and resolution-collapse wall. -/
theorem morrison_resolution (E K₁ K₂ : ℝ) (hE : 0 < E) (hK₁ : 0 < K₁) :
    -- (1) For any I ≥ 0, morrisonComplex solves mass action in [0, min(E, I)]
    (∀ I ≥ 0, let x := morrisonComplex E I K₁
      0 ≤ x ∧ x < E ∧ x ≤ I ∧ (E - x) * (I - x) = K₁ * x) ∧
    -- (2) Exact IC₅₀ identity: x = E / 2 iff I = K₁ + E / 2
    (∀ I ≥ 0, morrisonComplex E I K₁ = E / 2 ↔ I = K₁ + E / 2) ∧
    -- (3) Exact relative tight-binding bias: ((K₁ + E/2) - K₁) / K₁ = E / (2 K₁)
    (((K₁ + E / 2) - K₁) / K₁ = E / (2 * K₁)) ∧
    -- (4) Tight-binding resolution collapse wall for any K₁ < K₂
    (K₁ < K₂ →
      (K₂ + E / 2) / (K₁ + E / 2) < K₂ / K₁ ∧
      (K₂ + E / 2) / (K₁ + E / 2) < 1 + 2 * (K₂ - K₁) / E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I hI
    set S := E + I + K₁ with hS_def
    set D := S ^ 2 - 4 * E * I with hD_def
    have hD_pos : 0 < D := morrison_disc_pos E I K₁ hE hI hK₁
    have hsqD : √D ^ 2 = D := sq_sqrt (le_of_lt hD_pos)
    have hS_pos : 0 < S := by linarith
    have hsq_le_S : √D ≤ S := by
      have hle : D ≤ S ^ 2 := by rw [hD_def]; nlinarith [mul_nonneg (le_of_lt hE) hI]
      nlinarith [hsqD, hS_pos, sqrt_nonneg D]
    set x := (S - √D) / 2 with hx_def
    have hx_eq : morrisonComplex E I K₁ = x := rfl
    rw [hx_eq]
    have hx_nn : 0 ≤ x := by rw [hx_def]; linarith
    have hx_quad : (E - x) * (I - x) = K₁ * x := by
      rw [hx_def]
      nlinarith [hsqD, hD_def, hS_def]
    have hx_lt_E : x < E := by
      have h1 : S - 2 * E < √D := by
        by_cases hneg : S - 2 * E ≤ 0
        · linarith [sqrt_pos.mpr hD_pos]
        · push Not at hneg
          have hsq : (S - 2 * E) ^ 2 < D := by
            rw [hD_def, hS_def]
            nlinarith [mul_pos hE hK₁]
          nlinarith [hsqD, sqrt_pos.mpr hD_pos]
      rw [hx_def]; linarith
    have hx_le_I : x ≤ I := by
      have h1 : S - 2 * I ≤ √D := by
        by_cases hneg : S - 2 * I ≤ 0
        · linarith [sqrt_nonneg D]
        · push Not at hneg
          have hsq : (S - 2 * I) ^ 2 ≤ D := by
            rw [hD_def, hS_def]
            nlinarith [mul_nonneg hI (le_of_lt hK₁)]
          nlinarith [hsqD, sqrt_nonneg D]
      rw [hx_def]; linarith
    exact ⟨hx_nn, hx_lt_E, hx_le_I, hx_quad⟩
  · intro I hI
    constructor
    · intro hhalf
      have hmass : (E - morrisonComplex E I K₁) * (I - morrisonComplex E I K₁) =
          K₁ * morrisonComplex E I K₁ := by
        set S := E + I + K₁ with hS_def
        set D := S ^ 2 - 4 * E * I with hD_def
        have hD_pos : 0 < D := morrison_disc_pos E I K₁ hE hI hK₁
        have hsqD : √D ^ 2 = D := sq_sqrt (le_of_lt hD_pos)
        unfold morrisonComplex
        nlinarith [hsqD, hD_def, hS_def]
      rw [hhalf] at hmass
      nlinarith [hE]
    · intro hI_eq
      subst hI_eq
      unfold morrisonComplex
      have hdisc : (E + (K₁ + E / 2) + K₁) ^ 2 - 4 * E * (K₁ + E / 2) = (E / 2 + 2 * K₁) ^ 2 := by
        ring
      rw [hdisc, sqrt_sq (by linarith)]
      ring
  · field_simp [ne_of_gt hK₁]
    ring
  · intro hlt
    have hden1 : 0 < K₁ + E / 2 := by positivity
    constructor
    · rw [div_lt_div_iff₀ hden1 hK₁]
      nlinarith
    · have hrew : 1 + 2 * (K₂ - K₁) / E = (E / 2 + K₂ - K₁) / (E / 2) := by
        field_simp [ne_of_gt hE]
        ring
      rw [hrew, div_lt_div_iff₀ hden1 (by positivity)]
      nlinarith

/-! ## Section 2: Area under occupancy for a pulse plus washout -/

/-- End-of-pulse fractional occupancy under square pulse `[0, T]` at fixed `K_d` and off-rate `k_off`. -/
noncomputable def pulsePeakOcc (L Kd koff T : ℝ) : ℝ :=
  (L / (L + Kd)) * (1 - exp (-koff * (1 + L / Kd) * T))

/-- Exact total Area-Under-Occupancy (pulse `[0, T]` plus post-washout `[T, ∞)`). -/
noncomputable def totalAUO (L Kd koff T : ℝ) : ℝ :=
  let θ := L / (L + Kd)
  let kobs := koff * (1 + L / Kd)
  θ * (T - (1 - exp (-kobs * T)) / kobs) + (θ * (1 - exp (-kobs * T))) / koff

lemma exp_neg_sub_bound (u : ℝ) (hu : 0 < u) : 1 - exp (-u) < u := by
  have h1 : 1 + (-u) < exp (-u) := by
    have := add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hu))
    linarith
  linarith

lemma one_sub_exp_div_strict_anti (u₁ u₂ : ℝ) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hlt : u₁ < u₂) :
    (1 - exp (-u₂)) / u₂ < (1 - exp (-u₁)) / u₁ := by
  rw [div_lt_div_iff₀ hu₂ hu₁]
  set lam := u₁ / u₂ with hlam_def
  have hlam_pos : 0 < lam := div_pos hu₁ hu₂
  have hlam_lt1 : lam < 1 := (div_lt_one hu₂).mpr hlt
  have h1lam_pos : 0 < 1 - lam := by linarith
  have he1 : 1 + u₁ < exp u₁ := by
    have := add_one_lt_exp (ne_of_gt hu₁)
    linarith
  have he2 : 1 - (u₂ - u₁) < exp (-(u₂ - u₁)) := by
    have hne : -(u₂ - u₁) ≠ 0 := neg_ne_zero.mpr (ne_of_gt (by linarith))
    have := add_one_lt_exp hne
    linarith
  have hcomb : 1 < (1 - lam) * exp u₁ + lam * exp (-(u₂ - u₁)) := by
    have hlin : (1 - lam) * (1 + u₁) + lam * (1 - (u₂ - u₁)) = 1 := by
      rw [hlam_def]
      field_simp [ne_of_gt hu₂]
      ring
    have hm1 := mul_lt_mul_of_pos_left he1 h1lam_pos
    have hm2 := mul_lt_mul_of_pos_left he2 hlam_pos
    linarith
  have hconv : exp (-u₁) < (1 - lam) + lam * exp (-u₂) := by
    have hmul := mul_lt_mul_of_pos_right hcomb (exp_pos (-u₁))
    have hex1 : exp u₁ * exp (-u₁) = 1 := by rw [← exp_add]; simp
    have hex2 : exp (-(u₂ - u₁)) * exp (-u₁) = exp (-u₂) := by
      rw [← exp_add]; congr 1; ring
    have hrhs : ((1 - lam) * exp u₁ + lam * exp (-(u₂ - u₁))) * exp (-u₁) =
        (1 - lam) + lam * exp (-u₂) := by
      calc ((1 - lam) * exp u₁ + lam * exp (-(u₂ - u₁))) * exp (-u₁)
          = (1 - lam) * (exp u₁ * exp (-u₁)) + lam * (exp (-(u₂ - u₁)) * exp (-u₁)) := by ring
        _ = (1 - lam) * 1 + lam * exp (-u₂) := by rw [hex1, hex2]
        _ = (1 - lam) + lam * exp (-u₂) := by ring
    linarith
  have hmul2 := mul_lt_mul_of_pos_left hconv hu₂
  have hrew : u₂ * (1 - lam + lam * exp (-u₂)) = u₂ - u₁ + u₁ * exp (-u₂) := by
    rw [hlam_def]
    field_simp [ne_of_gt hu₂]
  linarith [hmul2, hrew]

/-- Closed form of the area under occupancy for a pulse of length `T > 0` plus washout, the
strict bounds `θ_eq T < AUO < (L / K_d) T`, and opposite monotonicity in `k_off` at fixed `K_d`. -/
theorem residence_auo_law (L Kd T : ℝ)
    (hL : 0 < L) (hKd : 0 < Kd) (hT : 0 < T) :
    let θ := L / (L + Kd)
    -- (1) Closed form of the total AUO for every k_off > 0
    (∀ koff > 0, totalAUO L Kd koff T =
      θ * T + θ ^ 2 * (1 - exp (-koff * (1 + L / Kd) * T)) / koff) ∧
    -- (2) Two-sided bounds: θ_eq T < AUO_total < (L / K_d) T (needs T > 0)
    (∀ koff > 0, θ * T < totalAUO L Kd koff T ∧ totalAUO L Kd koff T < (L / Kd) * T) ∧
    -- (3) Exact onset-vs-persistence trade-off at fixed K_d:
    --     slower k_off (k₁ < k₂) STRICTLY lowers peak occupancy during pulse [0, T],
    --     yet STRICTLY increases total integrated occupancy (pulse + washout)
    (∀ k₁ k₂ : ℝ, 0 < k₁ → k₁ < k₂ →
      pulsePeakOcc L Kd k₁ T < pulsePeakOcc L Kd k₂ T ∧
      totalAUO L Kd k₂ T < totalAUO L Kd k₁ T) := by
  intro θ
  have hL_Kd : 0 < L + Kd := by positivity
  have hθ_pos : 0 < θ := div_pos hL hL_Kd
  have hθ_lt1 : θ < 1 := (div_lt_one hL_Kd).mpr (by linarith)
  have h1_sub_θ : 1 - θ = Kd / (L + Kd) := by
    unfold θ
    field_simp [ne_of_gt hL_Kd]
    ring
  have hfactor : 1 + L / Kd = (1 - θ)⁻¹ := by
    rw [h1_sub_θ]
    field_simp [ne_of_gt hKd, ne_of_gt hL_Kd]
    ring
  have hfac_pos : 0 < 1 + L / Kd := by positivity
  have hcons : ∀ koff > 0, totalAUO L Kd koff T =
      θ * T + θ ^ 2 * (1 - exp (-koff * (1 + L / Kd) * T)) / koff := by
    intro koff hkoff
    unfold totalAUO
    dsimp only
    have hkobs_pos : 0 < koff * (1 + L / Kd) := mul_pos hkoff hfac_pos
    have hdiff : 1 / koff - 1 / (koff * (1 + L / Kd)) = θ / koff := by
      unfold θ
      field_simp [ne_of_gt hkoff, ne_of_gt hKd, ne_of_gt hL_Kd]
      ring
    have h1 : θ * (T - (1 - exp (-(koff * (1 + L / Kd)) * T)) / (koff * (1 + L / Kd))) +
        θ * (1 - exp (-(koff * (1 + L / Kd)) * T)) / koff =
        θ * T + θ * (1 - exp (-koff * (1 + L / Kd) * T)) *
          (1 / koff - 1 / (koff * (1 + L / Kd))) := by
      have hneg : -(koff * (1 + L / Kd)) * T = -koff * (1 + L / Kd) * T := by ring
      rw [hneg]
      ring
    rw [h1, hdiff]
    ring
  refine ⟨hcons, ?_, ?_⟩
  · intro koff hkoff
    rw [hcons koff hkoff]
    set u := koff * (1 + L / Kd) * T with hu_def
    have hu_pos : 0 < u := mul_pos (mul_pos hkoff hfac_pos) hT
    have hexp_lt1 : exp (-u) < 1 := exp_lt_one_iff.mpr (by linarith)
    have hterm_pos : 0 < θ ^ 2 * (1 - exp (-u)) / koff := by
      have hnum : 0 < 1 - exp (-u) := by linarith
      positivity
    have hsub : 1 - exp (-u) < u := exp_neg_sub_bound u hu_pos
    have hfrac_lt : (1 - exp (-u)) / koff < (1 + L / Kd) * T := by
      rw [div_lt_iff₀ hkoff]
      linarith [hu_def]
    have hub_eq : θ * T + θ ^ 2 * ((1 + L / Kd) * T) = (L / Kd) * T := by
      unfold θ
      field_simp [ne_of_gt hKd, ne_of_gt hL_Kd]
      ring
    have hub_lt : θ * T + θ ^ 2 * (1 - exp (-u)) / koff < θ * T + θ ^ 2 * ((1 + L / Kd) * T) := by
      have h1 : θ ^ 2 * ((1 - exp (-u)) / koff) < θ ^ 2 * ((1 + L / Kd) * T) :=
        mul_lt_mul_of_pos_left hfrac_lt (sq_pos_of_pos hθ_pos)
      linarith [mul_div_assoc (θ ^ 2) (1 - exp (-u)) koff]
    have harg_u : -koff * (1 + L / Kd) * T = -u := by rw [hu_def]; ring
    rw [harg_u]
    exact ⟨by linarith, by linarith [hub_eq, hub_lt]⟩
  · intro k₁ k₂ hk₁ hlt
    have hk₂ : 0 < k₂ := lt_trans hk₁ hlt
    set u₁ := k₁ * (1 + L / Kd) * T with hu₁_def
    set u₂ := k₂ * (1 + L / Kd) * T with hu₂_def
    have hu₁_pos : 0 < u₁ := mul_pos (mul_pos hk₁ hfac_pos) hT
    have hu₂_pos : 0 < u₂ := mul_pos (mul_pos hk₂ hfac_pos) hT
    have hu_lt : u₁ < u₂ := by
      rw [hu₁_def, hu₂_def]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hfac_pos) hT
    constructor
    · unfold pulsePeakOcc
      have hexp_lt : exp (-u₂) < exp (-u₁) := exp_lt_exp.mpr (by linarith)
      have harg1 : -k₁ * (1 + L / Kd) * T = -u₁ := by rw [hu₁_def]; ring
      have harg2 : -k₂ * (1 + L / Kd) * T = -u₂ := by rw [hu₂_def]; ring
      rw [harg1, harg2]
      exact mul_lt_mul_of_pos_left (by linarith) hθ_pos
    · rw [hcons k₁ hk₁, hcons k₂ hk₂]
      have hanti := one_sub_exp_div_strict_anti u₁ u₂ hu₁_pos hu₂_pos hu_lt
      have hscale1 : (1 - exp (-u₁)) / k₁ = (1 + L / Kd) * T * ((1 - exp (-u₁)) / u₁) := by
        rw [hu₁_def]; field_simp [ne_of_gt hk₁, ne_of_gt hfac_pos, ne_of_gt hT]
      have hscale2 : (1 - exp (-u₂)) / k₂ = (1 + L / Kd) * T * ((1 - exp (-u₂)) / u₂) := by
        rw [hu₂_def]; field_simp [ne_of_gt hk₂, ne_of_gt hfac_pos, ne_of_gt hT]
      have harg1 : -k₁ * (1 + L / Kd) * T = -u₁ := by rw [hu₁_def]; ring
      have harg2 : -k₂ * (1 + L / Kd) * T = -u₂ := by rw [hu₂_def]; ring
      rw [harg1, harg2]
      have hdiv_lt : (1 - exp (-u₂)) / k₂ < (1 - exp (-u₁)) / k₁ := by
        rw [hscale1, hscale2]
        exact mul_lt_mul_of_pos_left hanti (mul_pos hfac_pos hT)
      have hmul := mul_lt_mul_of_pos_left hdiv_lt (sq_pos_of_pos hθ_pos)
      linarith [mul_div_assoc (θ ^ 2) (1 - exp (-u₁)) k₁, mul_div_assoc (θ ^ 2) (1 - exp (-u₂)) k₂]

/-! ## Section 3: Delayed growth suppression in a toy exponential model -/

/-- Toy model: exponential growth `V₀ e^{r t}` on `[0, Tp]`, growth rate reduced to `r (1 - ε)` from
time `t₀ ≤ Tp`. The log peak-load ratio is `ε r (Tp - t₀)`, a log-reduction `Δ` is reached iff
`t₀ ≤ Tp - Δ/(ε r)`, and no `ε ≤ 1` reaches `Δ` when `t₀ > Tp - Δ/r`. No claim about any
real system is made. -/
theorem delayed_growth_suppression (V₀ r Tp t₀ ε Δ : ℝ)
    (hV₀ : 0 < V₀) (hr : 0 < r)
    (ht₀_le : t₀ ≤ Tp) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let Vuntreat := V₀ * exp (r * Tp)
    let Vtreat := V₀ * exp (r * t₀ + r * (1 - ε) * (Tp - t₀))
    -- (1) Exact log peak-load reduction law
    (Real.log (Vuntreat / Vtreat) = ε * r * (Tp - t₀)) ∧
    -- (2) Necessary and sufficient timing threshold for reaching log-reduction Δ
    (Real.log (Vuntreat / Vtreat) ≥ Δ ↔ t₀ ≤ Tp - Δ / (ε * r)) ∧
    -- (3) Universal impossibility horizon (independent of potency, for all ε ≤ 1):
    --     if t₀ > Tp - Δ / r, no ε ≤ 1 reaches log-reduction Δ
    (t₀ > Tp - Δ / r → Real.log (Vuntreat / Vtreat) < Δ) := by
  intro Vuntreat Vtreat
  have hlog : Real.log (Vuntreat / Vtreat) = ε * r * (Tp - t₀) := by
    unfold Vuntreat Vtreat
    have hdiv : V₀ * exp (r * Tp) / (V₀ * exp (r * t₀ + r * (1 - ε) * (Tp - t₀))) =
        exp (ε * r * (Tp - t₀)) := by
      have h1 : V₀ * exp (r * Tp) / (V₀ * exp (r * t₀ + r * (1 - ε) * (Tp - t₀))) =
          exp (r * Tp) / exp (r * t₀ + r * (1 - ε) * (Tp - t₀)) := by
        field_simp [ne_of_gt hV₀]
      rw [h1, ← exp_sub]
      congr 1
      ring
    rw [hdiv, Real.log_exp]
  refine ⟨hlog, ?_, ?_⟩
  · rw [hlog]
    have hεr : 0 < ε * r := mul_pos hε_pos hr
    constructor
    · intro hge
      have h1 : Δ / (ε * r) ≤ Tp - t₀ := (div_le_iff₀' hεr).mpr hge
      linarith
    · intro hle
      have h1 : Δ / (ε * r) ≤ Tp - t₀ := by linarith
      exact (div_le_iff₀' hεr).mp h1
  · intro hlate
    rw [hlog]
    have h1 : Tp - t₀ < Δ / r := by linarith
    have h2 : r * (Tp - t₀) < Δ := (lt_div_iff₀' hr).mp h1
    have h3 : ε * (r * (Tp - t₀)) ≤ 1 * (r * (Tp - t₀)) :=
      mul_le_mul_of_nonneg_right hε_le (mul_nonneg (le_of_lt hr) (by linarith))
    linarith

/-! ## Section 4: Periodic-Dosing Oscillation & Therapeutic Window Ceiling -/

/-- Exact steady-state peak-to-trough oscillation, therapeutic-window dosing interval ceiling,
and strict logarithmic-mean sandwich `C_min < C_avg < C_max`. -/
theorem dosing_window_ceiling (C₀ ke τ Ceff Ctox : ℝ)
    (hC₀ : 0 < C₀) (hke : 0 < ke) (hτ : 0 < τ) (hCeff : 0 < Ceff) (hTI : Ceff < Ctox) :
    let Cmax := C₀ / (1 - exp (-ke * τ))
    let Cmin := Cmax * exp (-ke * τ)
    let Cavg := C₀ / (ke * τ)
    -- (1) Exact peak-to-trough ratio C_max / C_min = exp(k_e τ) and C_max - C_min = C₀
    (Cmax / Cmin = exp (ke * τ) ∧ Cmax - Cmin = C₀) ∧
    -- (2) Strict logarithmic-mean sandwich: C_min < C_avg < C_max
    (Cmin < Cavg ∧ Cavg < Cmax) ∧
    -- (3) Necessary and sufficient dosing interval ceiling for staying inside [C_eff, C_tox]
    ((∃ C_dose > 0, C_dose / (1 - exp (-ke * τ)) ≤ Ctox ∧
        Ceff ≤ C_dose / (1 - exp (-ke * τ)) * exp (-ke * τ)) ↔
      τ ≤ Real.log (Ctox / Ceff) / ke) := by
  intro Cmax Cmin Cavg
  have hkeτ : 0 < ke * τ := mul_pos hke hτ
  have hexp_lt1 : exp (-ke * τ) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - exp (-ke * τ) := by linarith
  have hCmax_pos : 0 < Cmax := div_pos hC₀ hden_pos
  have hCmin_pos : 0 < Cmin := mul_pos hCmax_pos (exp_pos _)
  have hratio : Cmax / Cmin = exp (ke * τ) := by
    unfold Cmin
    have h1 : Cmax / (Cmax * exp (-ke * τ)) = (exp (-ke * τ))⁻¹ := by
      field_simp [ne_of_gt hCmax_pos, ne_of_gt (exp_pos (-ke * τ))]
    rw [h1, ← exp_neg]
    congr 1; ring
  have hdiff : Cmax - Cmin = C₀ := by
    unfold Cmin Cmax
    have h1 : C₀ / (1 - exp (-ke * τ)) - C₀ / (1 - exp (-ke * τ)) * exp (-ke * τ) =
        C₀ * (1 - exp (-ke * τ)) / (1 - exp (-ke * τ)) := by ring
    rw [h1, mul_div_cancel_right₀ C₀ (ne_of_gt hden_pos)]
  refine ⟨⟨hratio, hdiff⟩, ?_, ?_⟩
  · constructor
    · -- Cmin < Cavg ↔ ke * τ * exp(-ke * τ) < 1 - exp(-ke * τ) ↔ ke * τ < exp(ke * τ) - 1
      unfold Cmin Cmax Cavg
      have h1 : 1 + ke * τ < exp (ke * τ) := by
        have := add_one_lt_exp (ne_of_gt hkeτ)
        linarith
      have hmul : ke * τ * exp (-ke * τ) < 1 - exp (-ke * τ) := by
        have hexp_inv : exp (ke * τ) * exp (-ke * τ) = 1 := by
          rw [← exp_add]; simp
        have hstep := mul_lt_mul_of_pos_right h1 (exp_pos (-ke * τ))
        linarith
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden_pos hkeτ]
      nlinarith [hC₀, hmul]
    · -- Cavg < Cmax ↔ 1 - exp(-ke * τ) < ke * τ
      unfold Cmax Cavg
      have h1 : 1 - exp (-ke * τ) < ke * τ := by
        have harg : -ke * τ = -(ke * τ) := by ring
        rw [harg]
        exact exp_neg_sub_bound (ke * τ) hkeτ
      rw [div_lt_div_iff₀ hkeτ hden_pos]
      nlinarith [hC₀, h1]
  · constructor
    · rintro ⟨Cd, hCd, hle_tox, hge_eff⟩
      have h1 : Ceff * exp (ke * τ) ≤ Ctox := by
        have hmul := mul_le_mul_of_nonneg_right hge_eff (le_of_lt (exp_pos (ke * τ)))
        have hcancel : exp (-ke * τ) * exp (ke * τ) = 1 := by
          rw [← exp_add]; simp
        have hlhs : Cd / (1 - exp (-ke * τ)) * exp (-ke * τ) * exp (ke * τ) =
            Cd / (1 - exp (-ke * τ)) := by
          rw [mul_assoc, hcancel, mul_one]
        linarith
      have h2 : exp (ke * τ) ≤ Ctox / Ceff := (le_div_iff₀' hCeff).mpr (by linarith)
      have h3 : ke * τ ≤ Real.log (Ctox / Ceff) := by
        have := Real.log_le_log (exp_pos (ke * τ)) h2
        rwa [Real.log_exp] at this
      exact (le_div_iff₀' hke).mpr h3
    · intro hτ_le
      have h1 : ke * τ ≤ Real.log (Ctox / Ceff) := (le_div_iff₀' hke).mp hτ_le
      have h2 : exp (ke * τ) ≤ Ctox / Ceff := by
        have hpos : 0 < Ctox / Ceff := div_pos (lt_trans hCeff hTI) hCeff
        have := exp_le_exp.mpr h1
        rwa [exp_log hpos] at this
      -- Witness: C_dose = Ctox * (1 - exp(-ke * τ))
      refine ⟨Ctox * (1 - exp (-ke * τ)), mul_pos (lt_trans hCeff hTI) hden_pos, ?_, ?_⟩
      · have hcancel : Ctox * (1 - exp (-ke * τ)) / (1 - exp (-ke * τ)) = Ctox :=
          mul_div_cancel_right₀ Ctox (ne_of_gt hden_pos)
        linarith
      · have hcancel : Ctox * (1 - exp (-ke * τ)) / (1 - exp (-ke * τ)) = Ctox :=
          mul_div_cancel_right₀ Ctox (ne_of_gt hden_pos)
        rw [hcancel]
        have hmul : Ceff * exp (ke * τ) ≤ Ctox := by
          have := (le_div_iff₀' hCeff).mp h2
          linarith
        have hstep := mul_le_mul_of_nonneg_right hmul (le_of_lt (exp_pos (-ke * τ)))
        have hinv : exp (ke * τ) * exp (-ke * τ) = 1 := by rw [← exp_add]; simp
        have hlhs : Ceff * exp (ke * τ) * exp (-ke * τ) = Ceff := by
          rw [mul_assoc, hinv, mul_one]
        linarith

/-! ## Section 5: Exact Concave Occupancy Dominance of Constant-Rate Infusion -/

/-- Langmuir / Michaelis-Menten (`h = 1`) fractional receptor occupancy `c / (c + K_d)`. -/
noncomputable def langmuirOcc (Kd c : ℝ) : ℝ :=
  c / (c + Kd)

/-- Jensen-gap identity for the concave Langmuir isotherm: the gap between the occupancy at the
mean concentration and the mean occupancy is a weighted sum of squares, with a variance lower
bound; it vanishes iff the concentration is constant on the support. -/
theorem infusion_dominance {ι : Type*} (s : Finset ι)
    (w c : ι → ℝ) (Kd cmax : ℝ) (hKd : 0 < Kd)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hc_nn : ∀ i ∈ s, 0 ≤ c i) (hc_le : ∀ i ∈ s, c i ≤ cmax) :
    let cbar := ∑ i ∈ s, w i * c i
    let varC := ∑ i ∈ s, w i * (c i - cbar) ^ 2
    -- (1) Exact algebraic Jensen-gap identity
    (langmuirOcc Kd cbar - ∑ i ∈ s, w i * langmuirOcc Kd (c i) =
      (Kd / (cbar + Kd) ^ 2) * ∑ i ∈ s, w i * ((c i - cbar) ^ 2 / (c i + Kd))) ∧
    -- (2) Universal non-negativity: constant-rate infusion ≥ pulsatile occupancy
    (∑ i ∈ s, w i * langmuirOcc Kd (c i) ≤ langmuirOcc Kd cbar) ∧
    -- (3) Exact variance-controlled occupancy loss lower bound
    ((Kd / ((cbar + Kd) ^ 2 * (cmax + Kd))) * varC ≤
      langmuirOcc Kd cbar - ∑ i ∈ s, w i * langmuirOcc Kd (c i)) ∧
    -- (4) Strict equality iff exposure is constant on support (w_i > 0 → c_i = c̄)
    (∑ i ∈ s, w i * langmuirOcc Kd (c i) = langmuirOcc Kd cbar ↔
      ∀ i ∈ s, 0 < w i → c i = cbar) := by
  intro cbar varC
  have hcbar_nn : 0 ≤ cbar := Finset.sum_nonneg (fun i hi => mul_nonneg (hw_nn i hi) (hc_nn i hi))
  have hcbar_pos : 0 < cbar + Kd := by linarith
  have hzero_mean : ∑ i ∈ s, w i * (c i - cbar) = 0 := by
    have h1 : ∑ i ∈ s, w i * (c i - cbar) = (∑ i ∈ s, w i * c i) - (∑ i ∈ s, w i) * cbar := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [h1, hw_sum, one_mul]
    ring
  have hterm_id : ∀ i ∈ s,
      langmuirOcc Kd cbar - langmuirOcc Kd (c i) =
        Kd / (cbar + Kd) ^ 2 * ((c i - cbar) ^ 2 / (c i + Kd)) -
        Kd / (cbar + Kd) ^ 2 * (c i - cbar) := by
    intro i hi
    have hci_pos : 0 < c i + Kd := by linarith [hc_nn i hi]
    unfold langmuirOcc
    field_simp [ne_of_gt hcbar_pos, ne_of_gt hci_pos]
    ring
  have hgap_id : langmuirOcc Kd cbar - ∑ i ∈ s, w i * langmuirOcc Kd (c i) =
      (Kd / (cbar + Kd) ^ 2) * ∑ i ∈ s, w i * ((c i - cbar) ^ 2 / (c i + Kd)) := by
    have h1 : langmuirOcc Kd cbar - ∑ i ∈ s, w i * langmuirOcc Kd (c i) =
        ∑ i ∈ s, w i * (langmuirOcc Kd cbar - langmuirOcc Kd (c i)) := by
      calc langmuirOcc Kd cbar - ∑ i ∈ s, w i * langmuirOcc Kd (c i)
          = (∑ i ∈ s, w i) * langmuirOcc Kd cbar - ∑ i ∈ s, w i * langmuirOcc Kd (c i) := by
              rw [hw_sum, one_mul]
        _ = ∑ i ∈ s, (w i * langmuirOcc Kd cbar - w i * langmuirOcc Kd (c i)) := by
              rw [Finset.sum_mul, Finset.sum_sub_distrib]
        _ = ∑ i ∈ s, w i * (langmuirOcc Kd cbar - langmuirOcc Kd (c i)) := by
              refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [h1]
    have h2 : ∑ i ∈ s, w i * (langmuirOcc Kd cbar - langmuirOcc Kd (c i)) =
        ∑ i ∈ s, (Kd / (cbar + Kd) ^ 2 * (w i * ((c i - cbar) ^ 2 / (c i + Kd))) -
          Kd / (cbar + Kd) ^ 2 * (w i * (c i - cbar))) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [hterm_id i hi]
      ring
    rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hzero_mean, mul_zero, sub_zero]
  have hsum_nn : 0 ≤ ∑ i ∈ s, w i * ((c i - cbar) ^ 2 / (c i + Kd)) := by
    refine Finset.sum_nonneg (fun i hi => ?_)
    have hci_pos : 0 < c i + Kd := by linarith [hc_nn i hi]
    exact mul_nonneg (hw_nn i hi) (div_nonneg (sq_nonneg _) (le_of_lt hci_pos))
  have hcoef_pos : 0 < Kd / (cbar + Kd) ^ 2 := div_pos hKd (sq_pos_of_pos hcbar_pos)
  refine ⟨hgap_id, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ langmuirOcc Kd cbar - ∑ i ∈ s, w i * langmuirOcc Kd (c i) := by
      rw [hgap_id]
      exact mul_nonneg (le_of_lt hcoef_pos) hsum_nn
    linarith
  · rw [hgap_id]
    by_cases hs : s.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hs
      have hcmax_pos : 0 < cmax + Kd := by linarith [hc_nn i₀ hi₀, hc_le i₀ hi₀]
      have hterm_le : ∑ i ∈ s, w i * ((c i - cbar) ^ 2 / (cmax + Kd)) ≤
          ∑ i ∈ s, w i * ((c i - cbar) ^ 2 / (c i + Kd)) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hci_pos : 0 < c i + Kd := by linarith [hc_nn i hi]
        have hdiv : (c i - cbar) ^ 2 / (cmax + Kd) ≤ (c i - cbar) ^ 2 / (c i + Kd) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hci_pos (by linarith [hc_le i hi])
        exact mul_le_mul_of_nonneg_left hdiv (hw_nn i hi)
      have hrew : (Kd / ((cbar + Kd) ^ 2 * (cmax + Kd))) * varC =
          (Kd / (cbar + Kd) ^ 2) * ∑ i ∈ s, w i * ((c i - cbar) ^ 2 / (cmax + Kd)) := by
        unfold varC
        have hpull : ∑ i ∈ s, w i * ((c i - cbar) ^ 2 / (cmax + Kd)) =
            (∑ i ∈ s, w i * (c i - cbar) ^ 2) / (cmax + Kd) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [hpull]
        field_simp [ne_of_gt hcbar_pos, ne_of_gt hcmax_pos]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hterm_le (le_of_lt hcoef_pos)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp at hw_sum
  · constructor
    · intro heq
      have hzero : (Kd / (cbar + Kd) ^ 2) * ∑ i ∈ s, w i * ((c i - cbar) ^ 2 / (c i + Kd)) = 0 := by
        linarith [hgap_id, heq]
      have hsum0 : ∑ i ∈ s, w i * ((c i - cbar) ^ 2 / (c i + Kd)) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hcoef_pos)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
        mul_nonneg (hw_nn i hi) (div_nonneg (sq_nonneg _) (by linarith [hc_nn i hi])))).mp hsum0
      intro i hi hwi
      have hti : w i * ((c i - cbar) ^ 2 / (c i + Kd)) = 0 := hall i hi
      have hdiv0 : (c i - cbar) ^ 2 / (c i + Kd) = 0 := (mul_eq_zero.mp hti).resolve_left (ne_of_gt hwi)
      have hci_pos : 0 < c i + Kd := by linarith [hc_nn i hi]
      have hsq0 : (c i - cbar) ^ 2 = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right (ne_of_gt hci_pos)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro hconst
      have hsum0 : ∑ i ∈ s, w i * ((c i - cbar) ^ 2 / (c i + Kd)) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        by_cases hwi : w i = 0
        · rw [hwi, zero_mul]
        · have hpos : 0 < w i := lt_of_le_of_ne (hw_nn i hi) (Ne.symm hwi)
          rw [hconst i hi hpos, sub_self, zero_pow two_ne_zero, zero_div, mul_zero]
      rw [hsum0, mul_zero] at hgap_id
      linarith

open MeasureTheory intervalIntegral

/-! ## Section 6: Uniqueness of the Morrison root and derivation of the AUO closed form

`morrison_resolution` shows that `morrisonComplex` solves the mass-action equation. The next
theorem shows it is the only solution in the physical range. The last two theorems show that
`totalAUO` is the integral of the explicit solution of the one-site kinetics
`θ' = k_on L (1 - θ) - k_off θ` (`k_on = k_off / K_d`) during the pulse, followed by
`θ' = -k_off θ` after washout. -/

/-- **Uniqueness of the physical Morrison root.** If `y ≤ I` and
`(E - y)(I - y) = K y`, then `y = morrisonComplex E I K`. -/
theorem morrison_root_unique (E I K y : ℝ) (hE : 0 < E) (hI : 0 ≤ I) (hK : 0 < K)
    (hyI : y ≤ I) (hmass : (E - y) * (I - y) = K * y) :
    y = morrisonComplex E I K := by
  have hx := (morrison_resolution E K K hE hK).1 I hI
  simp only at hx
  obtain ⟨hx0, hxE, hxI, hxm⟩ := hx
  set x := morrisonComplex E I K with hxdef
  by_contra hne
  have hfac : (y - x) * (y + x - (E + I + K)) = 0 := by
    linear_combination hmass - hxm
  have hne' : y - x ≠ 0 := sub_ne_zero.mpr hne
  have hz : y + x - (E + I + K) = 0 := by
    rcases mul_eq_zero.1 hfac with h | h
    · exact absurd h hne'
    · exact h
  linarith

/-- Pulse-phase occupancy: solution of `θ' = (k_off/K_d) L (1 - θ) - k_off θ`, `θ(0) = 0`. -/
noncomputable def pulseOcc (L Kd koff t : ℝ) : ℝ :=
  (L / (L + Kd)) * (1 - exp (-(koff * (1 + L / Kd)) * t))

/-- `pulseOcc` starts at `0` and satisfies the one-site binding ODE with `k_on = k_off / K_d`. -/
theorem pulseOcc_ode (L Kd koff : ℝ) (hL : 0 < L) (hKd : 0 < Kd) (t : ℝ) :
    pulseOcc L Kd koff 0 = 0 ∧
      HasDerivAt (pulseOcc L Kd koff)
        ((koff / Kd) * L * (1 - pulseOcc L Kd koff t) - koff * pulseOcc L Kd koff t) t := by
  refine ⟨by simp [pulseOcc], ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => -(koff * (1 + L / Kd)) * t) (-(koff * (1 + L / Kd))) t := by
    exact hasDerivAt_const_mul _
  have h2 := ((h1.exp).const_sub 1).const_mul (L / (L + Kd))
  refine h2.congr_deriv ?_
  simp only [pulseOcc]
  have : L + Kd ≠ 0 := by positivity
  field_simp
  ring

/-- Washout-phase occupancy `θ(T) e^{-k_off (t - T)}`, written as `c e^{-k_off t}`. -/
noncomputable def washOcc (L Kd koff T t : ℝ) : ℝ :=
  pulseOcc L Kd koff T * exp (koff * T) * exp ((-koff) * t)

lemma washOcc_eq (L Kd koff T t : ℝ) :
    washOcc L Kd koff T t = pulseOcc L Kd koff T * exp (-koff * (t - T)) := by
  unfold washOcc
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

/-- **The closed form `totalAUO` is the integral of the explicit solution.**
For `L, K_d, k_off, T > 0`,
`∫_0^T θ_pulse(t) dt + ∫_T^∞ θ(T) e^{-k_off (t - T)} dt = totalAUO L K_d k_off T`. -/
theorem totalAUO_eq_integral (L Kd koff T : ℝ) (hL : 0 < L) (hKd : 0 < Kd) (hk : 0 < koff) :
    (∫ t in (0 : ℝ)..T, pulseOcc L Kd koff t) +
      (∫ t in Set.Ioi T, pulseOcc L Kd koff T * exp (-koff * (t - T))) =
        totalAUO L Kd koff T := by
  have hkobs : 0 < koff * (1 + L / Kd) := by positivity
  have hLK : L + Kd ≠ 0 := by positivity
  -- pulse part by the fundamental theorem of calculus
  have hF : ∀ t : ℝ, HasDerivAt
      (fun t => (L / (L + Kd)) * (t + exp (-(koff * (1 + L / Kd)) * t) / (koff * (1 + L / Kd))))
      (pulseOcc L Kd koff t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -(koff * (1 + L / Kd)) * t) (-(koff * (1 + L / Kd))) t := by
      exact hasDerivAt_const_mul _
    have h3 := ((hasDerivAt_id' t).add (h1.exp.div_const (koff * (1 + L / Kd)))).const_mul
      (L / (L + Kd))
    convert h3 using 1
    unfold pulseOcc
    field_simp
    ring
  have hcont : Continuous (pulseOcc L Kd koff) := by
    unfold pulseOcc; fun_prop
  have hpulse := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (hcont.intervalIntegrable 0 T)
  -- washout part
  have hwash : ∫ t in Set.Ioi T, pulseOcc L Kd koff T * exp (-koff * (t - T)) =
      pulseOcc L Kd koff T / koff := by
    have e : ∀ t : ℝ, pulseOcc L Kd koff T * exp (-koff * (t - T)) =
        (pulseOcc L Kd koff T * exp (koff * T)) * exp (-koff * t) := by
      intro t
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
    rw [show (fun t : ℝ => pulseOcc L Kd koff T * exp (-koff * (t - T))) =
      fun t => (pulseOcc L Kd koff T * exp (koff * T)) * exp (-koff * t) from funext e]
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hk), neg_div_neg_eq]
    have h1 : exp (koff * T) * exp (-koff * T) = 1 := by rw [← exp_add]; simp
    calc pulseOcc L Kd koff T * exp (koff * T) * (exp (-koff * T) / koff)
        = pulseOcc L Kd koff T * (exp (koff * T) * exp (-koff * T)) / koff := by ring
      _ = pulseOcc L Kd koff T / koff := by rw [h1, mul_one]
  rw [hpulse, hwash]
  simp only [mul_zero, Real.exp_zero]
  unfold totalAUO pulseOcc
  simp only
  field_simp
  ring

end Formal.Biophysics.KineticsResidence
