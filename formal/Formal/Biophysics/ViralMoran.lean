import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Within-Host Antiviral Clearance, SIR Peak, Michaelis-Menten Exposure, and Moran Fixation

1. `antiviral_r0_clearance`: algebraic threshold `(1 - ε) R_0 < 1 ↔ ε > 1 - 1 / R_0` and
   strict dual-inhibitor synergy `1 - (1 - ε₁)(1 - ε₂) > max(ε₁, ε₂)` (definition of the
   combined efficacy is the Bliss-independence formula, taken as a modelling assumption).
2. `sir_first_integral`, `sir_peak_infected_ode`: from the SIR ODE `S' = -βSI`, `I' = βSI - γI`
   (HasDerivAt on `[0, ∞)`), the quantity `S + I - (γ/β) ln S` is conserved and
   `I(t) ≤ S(0) + I(0) - (γ/β)(1 + ln R₀)`, `R₀ = β S(0)/γ`, with equality iff `S(t) = γ/β`.
   `sir_peak_from_invariant` is the algebraic step taking the invariant as a hypothesis.
3. `mm_auc_finite_time`, `mm_auc_total`, `mm_auc_superproportional`: exposure `∫₀ᵀ C` of
   Michaelis-Menten elimination `C' = -V C/(K + C)` via the fundamental theorem of calculus,
   its limit `(C₀/V)(K + C₀/2)` when `C → 0`, and strict super-proportionality of that closed form.
4. `moranFix_harmonic`, `moran_fixation_unique`: the closed form `moranFix` satisfies the
   first-step equations of the Moran birth-death chain (`moranUp`, `moranDown`) and is the unique
   solution with boundary values `0, 1`. Identification with an absorption probability of a
   stochastic process is not formalized.
5. `moran_beneficial_limit`: for `r > 1`, `moranFix r N 1 > 1 - 1/r` and strictly decreasing in `N`.
-/

namespace Formal.Biophysics.ViralMoran

/-- **Theorem 1 (Within-Host Antiviral `R₀` Clearance Threshold & Dual-Inhibitor Efficacy).**
(a) For `R₀ > 0` and efficacy `ε`, `(1 - ε) * R₀ < 1 ↔ 1 - 1 / R₀ < ε`.
(b) For independent-mechanism inhibitors `ε₁, ε₂ ∈ (0, 1)`, the combined efficacy
    `ε_comb = 1 - (1 - ε₁) * (1 - ε₂)` satisfies `max ε₁ ε₂ < ε_comb < 1` and
    `(1 - ε_comb) * R₀ = (1 - ε₁) * (1 - ε₂) * R₀`. -/
theorem antiviral_r0_clearance {R₀ ε ε₁ ε₂ : ℝ} (hR₀ : 0 < R₀)
    (h10 : 0 < ε₁) (h11 : ε₁ < 1) (h20 : 0 < ε₂) (h21 : ε₂ < 1) :
    let ε_comb : ℝ := 1 - (1 - ε₁) * (1 - ε₂)
    ((1 - ε) * R₀ < 1 ↔ 1 - 1 / R₀ < ε) ∧
      max ε₁ ε₂ < ε_comb ∧ ε_comb < 1 ∧ (1 - ε_comb) * R₀ = (1 - ε₁) * (1 - ε₂) * R₀ := by
  intro ε_comb
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hdiv : 1 - ε < 1 / R₀ := (lt_div_iff₀ hR₀).mpr h
      linarith
    · intro h
      have hdiv : 1 - ε < 1 / R₀ := by linarith
      exact (lt_div_iff₀ hR₀).mp hdiv
  · dsimp [ε_comb]
    rw [max_lt_iff]
    constructor <;> nlinarith
  · dsimp [ε_comb]
    nlinarith
  · dsimp [ε_comb]; ring

/-- **Theorem 2 (SIR peak-infected ceiling, given the invariant as a hypothesis).**
For `T₀, R₀, T > 0`, the SIR first integral `T + I - (T₀ / R₀) ln T = T₀ + I₀ - (T₀ / R₀) ln T₀`
enforces `I ≤ T₀ + I₀ - (T₀ / R₀) * (1 + ln R₀)`, with equality iff `T = T₀ / R₀`. -/
theorem sir_peak_from_invariant {T₀ I₀ R₀ T I : ℝ}
    (hT₀ : 0 < T₀) (hR₀ : 0 < R₀) (hT : 0 < T)
    (hinv : T + I - (T₀ / R₀) * Real.log T = T₀ + I₀ - (T₀ / R₀) * Real.log T₀) :
    I ≤ T₀ + I₀ - (T₀ / R₀) * (1 + Real.log R₀) ∧
      (I = T₀ + I₀ - (T₀ / R₀) * (1 + Real.log R₀) ↔ T = T₀ / R₀) := by
  set Tstar : ℝ := T₀ / R₀
  have hTs_pos : 0 < Tstar := div_pos hT₀ hR₀
  have hlog_id : Real.log Tstar = Real.log T₀ - Real.log R₀ :=
    Real.log_div (ne_of_gt hT₀) (ne_of_gt hR₀)
  have hgap : (T₀ + I₀ - Tstar * (1 + Real.log R₀)) - I =
      Tstar * ((T / Tstar - 1) - Real.log (T / Tstar)) := by
    have hlog_ratio : Real.log (T / Tstar) = Real.log T - Real.log Tstar :=
      Real.log_div (ne_of_gt hT) (ne_of_gt hTs_pos)
    rw [hlog_ratio, hlog_id]
    have hcancel : Tstar * (T / Tstar) = T := mul_div_cancel₀ T (ne_of_gt hTs_pos)
    have hI : I = T₀ + I₀ - Tstar * Real.log T₀ - T + Tstar * Real.log T := by linarith
    rw [hI]
    calc T₀ + I₀ - Tstar * (1 + Real.log R₀) -
          (T₀ + I₀ - Tstar * Real.log T₀ - T + Tstar * Real.log T)
        = T - Tstar - Tstar * (Real.log T - (Real.log T₀ - Real.log R₀)) := by ring
      _ = Tstar * (T / Tstar) - Tstar - Tstar * (Real.log T - (Real.log T₀ - Real.log R₀)) := by
          rw [hcancel]
      _ = Tstar * (T / Tstar - 1 - (Real.log T - (Real.log T₀ - Real.log R₀))) := by ring
  have hle : Real.log (T / Tstar) ≤ T / Tstar - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hT hTs_pos)
  refine ⟨by nlinarith, ⟨?_, ?_⟩⟩
  · intro heq
    have hz : Tstar * ((T / Tstar - 1) - Real.log (T / Tstar)) = 0 := by linarith
    have hdiff0 : (T / Tstar - 1) - Real.log (T / Tstar) = 0 :=
      (mul_eq_zero.mp hz).resolve_left (ne_of_gt hTs_pos)
    by_contra hne
    have hne1 : T / Tstar ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq (ne_of_gt hTs_pos)).mp h1)
    have hlt : Real.log (T / Tstar) < T / Tstar - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hT hTs_pos) hne1
    linarith
  · intro hT_eq
    rw [hT_eq, div_self (ne_of_gt hTs_pos), Real.log_one] at hgap
    linarith

/-- **Theorem 3 (Nonlinear Michaelis–Menten AUC Super-Proportionality).**
Under saturable Michaelis–Menten elimination `dC/dt = -V_max C / (K_m + C)` (`V_max, K_m, C₀ > 0`),
the exact closed-form exposure `AUC(C₀) = (C₀ / V_max) * (K_m + C₀ / 2)` satisfies
`AUC(α C₀) - α AUC(C₀) = α (α - 1) C₀^2 / (2 V_max) > 0` for every dose multiplier `α > 1`. -/
theorem mm_auc_superproportional {Vmax Km C₀ α : ℝ}
    (hV : 0 < Vmax) (hC : 0 < C₀) (hα : 1 < α) :
    let AUC : ℝ → ℝ := fun C => (C / Vmax) * (Km + C / 2)
    AUC (α * C₀) - α * AUC C₀ = (α * (α - 1) * C₀ ^ 2) / (2 * Vmax) ∧
      0 < AUC (α * C₀) - α * AUC C₀ := by
  intro AUC
  have hid : AUC (α * C₀) - α * AUC C₀ = (α * (α - 1) * C₀ ^ 2) / (2 * Vmax) := by
    dsimp [AUC]
    field_simp [ne_of_gt hV]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hnum : 0 < α * (α - 1) * C₀ ^ 2 :=
    mul_pos (mul_pos (by linarith) (sub_pos.mpr hα)) (pow_pos hC 2)
  exact div_pos hnum (by linarith)

/-- Moran birth-death fixation probability starting from `i` mutants in population `N`. -/
noncomputable def moranFix (r : ℝ) (N i : ℕ) : ℝ :=
  if r = 1 then (i : ℝ) / (N : ℝ)
  else (1 - r ^ (-(i : ℤ))) / (1 - r ^ (-(N : ℤ)))

/-- **Theorem 4 (closed-form `moranFix` satisfies the Moran boundary and harmonic equations; Moran 1958).**
For population size `N ≥ 1` and relative fitness `r > 0`, `moranFix r N i` satisfies:
(a) absorbing boundaries `moranFix r N 0 = 0` and `moranFix r N N = 1`;
(b) exact interior harmonic recurrence for every `0 < i < N`:
    `moranFix r N i = (r / (r + 1)) * moranFix r N (i + 1) + (1 / (r + 1)) * moranFix r N (i - 1)`. -/
theorem moranFix_harmonic {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
    moranFix r N 0 = 0 ∧ moranFix r N N = 1 ∧
      ∀ i : ℕ, 0 < i → i < N →
        moranFix r N i =
          (r / (r + 1)) * moranFix r N (i + 1) + (1 / (r + 1)) * moranFix r N (i - 1) := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hr1_ne : r + 1 ≠ 0 := ne_of_gt (by linarith)
  have hden_ne : r ≠ 1 → 1 - r ^ (-(N : ℤ)) ≠ 0 := by
    intro hne h0
    have heq : r ^ (-(N : ℤ)) = 1 := by linarith
    have hpow1 : r ^ N = 1 := by
      rw [zpow_neg, zpow_natCast, inv_eq_one] at heq
      exact heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : r ^ N < 1 := pow_lt_one₀ (le_of_lt hr) hlt (Nat.ne_of_gt hN)
      linarith
    · have : 1 < r ^ N := one_lt_pow₀ hgt (Nat.ne_of_gt hN)
      linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold moranFix
    split_ifs with h1 <;> simp
  · unfold moranFix
    split_ifs with h1
    · exact div_self hN_ne
    · exact div_self (hden_ne h1)
  · intro i hi0 _hiN
    unfold moranFix
    split_ifs with h1
    · subst h1
      have hsub : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hi0)]; norm_num
      push_cast
      rw [hsub]
      field_simp [hN_ne]
      ring
    · have hden := hden_ne h1
      have hsucc : r ^ (-((i + 1 : ℕ) : ℤ)) = r ^ (-(i : ℤ)) * r⁻¹ := by
        have hz : (-((i + 1 : ℕ) : ℤ)) = -(i : ℤ) + (-1 : ℤ) := by omega
        rw [hz, zpow_add₀ hr_ne, zpow_neg_one]
      have hpred : r ^ (-((i - 1 : ℕ) : ℤ)) = r ^ (-(i : ℤ)) * r := by
        have hz : (-((i - 1 : ℕ) : ℤ)) = -(i : ℤ) + (1 : ℤ) := by omega
        rw [hz, zpow_add₀ hr_ne, zpow_one]
      rw [hsucc, hpred]
      field_simp [hden, hr1_ne, hr_ne]
      ring

/-- **Theorem 5 (Beneficial-Mutant Moran Finite-Size Advantage and Monotonicity).**
For any beneficial relative fitness `r > 1` and population size `N ≥ 1`, the single-mutant
fixation probability `moranFix r N 1` strictly exceeds the infinite-population branching limit
`1 - 1 / r` and is strictly decreasing in `N`. -/
theorem moran_beneficial_limit {r : ℝ} (hr : 1 < r) {N : ℕ} (hN : 0 < N) :
    1 - 1 / r < moranFix r N 1 ∧ moranFix r (N + 1) 1 < moranFix r N 1 := by
  have hne : r ≠ 1 := ne_of_gt hr
  have hr_pos : 0 < r := by linarith
  have hnum_pos : 0 < 1 - r⁻¹ := by
    have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
    linarith
  have hpow_lt : ∀ k : ℕ, 0 < k → r ^ (-(k : ℤ)) < 1 := fun k hk => by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hr (Nat.ne_of_gt hk))
  have hpow_pos : ∀ k : ℕ, 0 < r ^ (-(k : ℤ)) := fun k => zpow_pos hr_pos _
  have hdenN_pos : 0 < 1 - r ^ (-(N : ℤ)) := sub_pos.mpr (hpow_lt N hN)
  have hdenN_lt1 : 1 - r ^ (-(N : ℤ)) < 1 := by linarith [hpow_pos N]
  have hdenS_pos : 0 < 1 - r ^ (-((N + 1 : ℕ) : ℤ)) := sub_pos.mpr (hpow_lt (N + 1) (Nat.succ_pos N))
  have hden_lt : 1 - r ^ (-(N : ℤ)) < 1 - r ^ (-((N + 1 : ℕ) : ℤ)) := by
    have hstep : r ^ (-((N + 1 : ℕ) : ℤ)) < r ^ (-(N : ℤ)) := by
      have hz : (-((N + 1 : ℕ) : ℤ)) = -(N : ℤ) + (-1 : ℤ) := by omega
      rw [hz, zpow_add₀ (ne_of_gt hr_pos), zpow_neg_one]
      have hinv : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
      have := mul_lt_mul_of_pos_left hinv (hpow_pos N)
      simpa using this
    linarith
  unfold moranFix
  simp only [hne, ↓reduceIte, Nat.cast_one, zpow_neg_one]
  refine ⟨?_, ?_⟩
  · have h1 : (1 - r⁻¹) / 1 < (1 - r⁻¹) / (1 - r ^ (-(N : ℤ))) :=
      div_lt_div_of_pos_left hnum_pos hdenN_pos hdenN_lt1
    have h2 : 1 - 1 / r = (1 - r⁻¹) / 1 := by rw [one_div, div_one]
    linarith
  · exact div_lt_div_of_pos_left hnum_pos hdenN_pos hden_lt


/-! ## SIR dynamics: first integral and peak from the ODE -/

/-- **SIR first integral from the ODE.** If `(S, I)` solves the Kermack–McKendrick system
`S' = -β S I`, `I' = β S I - γ I` on `[0, ∞)` (`β > 0`) with `S > 0`, then
`S + I - (γ/β) ln S` is constant on `[0, ∞)`. -/
theorem sir_first_integral {β γ : ℝ} (hβ : 0 < β) (S I : ℝ → ℝ)
    (hS : ∀ t, 0 ≤ t → HasDerivAt S (-β * S t * I t) t)
    (hI : ∀ t, 0 ≤ t → HasDerivAt I (β * S t * I t - γ * I t) t)
    (hpos : ∀ t, 0 ≤ t → 0 < S t) :
    ∀ T, 0 ≤ T → S T + I T - (γ / β) * Real.log (S T) = S 0 + I 0 - (γ / β) * Real.log (S 0) := by
  intro T hT
  have hd : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => S s + I s - (γ / β) * Real.log (S s)) 0 t := by
    intro t ht
    have hlog := (hS t ht).log (hpos t ht).ne'
    have h := ((hS t ht).add (hI t ht)).sub (hlog.const_mul (γ / β))
    convert h using 1
    have hSt : S t ≠ 0 := (hpos t ht).ne'
    have hβ' : β ≠ 0 := hβ.ne'
    field_simp
    ring
  have := constant_of_has_deriv_right_zero
    (f := fun s => S s + I s - (γ / β) * Real.log (S s)) (a := 0) (b := T)
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht.1).hasDerivWithinAt) T ⟨hT, le_refl _⟩
  exact this

/-- **Kermack–McKendrick peak-infected ceiling, derived from the SIR ODE.** For a solution of
`S' = -β S I`, `I' = β S I - γ I` on `[0, ∞)` with `β, γ > 0` and `S > 0`, put
`R₀ = β S(0) / γ`. Then for every `t ≥ 0`,
`I(t) ≤ S(0) + I(0) - (γ/β)(1 + ln R₀)`, with equality iff `S(t) = γ/β`. -/
theorem sir_peak_infected_ode {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (S I : ℝ → ℝ)
    (hS : ∀ t, 0 ≤ t → HasDerivAt S (-β * S t * I t) t)
    (hI : ∀ t, 0 ≤ t → HasDerivAt I (β * S t * I t - γ * I t) t)
    (hpos : ∀ t, 0 ≤ t → 0 < S t) :
    ∀ t, 0 ≤ t →
      I t ≤ S 0 + I 0 - (γ / β) * (1 + Real.log (β * S 0 / γ)) ∧
      (I t = S 0 + I 0 - (γ / β) * (1 + Real.log (β * S 0 / γ)) ↔ S t = γ / β) := by
  intro t ht
  have hS0 := hpos 0 le_rfl
  have hR0 : 0 < β * S 0 / γ := by positivity
  have hratio : S 0 / (β * S 0 / γ) = γ / β := by
    field_simp
  have hinv := sir_first_integral hβ S I hS hI hpos t ht
  have key := sir_peak_from_invariant (T₀ := S 0) (I₀ := I 0) (R₀ := β * S 0 / γ) (T := S t)
    (I := I t) hS0 hR0 (hpos t ht) (by rw [hratio]; exact hinv)
  rw [hratio] at key
  exact key

/-- **Attainment of the SIR ceiling at `t = 0`.** Under the hypotheses of `sir_peak_infected_ode`,
`I(0)` equals the ceiling iff `R₀ = 1`, i.e. `β S(0) = γ`. (Attainment at a later time requires
`S(t) = γ/β` for some `t > 0` by `sir_peak_infected_ode`; it is not proved here.) -/
theorem sir_ceiling_at_zero_iff {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (S I : ℝ → ℝ)
    (hS : ∀ t, 0 ≤ t → HasDerivAt S (-β * S t * I t) t)
    (hI : ∀ t, 0 ≤ t → HasDerivAt I (β * S t * I t - γ * I t) t)
    (hpos : ∀ t, 0 ≤ t → 0 < S t) :
    I 0 = S 0 + I 0 - (γ / β) * (1 + Real.log (β * S 0 / γ)) ↔ β * S 0 = γ := by
  rw [(sir_peak_infected_ode hβ hγ S I hS hI hpos 0 le_rfl).2]
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-! ## Michaelis–Menten exposure from the ODE -/

/-- **Finite-time Michaelis–Menten exposure from the ODE.** If `C' = -V C/(K + C)` on `[0, ∞)`
with `V, K > 0` and `C ≥ 0`, then for every `T ≥ 0`,
`∫₀ᵀ C = (K (C(0) - C(T)) + (C(0)² - C(T)²)/2) / V`. -/
theorem mm_auc_finite_time {V K : ℝ} (hV : 0 < V) (hK : 0 < K) (C : ℝ → ℝ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (-V * C t / (K + C t)) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ C t)
    (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, C t = (K * (C 0 - C T) + (C 0 ^ 2 - C T ^ 2) / 2) / V := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt
      (fun s => (K * (C 0 - C s) + (C 0 ^ 2 - C s ^ 2) / 2) / V) (C x) x := by
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    have h1 := hC x hx.1
    have h2 := ((h1.const_sub (C 0)).const_mul K).add (((h1.pow 2).const_sub (C 0 ^ 2)).div_const 2)
    have h3 := h2.div_const V
    convert h3 using 1
    have hKC : K + C x ≠ 0 := by have := hnn x hx.1; positivity
    have hV' : V ≠ 0 := hV.ne'
    field_simp
    ring
  have hcont : ContinuousOn C (Set.uIcc (0 : ℝ) T) := by
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    exact (hC x hx.1).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)]
  simp only [sub_self, mul_zero,
    zero_div, add_zero, sub_zero]

/-- **Total Michaelis–Menten exposure.** Under the hypotheses of `mm_auc_finite_time`, and the
additional (modelling) hypothesis that `C(t) → 0` as `t → ∞`, the exposure `∫₀ᵀ C` converges to
`(C₀/V)(K + C₀/2)` where `C₀ = C(0)`. -/
theorem mm_auc_total {V K : ℝ} (hV : 0 < V) (hK : 0 < K) (C : ℝ → ℝ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (-V * C t / (K + C t)) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ C t)
    (hlim : Filter.Tendsto C Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun T => ∫ t in (0 : ℝ)..T, C t) Filter.atTop
      (nhds ((C 0 / V) * (K + C 0 / 2))) := by
  have hlim2 : Filter.Tendsto (fun T => (K * (C 0 - C T) + (C 0 ^ 2 - C T ^ 2) / 2) / V)
      Filter.atTop (nhds ((K * (C 0 - 0) + (C 0 ^ 2 - 0 ^ 2) / 2) / V)) := by
    have h1 := (tendsto_const_nhds (x := C 0)).sub hlim
    have h2 := (hlim.pow 2)
    exact (((h1.const_mul K).add (((tendsto_const_nhds (x := C 0 ^ 2)).sub h2).div_const 2)).div_const V)
  have heq : (K * (C 0 - 0) + (C 0 ^ 2 - 0 ^ 2) / 2) / V = (C 0 / V) * (K + C 0 / 2) := by
    field_simp
    ring
  rw [heq] at hlim2
  refine hlim2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
  exact (mm_auc_finite_time hV hK C hC hnn T hT).symm

/-! ## Moran birth–death chain -/

/-- Probability that the number of mutants goes from `i` to `i + 1` in one Moran step
(`N` individuals, mutant fitness `r`, wild type fitness `1`): a mutant is chosen to reproduce
with probability `r i / (r i + N - i)` and a wild-type individual is replaced with probability
`(N - i)/N`. -/
noncomputable def moranUp (r : ℝ) (N i : ℕ) : ℝ :=
  r * i * ((N : ℝ) - i) / ((r * i + ((N : ℝ) - i)) * N)

/-- Probability that the number of mutants goes from `i` to `i - 1` in one Moran step. -/
noncomputable def moranDown (r : ℝ) (N i : ℕ) : ℝ :=
  ((N : ℝ) - i) * i / ((r * i + ((N : ℝ) - i)) * N)

lemma moranUp_eq (r : ℝ) (N i : ℕ) : moranUp r N i = r * moranDown r N i := by
  unfold moranUp moranDown
  ring

lemma moranDown_pos {r : ℝ} (hr : 0 < r) {N i : ℕ} (hi0 : 0 < i) (hiN : i < N) :
    0 < moranDown r N i := by
  unfold moranDown
  have hi : (0 : ℝ) < i := by exact_mod_cast hi0
  have hNi : (0 : ℝ) < (N : ℝ) - i := by
    have : (i : ℝ) < N := by exact_mod_cast hiN
    linarith
  have hN : (0 : ℝ) < N := by
    have : (i : ℝ) < N := by exact_mod_cast hiN
    linarith
  positivity

/-- The first-step (harmonicity) equation of the Moran chain at interior state `i`:
`x i = P(i→i+1) x(i+1) + P(i→i-1) x(i-1) + P(stay) x i`. -/
def MoranFirstStep (r : ℝ) (N : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ i, 0 < i → i < N →
    x i = moranUp r N i * x (i + 1) + moranDown r N i * x (i - 1) +
      (1 - moranUp r N i - moranDown r N i) * x i

lemma firstStep_iff {r : ℝ} (hr : 0 < r) {N : ℕ} (x : ℕ → ℝ) {i : ℕ} (hi0 : 0 < i) (hiN : i < N) :
    (x i = moranUp r N i * x (i + 1) + moranDown r N i * x (i - 1) +
      (1 - moranUp r N i - moranDown r N i) * x i) ↔
    r * (x (i + 1) - x i) = x i - x (i - 1) := by
  have hc := moranDown_pos hr hi0 hiN
  rw [moranUp_eq]
  set c := moranDown r N i
  constructor
  · intro h
    have : c * (r * (x (i + 1) - x i) - (x i - x (i - 1))) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hc.ne'
    linarith
  · intro h
    have : c * (r * (x (i + 1) - x i)) = c * (x i - x (i - 1)) := by rw [h]
    linarith

/-- Partial geometric sums `s i = ∑_{j<i} r^{-j}`. -/
noncomputable def moranS (r : ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, (r⁻¹) ^ j

/-- A solution of the first-step equations vanishing at `0` is a multiple of `moranS`. -/
lemma moran_solution_form {r : ℝ} (hr : 0 < r) {N : ℕ} (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hstep : MoranFirstStep r N x) : ∀ i, i ≤ N → x i = x 1 * moranS r i := by
  have key : ∀ i, i + 1 ≤ N → x i = x 1 * moranS r i ∧ x (i + 1) = x 1 * moranS r (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [moranS, hx0]
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨h2, ?_⟩
      have hdiff := (firstStep_iff hr x (i := i + 1) (by omega) (by omega)).mp (hstep _ (by omega) (by omega))
      simp only [Nat.add_sub_cancel] at hdiff
      have hS2 : moranS r (i + 2) = moranS r (i + 1) + (r⁻¹) ^ (i + 1) := by
        unfold moranS; rw [Finset.sum_range_succ]
      have hS1 : moranS r (i + 1) = moranS r i + (r⁻¹) ^ i := by
        unfold moranS; rw [Finset.sum_range_succ]
      have hr0 : r ≠ 0 := hr.ne'
      have : x (i + 1 + 1) = x (i + 1) + (x (i + 1) - x i) / r := by
        field_simp; linarith
      rw [this, h1, h2, hS2]
      have hS1' : moranS r (i + 1) - moranS r i = (r⁻¹) ^ i := by linarith
      calc x 1 * moranS r (i + 1) + (x 1 * moranS r (i + 1) - x 1 * moranS r i) / r
          = x 1 * (moranS r (i + 1) + (moranS r (i + 1) - moranS r i) / r) := by ring
        _ = x 1 * (moranS r (i + 1) + (r⁻¹) ^ (i + 1)) := by
          rw [hS1', pow_succ]; field_simp
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [moranS, hx0]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (key j hi).2

lemma moranS_pos {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N) : 0 < moranS r N :=
  Finset.sum_pos (fun j _ => pow_pos (inv_pos.mpr hr) j) ⟨0, Finset.mem_range.mpr hN⟩

/-- `moranFix` satisfies the first-step equations of the Moran chain. -/
lemma moranFix_firstStep {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
    MoranFirstStep r N (moranFix r N) := by
  intro i hi0 hiN
  have h := (moranFix_harmonic hN hr).2.2 i hi0 hiN
  refine (firstStep_iff hr (moranFix r N) hi0 hiN).mpr ?_
  have hr1 : r + 1 ≠ 0 := by positivity
  field_simp at h
  linarith

/-- **Moran fixation probability is the unique solution of the first-step equations.**
For `N ≥ 1` and `r > 0`, `moranFix r N` satisfies the boundary conditions `x 0 = 0`, `x N = 1`
and the first-step equations of the Moran birth–death chain
(`x i = P(i→i+1) x(i+1) + P(i→i-1) x(i-1) + P(stay) x i`, `0 < i < N`), and every `x : ℕ → ℝ`
satisfying them agrees with `moranFix r N` on `{0, …, N}`. -/
theorem moran_fixation_unique {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
    (moranFix r N 0 = 0 ∧ moranFix r N N = 1 ∧ MoranFirstStep r N (moranFix r N)) ∧
    ∀ x : ℕ → ℝ, x 0 = 0 → x N = 1 → MoranFirstStep r N x →
      ∀ i, i ≤ N → x i = moranFix r N i := by
  have hfix := moranFix_harmonic hN hr
  refine ⟨⟨hfix.1, hfix.2.1, moranFix_firstStep hN hr⟩, ?_⟩
  intro x hx0 hxN hxs i hi
  have hfx := moran_solution_form hr x hx0 hxs
  have hfm := moran_solution_form hr (moranFix r N) hfix.1 (moranFix_firstStep hN hr)
  have hSpos := moranS_pos hr hN
  have h1 : x 1 * moranS r N = 1 := by rw [← hfx N le_rfl]; exact hxN
  have h2 : moranFix r N 1 * moranS r N = 1 := by rw [← hfm N le_rfl]; exact hfix.2.1
  have h12 : x 1 = moranFix r N 1 := by
    have : (x 1 - moranFix r N 1) * moranS r N = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hSpos.ne'
    linarith
  rw [hfx i hi, hfm i hi, h12]

end Formal.Biophysics.ViralMoran
