import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Within-Host Antiviral Clearance, SIR Peak Invariant, Michaelis-Menten AUC, and Moran Fixation

Five exact quantitative theorems in mathematical biophysics and population dynamics:
1. `antiviral_r0_clearance`: Effective reproduction clearance `(1 - ε) R_0 < 1 ↔ ε > 1 - 1 / R_0`,
   and strict synergy of independent dual inhibitors `1 - (1 - ε₁)(1 - ε₂) > max(ε₁, ε₂)`.
2. `sir_peak_infected_exact`: Global minimum of `T - (T₀ / R₀) ln T` at `T* = T₀ / R₀`, proving
   the exact Kermack-McKendrick peak-infected ceiling `I ≤ T₀ + I₀ - (T₀ / R₀)(1 + ln R₀)`.
3. `mm_auc_superproportional`: Exact closed-form Michaelis-Menten exposure
   `AUC(C₀) = (C₀ / V_max)(K_m + C₀ / 2)` obeys strict super-proportionality
   `AUC(α C₀) - α AUC(C₀) = α (α - 1) C₀^2 / (2 V_max) > 0` for `α > 1`.
4. `moran_fixation_exact`: Exact harmonic birth-death fixation probability
   `ρ_i = (1 - r^(-i)) / (1 - r^(-N))` (`r ≠ 1`) and `i / N` (`r = 1`), verifying exact boundary
   conditions and the interior Moran recurrence.
5. `moran_beneficial_limit`: For a beneficial mutant (`r > 1`), single-mutant fixation probability
   `ρ₁(r, N)` strictly exceeds the branching limit `1 - 1/r` and is strictly decreasing in `N ≥ 1`.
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

/-- **Theorem 2 (Exact Kermack–McKendrick SIR Peak-Infected Ceiling).**
For `T₀, R₀, T > 0`, the SIR first integral `T + I - (T₀ / R₀) ln T = T₀ + I₀ - (T₀ / R₀) ln T₀`
enforces `I ≤ T₀ + I₀ - (T₀ / R₀) * (1 + ln R₀)`, with equality iff `T = T₀ / R₀`. -/
theorem sir_peak_infected_exact {T₀ I₀ R₀ T I : ℝ}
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

/-- **Theorem 3 (Nonlinear Michaelis–Menten AUC Exact Super-Proportionality).**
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

/-- Exact Moran birth-death fixation probability starting from `i` mutants in population `N`. -/
noncomputable def moranFix (r : ℝ) (N i : ℕ) : ℝ :=
  if r = 1 then (i : ℝ) / (N : ℝ)
  else (1 - r ^ (-(i : ℤ))) / (1 - r ^ (-(N : ℤ)))

/-- **Theorem 4 (Moran 1958 Exact Birth-Death Fixation Probability).**
For population size `N ≥ 1` and relative fitness `r > 0`, `moranFix r N i` satisfies:
(a) absorbing boundaries `moranFix r N 0 = 0` and `moranFix r N N = 1`;
(b) exact interior harmonic recurrence for every `0 < i < N`:
    `moranFix r N i = (r / (r + 1)) * moranFix r N (i + 1) + (1 / (r + 1)) * moranFix r N (i - 1)`. -/
theorem moran_fixation_exact {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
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

end Formal.Biophysics.ViralMoran
