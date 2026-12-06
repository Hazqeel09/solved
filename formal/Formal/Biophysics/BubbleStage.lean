import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Minnaert bubble resonance, a damped-oscillator magnification bound, Leslie `R₀`, and Euler–Lotka

Two unrelated topics share this module.

Part A (acoustics; Minnaert 1933).  Modelling assumptions (taken as definitions, not derived here):
the bubble is a spherical gas cavity of equilibrium radius `R`, gas pressure `P₀`, polytropic law
`p V^γ = const`, surface tension and viscosity neglected, liquid incompressible with density `ρ`.
The effective radial mass of the liquid is `m = 4 π ρ R³` (kinetic energy of the radial flow
`ṙ = R² Ṙ / r²`; the integral is not formalized).
* `minnaert_stiffness_derivative`: `p'(0) = -3γP₀/R` for the polytropic pressure.
* `minnaert_wall_force_derivative`: the wall force `4π(R+x)²(p(x)-P₀)` (ambient pressure `P₀`)
  has derivative `-12πγP₀R` at `0`, i.e. stiffness `k = 12πγP₀R`.
* `minnaert_frequency`: any `k` with `HasDerivAt wallForce (-k) 0` and `m = 4πρR³` give
  `√(k/m)/(2π) = C_M / R`, `C_M = √(3γP₀/ρ)/(2π)`.  Derived: `k` and the frequency algebra.
  Assumed: wall force = area × pressure excess, `m = 4πρR³`, undamped linear oscillator `ω² = k/m`.
* `minnaert_sweep_band`: the map `R ↦ C_M / R` is a bijection `[Rmin,Rmax] → [C_M/Rmax, C_M/Rmin]`.
* `magnification_bounds`: for the damped-oscillator magnification factor `H`, `H(1) = 1/(2ζ)` and
  `H(r) ≤ 1/(k²-1)` for `r ≥ k > 1`; `drive_ratio_of_radius` links `r ≥ k` to `R ≥ k R_res`.

Part B (stage-structured demography; Leslie 1945, Caswell 2001).
* `leslie_r0_geometric`: `R₀ = ∑_t F S_J s_A^t = F S_J / (1 - s_A)` (`0 ≤ s_A < 1`).
* `leslie_r0_juvenile_scaling`: scaling one juvenile survival by `1-μ` scales `R₀` by `1-μ`.
* `r0_elasticities`: elasticities (defined by `x/R₀ · dR₀/dx`) are `1` (juvenile) and `s_A/(1-s_A)`
  (adult); they are equal exactly at `s_A = 1/2`.
* `euler_lotka_root`: unique positive root of the Euler–Lotka function and the sign law.
-/

namespace Formal.Biophysics.BubbleStage

open scoped BigOperators
open Real

/-- Minnaert constant `C_M = √(3 γ P₀ / ρ) / (2π)`. -/
noncomputable def CM (γ P₀ ρ : ℝ) : ℝ := Real.sqrt (3 * γ * P₀ / ρ) / (2 * Real.pi)

/-- Polytropic gas pressure as a function of wall displacement `x` from equilibrium radius `R`:
`p(x) = P₀ (V₀/V(x))^γ = P₀ (1 + x/R)^(-3γ)` since `V ∝ (R+x)³`. -/
noncomputable def gasPressure (γ P₀ R x : ℝ) : ℝ := P₀ * (1 + x / R) ^ (-(3 * γ))

/-- The pressure gradient at equilibrium: `p'(0) = -3 γ P₀ / R`. -/
theorem minnaert_stiffness_derivative {γ P₀ R : ℝ} (hR : 0 < R) :
    HasDerivAt (gasPressure γ P₀ R) (-(3 * γ * P₀ / R)) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x / R) (1 / R) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).div_const R).const_add 1
  have h2 := (h1.rpow_const (p := -(3 * γ)) (Or.inl (by norm_num))).const_mul P₀
  unfold gasPressure
  refine h2.congr_deriv ?_
  simp only [zero_div, add_zero, Real.one_rpow, mul_one]
  field_simp

/-- Force on the bubble wall at displacement `x`: wall area `4π(R+x)²` times the pressure excess
`p(x) - P₀` over the ambient pressure `P₀` (modelling assumption: ambient pressure equals the
equilibrium gas pressure, no surface tension). -/
noncomputable def wallForce (γ P₀ R x : ℝ) : ℝ :=
  4 * Real.pi * (R + x) ^ 2 * (gasPressure γ P₀ R x - P₀)

/-- The wall force has slope `-12πγP₀R` at equilibrium (restoring force constant). -/
theorem minnaert_wall_force_derivative {γ P₀ R : ℝ} (hR : 0 < R) :
    HasDerivAt (wallForce γ P₀ R) (-(12 * Real.pi * γ * P₀ * R)) 0 := by
  have hp := (minnaert_stiffness_derivative (γ := γ) (P₀ := P₀) hR).sub_const P₀
  have ha : HasDerivAt (fun x : ℝ => 4 * Real.pi * (R + x) ^ 2)
      (4 * Real.pi * (2 * (R + 0))) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_add R).pow 2
    simpa using this.const_mul (4 * Real.pi)
  have h0 : gasPressure γ P₀ R 0 - P₀ = 0 := by simp [gasPressure]
  have := ha.mul hp
  unfold wallForce
  refine this.congr_deriv ?_
  rw [h0]
  field_simp
  ring

/-- **Minnaert frequency from stiffness and mass.**  For `γ, P₀, ρ, R > 0`, if `k` is the restoring
constant of the wall force (`HasDerivAt (wallForce γ P₀ R) (-k) 0`) and `m = 4πρR³`, then
`k = 12πγP₀R` and `√(k/m)/(2π) = C_M/R`; in particular `f·R = C_M > 0`. -/
theorem minnaert_frequency {γ P₀ ρ R k m : ℝ} (hγ : 0 < γ) (hP : 0 < P₀) (hρ : 0 < ρ)
    (hR : 0 < R) (hk : HasDerivAt (wallForce γ P₀ R) (-k) 0) (hm : m = 4 * Real.pi * ρ * R ^ 3) :
    k = 12 * Real.pi * γ * P₀ * R ∧
    Real.sqrt (k / m) / (2 * Real.pi) = CM γ P₀ ρ / R ∧
    (Real.sqrt (k / m) / (2 * Real.pi)) * R = CM γ P₀ ρ ∧ 0 < CM γ P₀ ρ := by
  have hpi := Real.pi_pos
  have hk' : k = 12 * Real.pi * γ * P₀ * R := by
    have := hk.unique (minnaert_wall_force_derivative (γ := γ) (P₀ := P₀) hR)
    linarith
  subst hm
  rw [hk']
  have hq : (12 * Real.pi * γ * P₀ * R) / (4 * Real.pi * ρ * R ^ 3)
      = (3 * γ * P₀ / ρ) / R ^ 2 := by field_simp; ring
  have hs : Real.sqrt ((3 * γ * P₀ / ρ) / R ^ 2) = Real.sqrt (3 * γ * P₀ / ρ) / R := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hR.le]
  have hf : Real.sqrt ((12 * Real.pi * γ * P₀ * R) / (4 * Real.pi * ρ * R ^ 3)) / (2 * Real.pi)
      = CM γ P₀ ρ / R := by
    rw [hq, hs]; unfold CM; field_simp
  refine ⟨rfl, hf, ?_, ?_⟩
  · rw [hf]; field_simp
  · unfold CM
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)

/-- **Sweep band.**  For `0 < Rmin ≤ Rmax`, `f(R) = C_M/R` is strictly decreasing and maps
`[Rmin, Rmax]` onto `[C_M/Rmax, C_M/Rmin]`: membership is equivalent, and every frequency in the band
is attained at the explicit radius `C_M / f`. -/
theorem minnaert_sweep_band {C Rmin Rmax : ℝ} (hC : 0 < C) (hRmin : 0 < Rmin)
    (hRle : Rmin ≤ Rmax) :
    (∀ R : ℝ, 0 < R → ((Rmin ≤ R ∧ R ≤ Rmax) ↔ (C / Rmax ≤ C / R ∧ C / R ≤ C / Rmin))) ∧
    (∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ → C / R₂ < C / R₁) ∧
    (∀ f : ℝ, C / Rmax ≤ f → f ≤ C / Rmin → (Rmin ≤ C / f ∧ C / f ≤ Rmax) ∧ C / (C / f) = f) := by
  have hRmax : 0 < Rmax := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨div_le_div_of_nonneg_left hC.le hR h2, div_le_div_of_nonneg_left hC.le hRmin h1⟩
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra h; push Not at h
        have := div_lt_div_of_pos_left hC hR h; linarith
      · by_contra h; push Not at h
        have := div_lt_div_of_pos_left hC hRmax h; linarith
  · intro R₁ R₂ h1 h12
    exact div_lt_div_of_pos_left hC h1 h12
  · intro f h1 h2
    have hf : 0 < f := lt_of_lt_of_le (div_pos hC hRmax) h1
    have e : C / (C / f) = f := by field_simp
    refine ⟨⟨?_, ?_⟩, e⟩
    · rw [le_div_iff₀ hf]
      have := (le_div_iff₀ hRmin).mp h2; linarith
    · rw [div_le_iff₀ hf]
      have := (div_le_iff₀ hRmax).mp h1; linarith

/-- Damped-oscillator magnification factor, `r = f/f₀`, damping ratio `ζ`
(steady-state amplitude over static deflection; taken as the definition). -/
noncomputable def mag (ζ r : ℝ) : ℝ := 1 / Real.sqrt ((1 - r ^ 2) ^ 2 + (2 * ζ * r) ^ 2)

/-- `H(1) = 1/(2ζ)` (value at `r = 1`; not claimed to be the maximum) and the bound
`H(r) ≤ 1/(k²-1)` for `r ≥ k > 1`.  The bound is not claimed sharp. -/
theorem magnification_bounds {r ζ k : ℝ} (hζ : 0 < ζ) (hk : 1 < k) :
    mag ζ 1 = 1 / (2 * ζ) ∧ (k ≤ r → mag ζ r ≤ 1 / (k ^ 2 - 1)) := by
  refine ⟨?_, ?_⟩
  · unfold mag
    have : (1 - (1 : ℝ) ^ 2) ^ 2 + (2 * ζ * 1) ^ 2 = (2 * ζ) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by linarith)]
  · intro hkr
    unfold mag
    have hk2 : 0 < k ^ 2 - 1 := by nlinarith
    have hr2 : k ^ 2 - 1 ≤ r ^ 2 - 1 := by nlinarith
    have hsq : (k ^ 2 - 1) ^ 2 ≤ (1 - r ^ 2) ^ 2 + (2 * ζ * r) ^ 2 := by
      have h1 : (k ^ 2 - 1) ^ 2 ≤ (r ^ 2 - 1) ^ 2 := pow_le_pow_left₀ hk2.le hr2 2
      nlinarith [sq_nonneg (2 * ζ * r)]
    have hrt : k ^ 2 - 1 ≤ Real.sqrt ((1 - r ^ 2) ^ 2 + (2 * ζ * r) ^ 2) := by
      calc k ^ 2 - 1 = Real.sqrt ((k ^ 2 - 1) ^ 2) := (Real.sqrt_sq hk2.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt hsq
    exact one_div_le_one_div_of_le hk2 hrt

/-- Link: driving at the resonance frequency `C/R_res` a bubble of radius `R ≥ k R_res` gives
frequency ratio `r = (C/R_res)/(C/R) = R/R_res ≥ k`. -/
theorem drive_ratio_of_radius {C Rres R k : ℝ} (hC : 0 < C) (hRres : 0 < Rres) (hR : 0 < R)
    (hkR : k * Rres ≤ R) : (C / Rres) / (C / R) = R / Rres ∧ k ≤ R / Rres := by
  have e : (C / Rres) / (C / R) = R / Rres := by field_simp
  exact ⟨e, by rw [le_div_iff₀ hRres]; exact hkR⟩

/-- **Leslie `R₀` as a geometric series.**  With juvenile survivals `s : Fin m → ℝ`, adult survival
`0 ≤ sA < 1` and fecundity `F` per adult per step, expected lifetime offspring
`∑_{t≥0} F (∏ s) sA^t` sums to `F (∏ s)/(1 - sA)`; and `R₀ < 1 ↔ F ∏ s < 1 - sA`. -/
theorem leslie_r0_geometric {m : ℕ} (s : Fin m → ℝ) {sA F : ℝ} (h0 : 0 ≤ sA) (h1 : sA < 1) :
    HasSum (fun t : ℕ => F * (∏ j, s j) * sA ^ t) (F * (∏ j, s j) / (1 - sA)) ∧
    (F * (∏ j, s j) / (1 - sA) < 1 ↔ F * (∏ j, s j) < 1 - sA) := by
  refine ⟨?_, div_lt_one (sub_pos.mpr h1)⟩
  have := (hasSum_geometric_of_lt_one h0 h1).mul_left (F * ∏ j, s j)
  simpa [div_eq_mul_inv] using this

/-- Scaling one juvenile survival by `1-μ` scales `R₀` by `1-μ`. -/
theorem leslie_r0_juvenile_scaling {m : ℕ} (s : Fin m → ℝ) {sA F μ : ℝ} (j₀ : Fin m) :
    F * (∏ j, Function.update s j₀ ((1 - μ) * s j₀) j) / (1 - sA)
      = (1 - μ) * (F * (∏ j, s j) / (1 - sA)) := by
  have hprod : ∏ j : Fin m, Function.update s j₀ ((1 - μ) * s j₀) j =
      (1 - μ) * ∏ j : Fin m, s j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ j₀)]
    simp only [Function.update_self]
    have hrest : ∏ j ∈ Finset.univ.erase j₀, Function.update s j₀ ((1 - μ) * s j₀) j =
        ∏ j ∈ Finset.univ.erase j₀, s j :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]; ring
  rw [hprod]; ring

/-- **Elasticities of `R₀ = F S / (1 - sA)`** (`F, S > 0`, `0 < sA < 1`), with elasticity of `R₀`
in `x` defined as `x / R₀ · dR₀/dx`.  Juvenile survival (`S`): `1`.  Adult survival: `sA/(1-sA)`.
The two are equal iff `sA = 1/2`; adult elasticity is smaller below and larger above. -/
theorem r0_elasticities {F S sA : ℝ} (hF : 0 < F) (hS : 0 < S) (h0 : 0 < sA) (h1 : sA < 1) :
    (HasDerivAt (fun x => F * x / (1 - sA)) (F / (1 - sA)) S ∧
      S / (F * S / (1 - sA)) * (F / (1 - sA)) = 1) ∧
    (HasDerivAt (fun a => F * S / (1 - a)) (F * S / (1 - sA) ^ 2) sA ∧
      sA / (F * S / (1 - sA)) * (F * S / (1 - sA) ^ 2) = sA / (1 - sA)) ∧
    (1 / (sA / (1 - sA)) = (1 - sA) / sA) ∧
    (sA / (1 - sA) = 1 ↔ sA = 1 / 2) ∧
    (sA / (1 - sA) < 1 ↔ sA < 1 / 2) ∧ (1 < sA / (1 - sA) ↔ 1 / 2 < sA) := by
  have h1s : 0 < 1 - sA := sub_pos.mpr h1
  have hne : 1 - sA ≠ 0 := h1s.ne'
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simpa [div_eq_mul_inv] using ((hasDerivAt_id S).const_mul F).mul_const (1 - sA)⁻¹
  · field_simp
  · have hd : HasDerivAt (fun a : ℝ => 1 - a) (-1) sA := by simpa using (hasDerivAt_id sA).const_sub 1
    have := (hd.inv hne).const_mul (F * S)
    convert this using 1
    · ext a; simp [div_eq_mul_inv]
    · field_simp
  · field_simp
  · field_simp
  · rw [div_eq_one_iff_eq hne]; constructor <;> intro h <;> linarith
  · rw [div_lt_one h1s]; constructor <;> intro h <;> linarith
  · rw [one_lt_div h1s]; constructor <;> intro h <;> linarith

/-- **Euler–Lotka function.**  For `c : Fin n → ℝ` nonnegative with some `c a₀ > 0`,
`Φ(x) = ∑ c a / x^(a+1)` is strictly decreasing on `(0,∞)`, has a unique root `λ>0` of `Φ(λ) = 1`,
and `λ < 1 ↔ Φ 1 < 1`, `1 < λ ↔ 1 < Φ 1`.  (Identification of `λ` with the dominant eigenvalue
of a Leslie matrix is not formalized.) -/
theorem euler_lotka_root {n : ℕ} (c : Fin n → ℝ) (hc : ∀ a, 0 ≤ c a) (a₀ : Fin n)
    (ha₀ : 0 < c a₀) :
    let Φ : ℝ → ℝ := fun x => ∑ a : Fin n, c a / x ^ (a.val + 1)
    (∀ x y : ℝ, 0 < x → x < y → Φ y < Φ x) ∧
    (∃! lam : ℝ, 0 < lam ∧ Φ lam = 1) ∧
    (∀ lam : ℝ, 0 < lam → Φ lam = 1 → ((lam < 1 ↔ Φ 1 < 1) ∧ (1 < lam ↔ 1 < Φ 1))) := by
  intro Φ
  have hanti : ∀ x y : ℝ, 0 < x → x < y → Φ y < Φ x := by
    intro x y hx hxy
    apply Finset.sum_lt_sum
    · intro a _
      exact div_le_div_of_nonneg_left (hc a) (pow_pos hx _)
        (pow_le_pow_left₀ hx.le hxy.le _)
    · exact ⟨a₀, Finset.mem_univ _, div_lt_div_of_pos_left ha₀ (pow_pos hx _)
        (pow_lt_pow_left₀ hxy hx.le (Nat.succ_ne_zero _))⟩
  have hsign : ∀ lam : ℝ, 0 < lam → Φ lam = 1 →
      ((lam < 1 ↔ Φ 1 < 1) ∧ (1 < lam ↔ 1 < Φ 1)) := by
    intro lam hlam hroot
    refine ⟨⟨fun h => by have := hanti lam 1 hlam h; linarith, fun h => ?_⟩,
      ⟨fun h => by have := hanti 1 lam one_pos h; linarith, fun h => ?_⟩⟩
    · rcases lt_trichotomy lam 1 with h1 | rfl | h1
      · exact h1
      · linarith
      · have := hanti 1 lam one_pos h1; linarith
    · rcases lt_trichotomy lam 1 with h1 | rfl | h1
      · have := hanti lam 1 hlam h1; linarith
      · linarith
      · exact h1
  refine ⟨hanti, ?_, hsign⟩
  -- existence by the intermediate value theorem
  set T : ℝ := ∑ a, c a with hT
  have hTnn : 0 ≤ T := Finset.sum_nonneg fun a _ => hc a
  have hcT : c a₀ ≤ T := Finset.single_le_sum (f := c) (fun a _ => hc a) (Finset.mem_univ a₀)
  set lo : ℝ := min 1 (c a₀) / 2 with hlo
  set hi : ℝ := T + 2 with hhi
  have hlo_pos : 0 < lo := by rw [hlo]; have := lt_min one_pos ha₀; positivity
  have hlo_le1 : lo ≤ 1 := by
    rw [hlo]; have := min_le_left 1 (c a₀); linarith
  have hlo_lt_c : lo < c a₀ := by
    rw [hlo]; have := min_le_right 1 (c a₀); have := lt_min one_pos ha₀; linarith
  have hhi_pos : 0 < hi := by rw [hhi]; linarith
  have hlohi : lo < hi := by
    rw [hhi]; linarith
  have hcont : ContinuousOn Φ (Set.Icc lo hi) := by
    apply continuousOn_finsetSum
    intro a _
    apply ContinuousOn.div continuousOn_const (continuousOn_id.pow _)
    intro x hx; exact (pow_pos (lt_of_lt_of_le hlo_pos hx.1) _).ne'
  have hΦlo : 1 < Φ lo := by
    have h1 : c a₀ / lo ^ (a₀.val + 1) ≤ Φ lo :=
      Finset.single_le_sum (f := fun a => c a / lo ^ (a.val + 1))
        (fun a _ => div_nonneg (hc a) (pow_pos hlo_pos _).le) (Finset.mem_univ a₀)
    have h2 : c a₀ / lo ≤ c a₀ / lo ^ (a₀.val + 1) := by
      apply div_le_div_of_nonneg_left ha₀.le (pow_pos hlo_pos _)
      calc lo ^ (a₀.val + 1) ≤ lo ^ 1 := pow_le_pow_of_le_one hlo_pos.le hlo_le1 (by omega)
        _ = lo := pow_one lo
    have h3 : 1 < c a₀ / lo := by rw [lt_div_iff₀ hlo_pos]; linarith
    linarith
  have hΦhi : Φ hi < 1 := by
    have hhi1 : 1 ≤ hi := by rw [hhi]; linarith
    have h1 : ∀ a : Fin n, c a / hi ^ (a.val + 1) ≤ c a / hi := fun a => by
      apply div_le_div_of_nonneg_left (hc a) hhi_pos
      calc hi = hi ^ 1 := (pow_one hi).symm
        _ ≤ hi ^ (a.val + 1) := pow_le_pow_right₀ hhi1 (by omega)
    have h2 : Φ hi ≤ ∑ a : Fin n, c a / hi := Finset.sum_le_sum fun a _ => h1 a
    have h3 : ∑ a : Fin n, c a / hi = T / hi := by rw [hT, Finset.sum_div]
    have h4 : T / hi < 1 := by rw [div_lt_one hhi_pos]; rw [hhi]; linarith
    linarith
  obtain ⟨lam, hlam, hroot⟩ : (1 : ℝ) ∈ Φ '' Set.Icc lo hi :=
    intermediate_value_Icc' hlohi.le hcont ⟨hΦhi.le, hΦlo.le⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlo_pos hlam.1
  refine ⟨lam, ⟨hlam_pos, hroot⟩, ?_⟩
  rintro y ⟨hy, hyroot⟩
  rcases lt_trichotomy y lam with h | h | h
  · have := hanti y lam hy h; linarith
  · exact h
  · have := hanti lam y hlam_pos h; linarith

end Formal.Biophysics.BubbleStage
