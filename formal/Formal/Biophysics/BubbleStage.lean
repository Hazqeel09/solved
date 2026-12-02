import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Acoustic Bubble Minnaert Resonance, Selective Rupture, and Stage-Structured Leslie Leverage

Five exact acoustics and stage-structured population-dynamics theorems:
1. `minnaert_resonance_law`: Exact Minnaert inverse-radius resonance `f_M(R) * R = C_M` and
   bijective swept frequency band `[C_M / R_max, C_M / R_min]` for cavity radii `[R_min, R_max]`.
2. `cavity_off_res_safety`: Linearized Rayleigh-Plesset harmonic magnification
   `H(f, f₀, ζ) = 1 / √((1 - (f/f₀)^2)^2 + (2 ζ f/f₀)^2)` equals `1 / (2 ζ)` at resonance and
   decays quadratically as `≤ 1 / (k^2 - 1)` for larger off-resonance cavities `R ≥ k R_res` (`k > 1`).
3. `leslie_net_reprod_r0`: Exact stage-structured net reproduction number
   `R₀ = F * (∏_j s_j) / (1 - s_A)`, collapse criterion `R₀ < 1`, and linear juvenile-mortality scaling.
4. `juvenile_vs_adult_elast`: Exact elasticity ratio `E_J / E_A = (1 - s_A) / s_A`, proving the
   sharp phase transition at `s_A = 1/2` between juvenile-survival and adult-survival leverage.
5. `leslie_growth_monotone`: Strict monotonicity of the Euler-Lotka function `Φ(λ) = ∑_a c_a λ^(-a)`,
   proving `λ₁ < 1 ↔ R₀ = Φ(1) < 1` and `1 < λ₁ ↔ 1 < R₀`.
-/

namespace Formal.Biophysics.BubbleStage

open scoped BigOperators

/-- **Theorem 1 (Minnaert 1933 Acoustic Bubble Resonance & Swept Frequency Band).**
For polytropic index `γ > 0`, ambient pressure `P₀ > 0`, and liquid density `ρ > 0`, define
`C_M = √(3 γ P₀ / ρ) / (2 π)` and `f_M(R) = C_M / R`.
(a) `0 < C_M` and `f_M(R) * R = C_M` for every `R > 0`;
(b) For target radius interval `0 < R_min ≤ R_max`, `R ∈ [R_min, R_max]` iff
    `f_M(R) ∈ [C_M / R_max, C_M / R_min]`. -/
theorem minnaert_resonance_law {γ P₀ ρ Rmin Rmax R : ℝ}
    (hγ : 0 < γ) (hP : 0 < P₀) (hρ : 0 < ρ) (hRmin : 0 < Rmin) (hRle : Rmin ≤ Rmax) (hR : 0 < R) :
    let CM : ℝ := Real.sqrt (3 * γ * P₀ / ρ) / (2 * Real.pi)
    let fM : ℝ → ℝ := fun r => CM / r
    0 < CM ∧ fM R * R = CM ∧
      ((Rmin ≤ R ∧ R ≤ Rmax) ↔ (fM Rmax ≤ fM R ∧ fM R ≤ fM Rmin)) := by
  intro CM fM
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrad : 0 < 3 * γ * P₀ / ρ := by positivity
  have hCM : 0 < CM := by
    dsimp [CM]; exact div_pos (Real.sqrt_pos.mpr hrad) (by positivity)
  have hRmax : 0 < Rmax := by linarith
  refine ⟨hCM, by dsimp [fM]; exact div_mul_cancel₀ CM (ne_of_gt hR), ?_⟩
  dsimp [fM]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨div_le_div_of_nonneg_left (le_of_lt hCM) hR h2,
      div_le_div_of_nonneg_left (le_of_lt hCM) hRmin h1⟩
  · rintro ⟨h1, h2⟩
    have ha : CM * Rmin ≤ CM * R := by
      have := (div_le_div_iff₀ hR hRmin).mp h2; linarith
    have hb : CM * R ≤ CM * Rmax := by
      have := (div_le_div_iff₀ hRmax hR).mp h1; linarith
    exact ⟨le_of_mul_le_mul_left ha hCM, le_of_mul_le_mul_left hb hCM⟩

/-- **Theorem 2 (Selective Resonance Amplification vs. Large-Cavity Off-Resonance Safety).**
Define the linearized Rayleigh–Plesset cavity strain magnification
`H(r, ζ) = 1 / √((1 - r^2)^2 + (2 ζ r)^2)` where `r = f / f₀ > 0` and damping `ζ > 0`.
(a) At exact resonance (`r = 1`), `H(1, ζ) = 1 / (2 ζ)`.
(b) For any large off-resonance cavity with `r ≥ k > 1` (i.e. `R ≥ k R_res`),
    `H(r, ζ) ≤ 1 / (k^2 - 1)` (quadratic off-resonance safety attenuation). -/
theorem cavity_off_res_safety {r ζ k : ℝ} (hζ : 0 < ζ) (hk : 1 < k) :
    let H : ℝ → ℝ := fun x => 1 / Real.sqrt ((1 - x ^ 2) ^ 2 + (2 * ζ * x) ^ 2)
    H 1 = 1 / (2 * ζ) ∧ (k ≤ r → H r ≤ 1 / (k ^ 2 - 1)) := by
  intro H
  refine ⟨?_, ?_⟩
  · dsimp [H]
    have hsimp : (1 - (1 : ℝ) ^ 2) ^ 2 + (2 * ζ * 1) ^ 2 = (2 * ζ) ^ 2 := by ring
    rw [hsimp, Real.sqrt_sq (by linarith)]
  · intro hkr
    dsimp [H]
    have hk2 : 0 < k ^ 2 - 1 := by nlinarith
    have hr2 : k ^ 2 - 1 ≤ r ^ 2 - 1 := by nlinarith
    have hsq : (k ^ 2 - 1) ^ 2 ≤ (1 - r ^ 2) ^ 2 + (2 * ζ * r) ^ 2 := by
      have h1 : (k ^ 2 - 1) ^ 2 ≤ (r ^ 2 - 1) ^ 2 := pow_le_pow_left₀ (le_of_lt hk2) hr2 2
      have h2 : (r ^ 2 - 1) ^ 2 = (1 - r ^ 2) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * ζ * r)]
    have hrt : k ^ 2 - 1 ≤ Real.sqrt ((1 - r ^ 2) ^ 2 + (2 * ζ * r) ^ 2) := by
      calc k ^ 2 - 1 = Real.sqrt ((k ^ 2 - 1) ^ 2) := (Real.sqrt_sq (le_of_lt hk2)).symm
        _ ≤ Real.sqrt ((1 - r ^ 2) ^ 2 + (2 * ζ * r) ^ 2) := Real.sqrt_le_sqrt hsq
    exact one_div_le_one_div_of_le hk2 hrt

/-- **Theorem 3 (Stage-Structured Leslie Net Reproduction Number & Juvenile-Mortality Scaling).**
For `m` juvenile stages with survivals `s : Fin m → ℝ` (`0 < s j`), adult survival `sA ∈ [0, 1)`,
and fecundity `F > 0`, define `R₀(s, sA, F) = F * (∏ j, s j) / (1 - sA)`.
(a) Collapse criterion: `R₀ < 1 ↔ F * (∏ j, s j) < 1 - sA`.
(b) Reducing any single juvenile stage `j₀` by mortality factor `1 - μ` (`0 ≤ μ ≤ 1`) reduces `R₀`
    by the exact linear factor `1 - μ`. -/
theorem leslie_net_reprod_r0 {m : ℕ} (s : Fin m → ℝ) {sA F μ : ℝ}
    (hsA1 : sA < 1) (j₀ : Fin m) :
    let R0 : (Fin m → ℝ) → ℝ := fun sv => F * (∏ j : Fin m, sv j) / (1 - sA)
    let sMod : Fin m → ℝ := Function.update s j₀ ((1 - μ) * s j₀)
    (R0 s < 1 ↔ F * (∏ j : Fin m, s j) < 1 - sA) ∧
      R0 sMod = (1 - μ) * R0 s := by
  intro R0 sMod
  have h1sA : 0 < 1 - sA := sub_pos.mpr hsA1
  refine ⟨div_lt_one h1sA, ?_⟩
  dsimp [R0, sMod]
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

/-- **Theorem 4 (Exact Juvenile vs. Adult Survival Elasticity Phase Transition at `s_A = 1/2`).**
For `R₀ = F * S_J / (1 - s_A)` (`s_A ∈ (0, 1)`), the juvenile survival elasticity is `E_J = 1`
and the adult survival elasticity is `E_A = s_A / (1 - s_A)`.
(a) Exact ratio `E_J / E_A = (1 - s_A) / s_A`;
(b) `E_A < E_J ↔ s_A < 1 / 2` and `E_J < E_A ↔ 1 / 2 < s_A`. -/
theorem juvenile_vs_adult_elast {sA : ℝ} (hsA0 : 0 < sA) (hsA1 : sA < 1) :
    let EJ : ℝ := 1
    let EA : ℝ := sA / (1 - sA)
    EJ / EA = (1 - sA) / sA ∧ (EA < EJ ↔ sA < 1 / 2) ∧ (EJ < EA ↔ 1 / 2 < sA) := by
  intro EJ EA
  have h1sA : 0 < 1 - sA := sub_pos.mpr hsA1
  refine ⟨by dsimp [EJ, EA]; field_simp [ne_of_gt hsA0, ne_of_gt h1sA], ?_, ?_⟩
  · dsimp [EJ, EA]
    rw [div_lt_one h1sA]
    constructor <;> intro h <;> linarith
  · dsimp [EJ, EA]
    rw [one_lt_div h1sA]
    constructor <;> intro h <;> linarith

/-- **Theorem 5 (Euler–Lotka Characteristic Equation Monotonicity & Growth-Rate Sign Law).**
For nonnegative net fertility weights `c : Fin n → ℝ` with at least one strictly positive weight
`c a₀ > 0`, define the Euler–Lotka function `Φ(lam) = ∑ a : Fin n, c a / lam ^ (a.val + 1)`
for `lam > 0`. Then `Φ` is strictly decreasing on `(0, ∞)`; consequently, for any root `λ₁ > 0`
satisfying `Φ(λ₁) = 1`, `λ₁ < 1 ↔ Φ(1) < 1` and `1 < λ₁ ↔ 1 < Φ(1)`. -/
theorem leslie_growth_monotone {n : ℕ} (c : Fin n → ℝ) (hc_nn : ∀ a, 0 ≤ c a)
    (a₀ : Fin n) (ha₀ : 0 < c a₀) :
    let Φ : ℝ → ℝ := fun x => ∑ a : Fin n, c a / x ^ (a.val + 1)
    (∀ x y : ℝ, 0 < x → x < y → Φ y < Φ x) ∧
      (∀ lam : ℝ, 0 < lam → Φ lam = 1 → (lam < 1 ↔ Φ 1 < 1) ∧ (1 < lam ↔ 1 < Φ 1)) := by
  intro Φ
  have hanti : ∀ x y : ℝ, 0 < x → x < y → Φ y < Φ x := by
    intro x y hx hxy
    have hy : 0 < y := by linarith
    dsimp [Φ]
    apply Finset.sum_lt_sum
    · intro a _
      have hpow : x ^ (a.val + 1) ≤ y ^ (a.val + 1) :=
        pow_le_pow_left₀ (le_of_lt hx) (le_of_lt hxy) (a.val + 1)
      exact div_le_div_of_nonneg_left (hc_nn a) (pow_pos hx _) hpow
    · refine ⟨a₀, Finset.mem_univ a₀, ?_⟩
      have hpow : x ^ (a₀.val + 1) < y ^ (a₀.val + 1) :=
        pow_lt_pow_left₀ hxy (le_of_lt hx) (Nat.succ_ne_zero a₀.val)
      exact div_lt_div_of_pos_left ha₀ (pow_pos hx _) hpow
  refine ⟨hanti, ?_⟩
  intro lam hlam hroot
  constructor
  · constructor
    · intro hlt
      have := hanti lam 1 hlam hlt
      linarith
    · intro hlt
      rcases lt_trichotomy lam 1 with h1 | rfl | h1
      · exact h1
      · linarith
      · have := hanti 1 lam zero_lt_one h1
        linarith
  · constructor
    · intro hgt
      have := hanti 1 lam zero_lt_one hgt
      linarith
    · intro hgt
      rcases lt_trichotomy lam 1 with h1 | rfl | h1
      · have := hanti lam 1 hlam h1
        linarith
      · linarith
      · exact h1

end Formal.Biophysics.BubbleStage
