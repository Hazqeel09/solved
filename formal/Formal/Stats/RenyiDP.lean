import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Formal.Stats.Divergence

/-!
# Renyi Divergence, Renyi-DP Composition and Post-Processing, and the Gaussian Mechanism

Definitions (finite spaces). For `α > 1` and mass functions `p, q` on a finite type with
`q` of full support, the Renyi sum is `S_α(p‖q) = ∑ p x (p x / q x)^(α-1)`
(`= ∑ p^α q^(1-α)`) and the Renyi divergence is `D_α(p‖q) = log S_α(p‖q) / (α - 1)`.

Proved here:

* `renyiDiv_prod`, `renyiDiv_iid`: additivity on product (non-adaptive) mechanisms;
* `rdp_adaptive_composition`: two-fold adaptive composition (Mironov 2017);
* `rdp_postprocessing`: data processing for a finite Markov kernel (Mironov 2017),
  by Jensen's inequality;
* `rdp_order_monotone`: `D_α` is nondecreasing in `α`;
* `gaussian_rdp_exact`: the Renyi divergence between `N(μ₁, v)` and `N(μ₂, v)` equals
  `α (μ₁ - μ₂)² / (2 v)`, computed from Mathlib's Gaussian density and its integral.

The remaining theorems (`gaussian_rdp_formula_strictAnti`, `rdp_budget_sum_le`,
`conversion_bound_min`, `noise_variance_floor_iff`) are arithmetic consequences. The conversion of
RDP to `(ε, δ)`-DP is not formalized.
-/

namespace Formal.Stats.RenyiDP

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Solved.Stats

/-! ### Renyi divergence on finite spaces -/

/-- Renyi sum `S_α(p‖q) = ∑ x, p x * (p x / q x)^(α - 1)`. -/
noncomputable def renyiSum {ι : Type*} [Fintype ι] (a : ℝ) (p q : ι → ℝ) : ℝ :=
  ∑ x, p x * (p x / q x) ^ (a - 1)

/-- Renyi divergence `D_α(p‖q) = log S_α(p‖q) / (α - 1)`. -/
noncomputable def renyiDiv {ι : Type*} [Fintype ι] (a : ℝ) (p q : ι → ℝ) : ℝ :=
  Real.log (renyiSum a p q) / (a - 1)

theorem renyiSum_nonneg {ι : Type*} [Fintype ι] (a : ℝ) {p q : ι → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) : 0 ≤ renyiSum a p q :=
  Finset.sum_nonneg fun x _ =>
    mul_nonneg (hp x) (Real.rpow_nonneg (div_nonneg (hp x) (hq x)) _)

theorem renyiSum_pos {ι : Type*} [Fintype ι] (a : ℝ) {p q : ι → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hps : ∑ x, p x = 1)
    (hac : ∀ x, 0 < p x → 0 < q x) : 0 < renyiSum a p q := by
  have hex : ∃ x, 0 < p x := by
    by_contra h
    push Not at h
    have : ∑ x, p x = 0 :=
      Finset.sum_eq_zero fun x _ => le_antisymm (h x) (hp x)
    linarith
  obtain ⟨x0, hx0⟩ := hex
  refine Finset.sum_pos' (fun x _ => mul_nonneg (hp x)
    (Real.rpow_nonneg (div_nonneg (hp x) (hq x)) _)) ⟨x0, Finset.mem_univ _, ?_⟩
  exact mul_pos hx0 (Real.rpow_pos_of_pos (div_pos hx0 (hac x0 hx0)) _)

/-! ### Tensorization (non-adaptive composition) -/

theorem renyiSum_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ℝ)
    {p₁ q₁ : ι → ℝ} {p₂ q₂ : κ → ℝ}
    (hp₁ : ∀ x, 0 ≤ p₁ x) (hq₁ : ∀ x, 0 ≤ q₁ x)
    (hp₂ : ∀ x, 0 ≤ p₂ x) (hq₂ : ∀ x, 0 ≤ q₂ x) :
    renyiSum a (fun xy : ι × κ => p₁ xy.1 * p₂ xy.2) (fun xy : ι × κ => q₁ xy.1 * q₂ xy.2) =
      renyiSum a p₁ q₁ * renyiSum a p₂ q₂ := by
  unfold renyiSum
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_div_mul_comm, Real.mul_rpow (div_nonneg (hp₁ x) (hq₁ x)) (div_nonneg (hp₂ y) (hq₂ y))]
  ring

/-- Additivity of the Renyi divergence on products of independent mechanisms' output laws. -/
theorem renyiDiv_prod {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ℝ}
    {p₁ q₁ : ι → ℝ} {p₂ q₂ : κ → ℝ}
    (hp₁ : ∀ x, 0 ≤ p₁ x) (hq₁ : ∀ x, 0 < q₁ x) (hs₁ : ∑ x, p₁ x = 1)
    (hp₂ : ∀ x, 0 ≤ p₂ x) (hq₂ : ∀ x, 0 < q₂ x) (hs₂ : ∑ x, p₂ x = 1) :
    renyiDiv a (fun xy : ι × κ => p₁ xy.1 * p₂ xy.2) (fun xy : ι × κ => q₁ xy.1 * q₂ xy.2) =
      renyiDiv a p₁ q₁ + renyiDiv a p₂ q₂ := by
  unfold renyiDiv
  rw [renyiSum_prod a hp₁ (fun x => (hq₁ x).le) hp₂ (fun x => (hq₂ x).le)]
  have h1 := renyiSum_pos a hp₁ (fun x => (hq₁ x).le) hs₁ (fun x _ => hq₁ x)
  have h2 := renyiSum_pos a hp₂ (fun x => (hq₂ x).le) hs₂ (fun x _ => hq₂ x)
  rw [Real.log_mul h1.ne' h2.ne', add_div]

theorem renyiSum_iid {ι : Type*} [Fintype ι] (a : ℝ) (n : ℕ) {p q : ι → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    renyiSum a (iidLaw n p) (iidLaw n q) = renyiSum a p q ^ n := by
  induction n with
  | zero =>
    unfold renyiSum iidLaw
    simp
  | succ k ih =>
    let e : (Fin (k + 1) → ι) ≃ ι × (Fin k → ι) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun xy => Fin.cons xy.1 xy.2
        left_inv := fun f => by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, g⟩ => by simp }
    have hrew : renyiSum a (iidLaw (k + 1) p) (iidLaw (k + 1) q)
        = renyiSum a (fun xy : ι × (Fin k → ι) => p xy.1 * iidLaw k p xy.2)
                (fun xy : ι × (Fin k → ι) => q xy.1 * iidLaw k q xy.2) := by
      unfold renyiSum
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun ⟨x, g⟩ _ => ?_
      simp [e, iidLaw, Fin.prod_univ_succ]
    rw [hrew, renyiSum_prod a hp hq (iidLaw_nonneg k hp) (iidLaw_nonneg k hq), ih, pow_succ]
    ring

/-- Tensorization: `D_α(p^{⊗n} ‖ q^{⊗n}) = n · D_α(p ‖ q)` (`n`-fold non-adaptive composition of
the same mechanism; valid for every order `α`, `n = 0` included). -/
theorem renyiDiv_iid {ι : Type*} [Fintype ι] {a : ℝ} (n : ℕ) {p q : ι → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) :
    renyiDiv a (iidLaw n p) (iidLaw n q) = (n : ℝ) * renyiDiv a p q := by
  unfold renyiDiv
  rw [renyiSum_iid a n hp (fun x => (hq x).le), Real.log_pow]
  ring

/-! ### Adaptive composition -/

theorem renyiSum_adaptive_le {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ℝ)
    {p₁ q₁ : ι → ℝ} {p₂ q₂ : ι → κ → ℝ} (c : ℝ)
    (hp₁ : ∀ x, 0 ≤ p₁ x) (hq₁ : ∀ x, 0 ≤ q₁ x)
    (hp₂ : ∀ x y, 0 ≤ p₂ x y) (hq₂ : ∀ x y, 0 ≤ q₂ x y)
    (h₂ : ∀ x, renyiSum a (p₂ x) (q₂ x) ≤ c) :
    renyiSum a (fun xy : ι × κ => p₁ xy.1 * p₂ xy.1 xy.2)
        (fun xy : ι × κ => q₁ xy.1 * q₂ xy.1 xy.2) ≤ renyiSum a p₁ q₁ * c := by
  unfold renyiSum at h₂ ⊢
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have hterm : ∀ y, p₁ x * p₂ x y * (p₁ x * p₂ x y / (q₁ x * q₂ x y)) ^ (a - 1) =
      (p₁ x * (p₁ x / q₁ x) ^ (a - 1)) * (p₂ x y * (p₂ x y / q₂ x y) ^ (a - 1)) := by
    intro y
    rw [mul_div_mul_comm,
      Real.mul_rpow (div_nonneg (hp₁ x) (hq₁ x)) (div_nonneg (hp₂ x y) (hq₂ x y))]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h₂ x)
    (mul_nonneg (hp₁ x) (Real.rpow_nonneg (div_nonneg (hp₁ x) (hq₁ x)) _))

/-- Two-fold adaptive composition of Renyi DP (Mironov 2017). The first mechanism has
output laws `p₁, q₁` on neighbouring inputs; for every first output `x` the second mechanism has
output laws `p₂ x, q₂ x`. If `D_α(p₁‖q₁) ≤ ε₁` and `D_α(p₂ x ‖ q₂ x) ≤ ε₂` for every `x`, the
joint output laws `(x, y) ↦ p₁ x * p₂ x y` and `q₁ x * q₂ x y` satisfy
`D_α ≤ ε₁ + ε₂`. All reference laws have full support. -/
theorem rdp_adaptive_composition {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ℝ} (ha : 1 < a)
    {p₁ q₁ : ι → ℝ} {p₂ q₂ : ι → κ → ℝ} {ε₁ ε₂ : ℝ}
    (hp₁ : ∀ x, 0 ≤ p₁ x) (hq₁ : ∀ x, 0 < q₁ x) (hs₁ : ∑ x, p₁ x = 1)
    (hp₂ : ∀ x y, 0 ≤ p₂ x y) (hq₂ : ∀ x y, 0 < q₂ x y) (hs₂ : ∀ x, ∑ y, p₂ x y = 1)
    (hD₁ : renyiDiv a p₁ q₁ ≤ ε₁) (hD₂ : ∀ x, renyiDiv a (p₂ x) (q₂ x) ≤ ε₂) :
    renyiDiv a (fun xy : ι × κ => p₁ xy.1 * p₂ xy.1 xy.2)
        (fun xy : ι × κ => q₁ xy.1 * q₂ xy.1 xy.2) ≤ ε₁ + ε₂ := by
  have hβ : 0 < a - 1 := by linarith
  have hS₁ := renyiSum_pos a hp₁ (fun x => (hq₁ x).le) hs₁ (fun x _ => hq₁ x)
  have hbound : ∀ x, renyiSum a (p₂ x) (q₂ x) ≤ Real.exp ((a - 1) * ε₂) := by
    intro x
    have hSx := renyiSum_pos a (hp₂ x) (fun y => (hq₂ x y).le) (hs₂ x) (fun y _ => hq₂ x y)
    have h := hD₂ x
    unfold renyiDiv at h
    rw [div_le_iff₀ hβ] at h
    exact (Real.log_le_iff_le_exp hSx).mp (by linarith)
  have hjoint := renyiSum_adaptive_le a (Real.exp ((a - 1) * ε₂)) hp₁ (fun x => (hq₁ x).le)
    hp₂ (fun x y => (hq₂ x y).le) hbound
  have hps : ∑ xy : ι × κ, p₁ xy.1 * p₂ xy.1 xy.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hs₂, mul_one]
    exact hs₁
  have hSj := renyiSum_pos a (p := fun xy : ι × κ => p₁ xy.1 * p₂ xy.1 xy.2)
    (q := fun xy : ι × κ => q₁ xy.1 * q₂ xy.1 xy.2)
    (fun xy => mul_nonneg (hp₁ _) (hp₂ _ _)) (fun xy => (mul_pos (hq₁ _) (hq₂ _ _)).le) hps
    (fun xy _ => mul_pos (hq₁ _) (hq₂ _ _))
  have hlog := Real.log_le_log hSj hjoint
  rw [Real.log_mul hS₁.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have h1 : Real.log (renyiSum a p₁ q₁) ≤ ε₁ * (a - 1) := by
    have h := hD₁
    unfold renyiDiv at h
    rwa [div_le_iff₀ hβ] at h
  unfold renyiDiv
  rw [div_le_iff₀ hβ]
  nlinarith

/-! ### Post-processing (data processing inequality) -/

/-- A finite Markov kernel acting on mass functions: `(K · p) y = ∑ x, p x * K x y`. -/
def pushKernel {ι κ : Type*} [Fintype ι] (K : ι → κ → ℝ) (p : ι → ℝ) : κ → ℝ :=
  fun y => ∑ x, p x * K x y

theorem renyiSum_postprocess_le {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ℝ} (ha : 1 < a)
    {p q : ι → ℝ} (K : ι → κ → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hK : ∀ x y, 0 ≤ K x y) (hKs : ∀ x, ∑ y, K x y = 1) :
    renyiSum a (pushKernel K p) (pushKernel K q) ≤ renyiSum a p q := by
  have hβ : 0 < a - 1 := by linarith
  have hq'nn : ∀ y, 0 ≤ pushKernel K q y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hq x).le (hK x y)
  have hp'nn : ∀ y, 0 ≤ pushKernel K p y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hK x y)
  have hkey : ∀ y, pushKernel K p y * (pushKernel K p y / pushKernel K q y) ^ (a - 1) ≤
      ∑ x, K x y * (p x * (p x / q x) ^ (a - 1)) := by
    intro y
    have hRnn : 0 ≤ ∑ x, K x y * (p x * (p x / q x) ^ (a - 1)) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hK x y)
        (mul_nonneg (hp x) (Real.rpow_nonneg (div_nonneg (hp x) (hq x).le) _))
    by_cases h0 : pushKernel K q y = 0
    · have hzero : ∀ x, K x y = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
          mul_nonneg (hq x).le (hK x y))).mp h0
        intro x
        have hx := this x (Finset.mem_univ x)
        rcases mul_eq_zero.mp hx with h | h
        · exact absurd h (hq x).ne'
        · exact h
      have : pushKernel K p y = 0 := by simp [pushKernel, hzero]
      rw [this, zero_mul]
      exact hRnn
    · have hq'pos : 0 < pushKernel K q y := lt_of_le_of_ne (hq'nn y) (Ne.symm h0)
      set Q := pushKernel K q y with hQ
      set w : ι → ℝ := fun x => q x * K x y / Q with hw
      have hw0 : ∀ x ∈ (Finset.univ : Finset ι), 0 ≤ w x := fun x _ =>
        div_nonneg (mul_nonneg (hq x).le (hK x y)) hq'pos.le
      have hw1 : ∑ x, w x = 1 := by
        simp only [hw]
        rw [← Finset.sum_div]
        exact div_self hq'pos.ne'
      set r : ι → ℝ := fun x => p x / q x with hr
      have hr0 : ∀ x ∈ (Finset.univ : Finset ι), 0 ≤ r x := fun x _ =>
        div_nonneg (hp x) (hq x).le
      have hmean : ∑ x, w x * r x = pushKernel K p y / Q := by
        unfold pushKernel
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [hw, hr]
        field_simp [(hq x).ne']
      have hJ := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w r hw0 hw1 hr0
        (p := a) ha.le
      rw [hmean] at hJ
      have hsplit : pushKernel K p y * (pushKernel K p y / Q) ^ (a - 1) =
          Q * (pushKernel K p y / Q) ^ a := by
        have hx : (pushKernel K p y / Q) ^ a =
            (pushKernel K p y / Q) ^ (a - 1) * (pushKernel K p y / Q) := by
          have := Real.rpow_add' (div_nonneg (hp'nn y) hq'pos.le)
            (show a - 1 + 1 ≠ 0 by linarith)
          rw [sub_add_cancel, Real.rpow_one] at this
          exact this
        rw [hx]
        field_simp
      rw [hsplit]
      calc Q * (pushKernel K p y / Q) ^ a ≤ Q * ∑ x, w x * r x ^ a :=
            mul_le_mul_of_nonneg_left hJ hq'pos.le
        _ = ∑ x, K x y * (p x * (p x / q x) ^ (a - 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hx : (p x / q x) ^ a = (p x / q x) ^ (a - 1) * (p x / q x) := by
              have := Real.rpow_add' (div_nonneg (hp x) (hq x).le)
                (show a - 1 + 1 ≠ 0 by linarith)
              rw [sub_add_cancel, Real.rpow_one] at this
              exact this
            simp only [hw, hr]
            rw [hx]
            field_simp [(hq x).ne']
  unfold renyiSum
  calc ∑ y, pushKernel K p y * (pushKernel K p y / pushKernel K q y) ^ (a - 1)
      ≤ ∑ y, ∑ x, K x y * (p x * (p x / q x) ^ (a - 1)) := Finset.sum_le_sum fun y _ => hkey y
    _ = ∑ x, ∑ y, K x y * (p x * (p x / q x) ^ (a - 1)) := Finset.sum_comm
    _ = ∑ x, p x * (p x / q x) ^ (a - 1) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, hKs x, one_mul]

/-- Post-processing (data processing) for Renyi divergence (Mironov 2017): for a finite
Markov kernel `K`, `D_α(K p ‖ K q) ≤ D_α(p ‖ q)`. In particular an `(α, ε)`-RDP mechanism
followed by any (randomized) post-processing stays `(α, ε)`-RDP. -/
theorem rdp_postprocessing {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ℝ} (ha : 1 < a)
    {p q : ι → ℝ} (K : ι → κ → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hs : ∑ x, p x = 1) (hK : ∀ x y, 0 ≤ K x y) (hKs : ∀ x, ∑ y, K x y = 1) :
    renyiDiv a (pushKernel K p) (pushKernel K q) ≤ renyiDiv a p q := by
  have hβ : 0 < a - 1 := by linarith
  have hp'nn : ∀ y, 0 ≤ pushKernel K p y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hK x y)
  have hq'nn : ∀ y, 0 ≤ pushKernel K q y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hq x).le (hK x y)
  have hps' : ∑ y, pushKernel K p y = 1 := by
    unfold pushKernel
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hKs, mul_one]
    exact hs
  have hac : ∀ y, 0 < pushKernel K p y → 0 < pushKernel K q y := by
    intro y hy
    by_contra h
    have h0 : pushKernel K q y = 0 := le_antisymm (not_lt.mp h) (hq'nn y)
    have hzero : ∀ x, K x y = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
        mul_nonneg (hq x).le (hK x y))).mp h0
      intro x
      rcases mul_eq_zero.mp (this x (Finset.mem_univ x)) with h | h
      · exact absurd h (hq x).ne'
      · exact h
    have : pushKernel K p y = 0 := by simp [pushKernel, hzero]
    linarith
  have hS' := renyiSum_pos a hp'nn hq'nn hps' hac
  have hle := renyiSum_postprocess_le ha K hp hq hK hKs
  unfold renyiDiv
  exact div_le_div_of_nonneg_right (Real.log_le_log hS' hle) hβ.le

/-! ### Monotonicity in the order -/

/-- `α ↦ D_α(p‖q)` is nondecreasing on `(1, ∞)` (Jensen / power-mean inequality under `p`). -/
theorem rdp_order_monotone {ι : Type*} [Fintype ι] {a₁ a₂ : ℝ} (h1 : 1 < a₁) (h12 : a₁ ≤ a₂)
    {p q : ι → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) (hs : ∑ x, p x = 1) :
    renyiDiv a₁ p q ≤ renyiDiv a₂ p q := by
  have hb1 : 0 < a₁ - 1 := by linarith
  have hb2 : 0 < a₂ - 1 := by linarith
  set s : ℝ := (a₂ - 1) / (a₁ - 1) with hsdef
  have hs1 : 1 ≤ s := by
    rw [hsdef, le_div_iff₀ hb1]; linarith
  have hS1 := renyiSum_pos a₁ hp (fun x => (hq x).le) hs (fun x _ => hq x)
  have hS2 := renyiSum_pos a₂ hp (fun x => (hq x).le) hs (fun x _ => hq x)
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ p
    (fun x => (p x / q x) ^ (a₁ - 1)) (fun x _ => hp x) hs
    (fun x _ => Real.rpow_nonneg (div_nonneg (hp x) (hq x).le) _) (p := s) hs1
  have hrw : ∀ x, ((p x / q x) ^ (a₁ - 1)) ^ s = (p x / q x) ^ (a₂ - 1) := by
    intro x
    rw [← Real.rpow_mul (div_nonneg (hp x) (hq x).le), hsdef]
    congr 1
    field_simp
  simp_rw [hrw] at hJ
  have hS1' : renyiSum a₁ p q = ∑ x, p x * (p x / q x) ^ (a₁ - 1) := rfl
  have hS2' : renyiSum a₂ p q = ∑ x, p x * (p x / q x) ^ (a₂ - 1) := rfl
  rw [← hS1', ← hS2'] at hJ
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hS1 s) hJ
  rw [Real.log_rpow hS1] at hlog
  unfold renyiDiv
  rw [div_le_div_iff₀ hb1 hb2]
  have : s * Real.log (renyiSum a₁ p q) * (a₁ - 1) = Real.log (renyiSum a₁ p q) * (a₂ - 1) := by
    rw [hsdef]; field_simp
  nlinarith [hlog, hb1]

/-! ### Gaussian mechanism -/

/-- Pointwise identity behind the Gaussian Renyi divergence (completing the square):
`φ_{μ₁,v}(x) · (φ_{μ₁,v}(x) / φ_{μ₂,v}(x))^(α-1) = exp(α(α-1)(μ₁-μ₂)²/(2v)) · φ_{m,v}(x)`
with `m = α μ₁ + (1-α) μ₂`. -/
theorem gaussian_renyi_integrand (a μ₁ μ₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal μ₁ v x * (gaussianPDFReal μ₁ v x / gaussianPDFReal μ₂ v x) ^ (a - 1) =
      Real.exp (a * (a - 1) * (μ₁ - μ₂) ^ 2 / (2 * v)) *
        gaussianPDFReal (a * μ₁ + (1 - a) * μ₂) v x := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hc : 0 < (√(2 * Real.pi * v))⁻¹ := by positivity
  set c : ℝ := (√(2 * Real.pi * v))⁻¹ with hcdef
  have hratio : gaussianPDFReal μ₁ v x / gaussianPDFReal μ₂ v x =
      Real.exp (-(x - μ₁) ^ 2 / (2 * v) - (-(x - μ₂) ^ 2 / (2 * v))) := by
    unfold gaussianPDFReal
    rw [← hcdef, mul_div_mul_left _ _ hc.ne', Real.exp_sub]
  rw [hratio, ← Real.exp_mul]
  unfold gaussianPDFReal
  rw [← hcdef]
  have : Real.exp (-(x - μ₁) ^ 2 / (2 * v)) *
      Real.exp ((-(x - μ₁) ^ 2 / (2 * v) - -(x - μ₂) ^ 2 / (2 * v)) * (a - 1)) =
      Real.exp (a * (a - 1) * (μ₁ - μ₂) ^ 2 / (2 * v)) *
        Real.exp (-(x - (a * μ₁ + (1 - a) * μ₂)) ^ 2 / (2 * v)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  calc c * Real.exp (-(x - μ₁) ^ 2 / (2 * v)) *
        Real.exp ((-(x - μ₁) ^ 2 / (2 * v) - -(x - μ₂) ^ 2 / (2 * v)) * (a - 1))
      = c * (Real.exp (-(x - μ₁) ^ 2 / (2 * v)) *
          Real.exp ((-(x - μ₁) ^ 2 / (2 * v) - -(x - μ₂) ^ 2 / (2 * v)) * (a - 1))) := by ring
    _ = c * (Real.exp (a * (a - 1) * (μ₁ - μ₂) ^ 2 / (2 * v)) *
        Real.exp (-(x - (a * μ₁ + (1 - a) * μ₂)) ^ 2 / (2 * v))) := by rw [this]
    _ = _ := by ring

/-- Renyi divergence of two Gaussians with equal variance, as an integral over `ℝ`:
`∫ φ_{μ₁,v}(x) (φ_{μ₁,v}(x)/φ_{μ₂,v}(x))^(α-1) dx` equals `exp(α(α-1)(μ₁-μ₂)²/(2v))`, hence
`D_α(N(μ₁, v) ‖ N(μ₂, v)) = log(∫ …)/(α-1) = α (μ₁ - μ₂)² / (2 v)` for `α > 1`, `v ≠ 0`
(`v` is the variance `σ²`). Proof: complete the square (`gaussian_renyi_integrand`) and use
`integral_gaussianPDFReal_eq_one`. -/
theorem gaussian_rdp_exact (a μ₁ μ₂ : ℝ) {v : ℝ≥0} (ha : 1 < a) (hv : v ≠ 0) :
    (∫ x, gaussianPDFReal μ₁ v x * (gaussianPDFReal μ₁ v x / gaussianPDFReal μ₂ v x) ^ (a - 1)
        = Real.exp (a * (a - 1) * (μ₁ - μ₂) ^ 2 / (2 * v))) ∧
    (Real.log (∫ x, gaussianPDFReal μ₁ v x *
        (gaussianPDFReal μ₁ v x / gaussianPDFReal μ₂ v x) ^ (a - 1)) / (a - 1) =
      a * (μ₁ - μ₂) ^ 2 / (2 * v)) := by
  have hint : ∫ x, gaussianPDFReal μ₁ v x *
      (gaussianPDFReal μ₁ v x / gaussianPDFReal μ₂ v x) ^ (a - 1) =
      Real.exp (a * (a - 1) * (μ₁ - μ₂) ^ 2 / (2 * v)) := by
    simp_rw [gaussian_renyi_integrand a μ₁ μ₂ hv]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]
  refine ⟨hint, ?_⟩
  rw [hint, Real.log_exp]
  have : a - 1 ≠ 0 := by linarith
  field_simp

/-- Gaussian mechanism: if `f(D)` and `f(D')` differ by at most `Δ`, releasing `f + N(0, v)` has
`D_α(N(f D, v) ‖ N(f D', v)) ≤ α Δ² / (2 v)`, with equality when `|f D - f D'| = Δ`. -/
theorem gaussian_mechanism_rdp_le (a μ₁ μ₂ Δ : ℝ) {v : ℝ≥0} (ha : 1 < a) (hv : v ≠ 0)
    (hΔ : |μ₁ - μ₂| ≤ Δ) :
    Real.log (∫ x, gaussianPDFReal μ₁ v x *
        (gaussianPDFReal μ₁ v x / gaussianPDFReal μ₂ v x) ^ (a - 1)) / (a - 1) ≤
      a * Δ ^ 2 / (2 * v) := by
  rw [(gaussian_rdp_exact a μ₁ μ₂ ha hv).2]
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have : (μ₁ - μ₂) ^ 2 ≤ Δ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-! ### Arithmetic consequences (not statements about divergences) -/

/-- Arithmetic only: the expression `α Δ² / (2 σ²)` is positive and strictly decreasing in `σ`
(for `α > 1`, `Δ > 0`). That this expression is the Renyi divergence of the Gaussian mechanism is
`gaussian_rdp_exact`. -/
theorem gaussian_rdp_formula_strictAnti (alpha delta sig1 sig2 : ℝ)
    (ha : 1 < alpha) (hdel : 0 < delta) (hs1 : 0 < sig1) (h12 : sig1 < sig2) :
    (0 < alpha * delta ^ 2 / (2 * sig1 ^ 2)) ∧
    (alpha * delta ^ 2 / (2 * sig2 ^ 2) < alpha * delta ^ 2 / (2 * sig1 ^ 2)) := by
  have hnum : 0 < alpha * delta ^ 2 := by positivity
  have hd1 : 0 < 2 * sig1 ^ 2 := by positivity
  have hd12 : 2 * sig1 ^ 2 < 2 * sig2 ^ 2 := by nlinarith
  exact ⟨div_pos hnum hd1, div_lt_div_of_pos_left hnum hd1 hd12⟩

/-- Arithmetic only: if per-step budgets satisfy `eps t ≤ eps0`, their sum is `≤ T * eps0`.
(That RDP budgets add under composition is `rdp_adaptive_composition` / `renyiDiv_iid`.) -/
theorem rdp_budget_sum_le (T : ℕ) (eps : Fin T → ℝ) (eps0 : ℝ)
    (hbound : ∀ t, eps t ≤ eps0) :
    (∑ t : Fin T, eps t ≤ (T : ℝ) * eps0) ∧
    (∑ _t : Fin T, eps0 = (T : ℝ) * eps0) := by
  have h1 : ∑ t : Fin T, eps t ≤ ∑ _t : Fin T, eps0 :=
    Finset.sum_le_sum (fun t _ => hbound t)
  have h2 : ∑ _t : Fin T, eps0 = (T : ℝ) * eps0 := by simp
  exact ⟨h2 ▸ h1, h2⟩

/-- Calculus of the RDP-to-DP conversion expression (AM-GM): for `B, L > 0` and `α > 1`,
`ε(α) = α B + L/(α - 1) ≥ B + 2 √(B L)`, with equality at `α* = 1 + √(L/B)`. The conversion
theorem `(α, ε)-RDP ⇒ (ε + log(1/δ)/(α-1), δ)-DP` (Mironov 2017) is not formalized. -/
theorem conversion_bound_min (B L alpha : ℝ)
    (hB : 0 < B) (hL : 0 < L) (ha : 1 < alpha) :
    let aStar := 1 + Real.sqrt (L / B)
    let eps := fun a => a * B + L / (a - 1)
    (1 < aStar) ∧
    (B + 2 * Real.sqrt (B * L) ≤ eps alpha) ∧
    (eps aStar = B + 2 * Real.sqrt (B * L)) := by
  dsimp only
  have ha1 : 0 < alpha - 1 := by linarith
  have hsLB : 0 < Real.sqrt (L / B) := Real.sqrt_pos.mpr (div_pos hL hB)
  have hsBL : 0 < Real.sqrt (B * L) := Real.sqrt_pos.mpr (mul_pos hB hL)
  have hsBL_sq : Real.sqrt (B * L) ^ 2 = B * L := Real.sq_sqrt (by positivity)
  have hlb : B + 2 * Real.sqrt (B * L) ≤ alpha * B + L / (alpha - 1) := by
    have hid : alpha * B + L / (alpha - 1) - (B + 2 * Real.sqrt (B * L)) =
        ((alpha - 1) * B - Real.sqrt (B * L)) ^ 2 / ((alpha - 1) * B) := by
      field_simp [ne_of_gt ha1, ne_of_gt hB]
      nlinarith [hsBL_sq]
    have hnn : 0 ≤ ((alpha - 1) * B - Real.sqrt (B * L)) ^ 2 / ((alpha - 1) * B) := by positivity
    linarith
  have hatt : (1 + Real.sqrt (L / B)) * B + L / (1 + Real.sqrt (L / B) - 1) =
      B + 2 * Real.sqrt (B * L) := by
    have hsimp_sub : 1 + Real.sqrt (L / B) - 1 = Real.sqrt (L / B) := by ring
    rw [hsimp_sub]
    have h1 : Real.sqrt (L / B) * B = Real.sqrt (B * L) := by
      rw [Real.sqrt_div (le_of_lt hL), div_mul_eq_mul_div, Real.sqrt_mul (le_of_lt hB)]
      have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt (le_of_lt hB)
      field_simp [ne_of_gt hsB]
      nlinarith [hsqB]
    have h2 : L / Real.sqrt (L / B) = Real.sqrt (B * L) := by
      rw [Real.sqrt_div (le_of_lt hL), div_div_eq_mul_div, Real.sqrt_mul (le_of_lt hB)]
      have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
      have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt (le_of_lt hL)
      field_simp [ne_of_gt hsL]
      nlinarith [hsqL]
    linarith
  exact ⟨by linarith, hlb, hatt⟩

/-- Arithmetic only: for `T, ε, σ > 0`, `T α Δ² / (2 σ²) ≤ ε ↔ T α Δ² / (2 ε) ≤ σ²`. -/
theorem noise_variance_floor_iff (T alpha delta eps sig : ℝ)
    (_hT : 0 < T) (_ha : 1 < alpha) (_hdel : 0 < delta)
    (heps : 0 < eps) (hsig : 0 < sig) :
    T * alpha * delta ^ 2 / (2 * sig ^ 2) ≤ eps ↔
      T * alpha * delta ^ 2 / (2 * eps) ≤ sig ^ 2 := by
  have h2s : 0 < 2 * sig ^ 2 := by positivity
  have h2e : 0 < 2 * eps := by linarith
  rw [div_le_iff₀ h2s, div_le_iff₀ h2e]
  constructor <;> intro h <;> linarith

end Formal.Stats.RenyiDP
