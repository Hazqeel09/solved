import Mathlib
import Formal.Stats.BitAllocation
import Formal.Stats.BitAllocationInteractionsCore

/-!
# Interaction-aware bounds: spectral shifts (T13) and the third-order remainder (T14)

Setting of `Formal.Stats.BitAllocation` T10: real normed slot spaces `V i`, loss `L`, trained
weights `θ0`, allocation perturbation `D = (Δ_{i,x_i})_i`. Here the *second-order model* is
`g(D) + (1/2) D²L(θ0)(D, D)`.

* T13: a block shift `m` with `D²L(θ0) ≥ blockdiag(m_i I)` bounds the model below by the separable
  `∑ (g_i + m_i/2 u_i²)`; the T10 weights `m = -γ` are always admissible (Schur test), so a shift
  `m ≥ -γ` beats the T10 lower envelope by exactly `(1/2) ∑ (m_i + γ_i) u_i²`.
* T14: if the Hessian is Lipschitz along the segment, the true loss increase differs from the
  second-order model by at most `c / 6`, where `c` is the Lipschitz bound at `t = 1`.
-/

namespace Formal.Stats.BitAllocationInteractions

open Finset BigOperators Formal.Stats.BitAllocation

section Shift

variable {m : ℕ} {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]

/-- `∑_i (g_i(D_i) + (m_i/2) ‖D_i‖²)`: the separable shifted value (`m = -γ` is `Lw` of T10). -/
noncomputable def shiftVal (g : (∀ i, V i) →L[ℝ] ℝ) (D : ∀ i, V i) (sh : Fin m → ℝ) : ℝ :=
  ∑ i, (g (Pi.single i (D i)) + sh i / 2 * ‖D i‖ ^ 2)

/-- `shiftVal` at `-γ` is the T10 lower envelope `majorant … (-1)`. -/
theorem shiftVal_eq_majorant (L : (∀ i, V i) → ℝ) (θ0 D : ∀ i, V i) (γ : Fin m → ℝ) :
    shiftVal (fderiv ℝ L θ0) D (fun i => -γ i) = majorant L θ0 D γ (-1) := by
  unfold shiftVal majorant
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **T13 (a).** The Schur/AM-GM weights of T10 are an admissible block shift:
`D²L(D, D) ≥ -∑ γ_i ‖D_i‖²`. -/
theorem gamma_admissible (B : (∀ i, V i) →L[ℝ] (∀ i, V i) →L[ℝ] ℝ) (Γ : Fin m → Fin m → ℝ)
    (hsym : ∀ i j, Γ i j = Γ j i) (hnn : ∀ i j, 0 ≤ Γ i j) (p : Fin m → ℝ) (hp : ∀ i, 0 < p i)
    (hΓ : ∀ (i j : Fin m) (a : V i) (b : V j), |B (Pi.single i a) (Pi.single j b)| ≤
      Γ i j * ‖a‖ * ‖b‖) (D : ∀ i, V i) :
    -(∑ i, majGamma Γ p i * ‖D i‖ ^ 2) ≤ B D D := by
  rw [expand_bilinear B D]
  have h1 : |∑ i, ∑ j, B (Pi.single i (D i)) (Pi.single j (D j))| ≤
      ∑ i, ∑ j, Γ i j * ‖D i‖ * ‖D j‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact hΓ i j (D i) (D j)
  have h2 := weighted_am_gm_majorant Γ p (fun i => ‖D i‖) hsym hnn hp
  have := (abs_le.1 h1).1
  unfold majGamma
  linarith

/-- **T13 (b).** If `D²L(θ0)(D, D) ≥ ∑ m_i ‖D_i‖²` for the allocation perturbation `D`, the second-order
model is bounded below by the separable shifted value. -/
theorem shift_model_bound (g : (∀ i, V i) →L[ℝ] ℝ) (B : (∀ i, V i) →L[ℝ] (∀ i, V i) →L[ℝ] ℝ)
    (sh : Fin m → ℝ) (D : ∀ i, V i) (hB : ∑ i, sh i * ‖D i‖ ^ 2 ≤ B D D) :
    shiftVal g D sh ≤ g D + B D D / 2 := by
  unfold shiftVal
  rw [expand_linear g D, Finset.sum_add_distrib]
  have : ∑ i, sh i / 2 * ‖D i‖ ^ 2 = (∑ i, sh i * ‖D i‖ ^ 2) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **T13 (c).** A shift `m ≥ -γ` beats the T10 lower envelope by exactly
`(1/2) ∑ (m_i + γ_i) ‖D_i‖²`, which is `≥ 0`. -/
theorem shift_gain (g : (∀ i, V i) →L[ℝ] ℝ) (D : ∀ i, V i) (γ sh : Fin m → ℝ)
    (hsh : ∀ i, -γ i ≤ sh i) :
    shiftVal g D sh = shiftVal g D (fun i => -γ i) + (∑ i, (sh i + γ i) * ‖D i‖ ^ 2) / 2 ∧
      shiftVal g D (fun i => -γ i) ≤ shiftVal g D sh := by
  have e : shiftVal g D sh = shiftVal g D (fun i => -γ i) + (∑ i, (sh i + γ i) * ‖D i‖ ^ 2) / 2 := by
    unfold shiftVal
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨e, ?_⟩
  rw [e]
  have : 0 ≤ ∑ i, (sh i + γ i) * ‖D i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hsh i]) (sq_nonneg _)
  linarith

end Shift

/-! ## Third-order remainder -/

section Taylor

/-- Comparison lemma: `h(0) = 0`, `|h'| ≤ k` and `K' = k`, `K(0) = 0` imply `|h| ≤ K` on `[0,1]`. -/
lemma grow_bound {h h' k K : ℝ → ℝ} (hh : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' t) t)
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt K (k t) t) (h0 : h 0 = 0) (K0 : K 0 = 0)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t| ≤ k t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ K t := by
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  have mono : ∀ (G G' : ℝ → ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (G' t) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G' t) → G 0 = 0 → ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G t := by
    intro G G' hG hG' G0 t ht
    have hm : MonotoneOn G (Set.Icc (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg hconv
      · exact fun s hs => (hG s hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hG s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hG s (Set.Ioo_subset_Icc_self hs)).deriv]
        exact hG' s (Set.Ioo_subset_Icc_self hs)
    have := hm (by simp) ht ht.1
    rw [G0] at this
    exact this
  intro t ht
  have a1 := mono (fun s => K s - h s) (fun s => k s - h' s)
    (fun s hs => (hK s hs).sub (hh s hs))
    (fun s hs => by linarith [(abs_le.1 (hb s hs)).2]) (by simp [h0, K0]) t ht
  have a2 := mono (fun s => K s + h s) (fun s => k s + h' s)
    (fun s hs => (hK s hs).add (hh s hs))
    (fun s hs => by linarith [(abs_le.1 (hb s hs)).1]) (by simp [h0, K0]) t ht
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **T14 (one-dimensional third-order Taylor bound).** If `|φ''(t) - φ''(0)| ≤ c t` on `[0,1]`
then `|φ(1) - φ(0) - φ'(0) - φ''(0)/2| ≤ c / 6`. -/
theorem taylor3_bound {φ φ1 φ2 : ℝ → ℝ} {c : ℝ}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ1 t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ1 (φ2 t) t)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ2 t - φ2 0| ≤ c * t) :
    |φ 1 - φ 0 - φ1 0 - φ2 0 / 2| ≤ c / 6 := by
  -- first integration: a t = φ1 t - φ1 0 - φ2 0 * t
  have ha : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => φ1 s - φ1 0 - φ2 0 * s) (φ2 t - φ2 0) t := by
    intro t ht
    have := ((h2 t ht).sub (hasDerivAt_const t (φ1 0))).sub ((hasDerivAt_id t).const_mul (φ2 0))
    convert this using 1 <;> first | (funext s; simp) | simp
  have hK1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => c * s ^ 2 / 2) (c * t) t := by
    intro t _
    have := ((hasDerivAt_pow 2 t).const_mul c).div_const 2
    exact this.congr_deriv (by simp; ring)
  have hbound1 := grow_bound ha hK1 (by show φ1 0 - φ1 0 - φ2 0 * 0 = 0; ring)
    (by show c * 0 ^ 2 / 2 = 0; ring) hc
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => φ s - φ 0 - φ1 0 * s - φ2 0 * s ^ 2 / 2)
        (φ1 t - φ1 0 - φ2 0 * t) t := by
    intro t ht
    have := (((h1 t ht).sub (hasDerivAt_const t (φ 0))).sub
      ((hasDerivAt_id t).const_mul (φ1 0))).sub
      (((hasDerivAt_pow 2 t).const_mul (φ2 0)).div_const 2)
    convert this using 1 <;> first | (funext s; simp) | (simp; ring)
  have hK2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => c * s ^ 3 / 6) (c * t ^ 2 / 2) t := by
    intro t _
    have := ((hasDerivAt_pow 3 t).const_mul c).div_const 6
    exact this.congr_deriv (by simp; ring)
  have hbound2 := grow_bound hb hK2
    (by show φ 0 - φ 0 - φ1 0 * 0 - φ2 0 * 0 ^ 2 / 2 = 0; ring) (by show c * 0 ^ 3 / 6 = 0; ring)
    hbound1
  have := hbound2 1 (by simp)
  simp only [one_pow, mul_one] at this
  have e : φ 1 - φ 0 - φ1 0 - φ2 0 / 2 = φ 1 - φ 0 - φ1 0 * 1 - φ2 0 * 1 / 2 := by ring
  rw [e]
  simpa using this

variable {m : ℕ} {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]

/-- **T14 (remainder of the second-order model).** `L` is `C²` on an open set containing the segment
from `θ0` to `θ0 + D`, and the Hessian is Lipschitz along it:
`|D²L(θ0 + tD)(D, D) - D²L(θ0)(D, D)| ≤ c t` for `t ∈ [0,1]`. Then
`|L(θ0 + D) - L(θ0) - (DL(θ0) D + (1/2) D²L(θ0)(D, D))| ≤ c / 6`. -/
theorem second_order_remainder (L : (∀ i, V i) → ℝ) (θ0 D : ∀ i, V i) (c : ℝ)
    (Uo : Set (∀ i, V i)) (hUo : IsOpen Uo) (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ0 + t • D ∈ Uo)
    (hC2 : ContDiffOn ℝ 2 L Uo)
    (hA3 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |fderiv ℝ (fderiv ℝ L) (θ0 + t • D) D D - fderiv ℝ (fderiv ℝ L) θ0 D D| ≤ c * t) :
    |L (θ0 + D) - L θ0 - (fderiv ℝ L θ0 D + fderiv ℝ (fderiv ℝ L) θ0 D D / 2)| ≤ c / 6 := by
  have hL : ∀ ξ ∈ Uo, DifferentiableAt ℝ L ξ := fun ξ hξ =>
    (hC2.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hξ)
  have hL' : ∀ ξ ∈ Uo, DifferentiableAt ℝ (fderiv ℝ L) ξ := fun ξ hξ =>
    ((hC2.fderiv_of_isOpen hUo (m := 1) (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hUo.mem_nhds hξ)
  let ℓ : ℝ → ∀ i, V i := fun t => θ0 + t • D
  have hℓ : ∀ t, HasDerivAt ℓ D t := fun t => by
    exact (((hasDerivAt_id t).smul_const D).const_add θ0).congr_deriv (by simp)
  let φ : ℝ → ℝ := fun t => L (ℓ t)
  let φ1 : ℝ → ℝ := fun t => fderiv ℝ L (ℓ t) D
  let φ2 : ℝ → ℝ := fun t => fderiv ℝ (fderiv ℝ L) (ℓ t) D D
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ1 t) t := fun t ht =>
    ((hL _ (hseg t ht)).hasFDerivAt).comp_hasDerivAt t (hℓ t)
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ1 (φ2 t) t := fun t ht => by
    have hF := ((hL' _ (hseg t ht)).hasFDerivAt).comp_hasDerivAt t (hℓ t)
    have := hF.clm_apply (hasDerivAt_const t D)
    simpa [φ1, φ2, Function.comp_def] using this
  have hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ2 t - φ2 0| ≤ c * t := by
    intro t ht
    simpa [φ2, ℓ] using hA3 t ht
  have := taylor3_bound h1 h2 hc
  simp only [φ, φ1, φ2, ℓ, zero_smul, add_zero, one_smul] at this
  have e : L (θ0 + D) - L θ0 - (fderiv ℝ L θ0 D + fderiv ℝ (fderiv ℝ L) θ0 D D / 2) =
      L (θ0 + D) - L θ0 - fderiv ℝ L θ0 D - fderiv ℝ (fderiv ℝ L) θ0 D D / 2 := by ring
  rw [e]
  exact this

end Taylor

end Formal.Stats.BitAllocationInteractions
