import Mathlib
import Formal.Stats.BitAllocation
import Formal.Stats.LagrangeDual
import Formal.Stats.BitAllocationInteractionsCore
import Formal.Stats.BitAllocationInteractionsSpectral

/-!
# Interaction-aware certified bounds for mixed-precision bit allocation (quadratic MCKP)

Entry `bit-allocation-interactions`; dictionary in
`results/bit-allocation-interactions/FORMALIZATION.md`. The finite certificate theory is in
`Formal.Stats.BitAllocationInteractionsCore` (T12), the spectral shifts and the third-order remainder
in `Formal.Stats.BitAllocationInteractionsSpectral` (T13, T14); this file connects them to the
loss of `Formal.Stats.BitAllocation` T10 (the second-order model is exactly the quadratic MCKP), proves
the combined certified true-loss regret bound (T14') and the subset-sum reduction (T15).
-/

namespace Formal.Stats.BitAllocationInteractions

open Finset BigOperators Formal.Stats.BitAllocation

set_option linter.unusedSectionVars false

section Link

variable {m : ℕ} {V : Fin m → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {κ : Fin m → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- First-order coefficients `a_ik = g(Δ_ik in slot i)` of the second-order model. -/
noncomputable def modelA (g : (∀ i, V i) →L[ℝ] ℝ) (Δ : ∀ i, κ i → V i) : Opt κ → ℝ :=
  fun p => g (Pi.single p.1 (Δ p.1 p.2))

/-- Option-pair matrix `Q_{(i,k),(j,l)} = D²L(θ0)(Δ_ik in slot i, Δ_jl in slot j)`. -/
noncomputable def modelQ (B : (∀ i, V i) →L[ℝ] (∀ i, V i) →L[ℝ] ℝ) (Δ : ∀ i, κ i → V i) :
    Opt κ → Opt κ → ℝ :=
  fun p q => B (Pi.single p.1 (Δ p.1 p.2)) (Pi.single q.1 (Δ q.1 q.2))

/-- **The quadratic MCKP is the second-order model.** `value (modelA g Δ) (modelQ B Δ) x` is
`g(D) + (1/2) B(D, D)` for the perturbation `D = (Δ_{i,x_i})_i`. -/
theorem value_eq_second_order (g : (∀ i, V i) →L[ℝ] ℝ) (B : (∀ i, V i) →L[ℝ] (∀ i, V i) →L[ℝ] ℝ)
    (Δ : ∀ i, κ i → V i) (x : ∀ i, κ i) :
    value (modelA g Δ) (modelQ B Δ) x = g (fun i => Δ i (x i)) + B (fun i => Δ i (x i)) (fun i => Δ i (x i)) / 2 := by
  unfold value selQuad modelA modelQ
  rw [← expand_bilinear B (fun i => Δ i (x i)), ← expand_linear g (fun i => Δ i (x i))]

/-- **T14' (certified true-loss regret).** Let `lb` be a lower bound of the second-order model over
all allocations (for example from `certificate_bound` and `OPT_le_value`), and suppose for every
allocation the segment lies in an open set where `L` is `C²` and the Hessian is Lipschitz along the
segment with bound `c x`, `c x ≤ cmax`. Then for any allocations `xh`, `xs`:
`L(θ0 + Δ(xh)) - L(θ0 + Δ(xs)) ≤ value xh + c xh / 6 - (lb - cmax / 6)`. -/
theorem certified_true_regret (L : (∀ i, V i) → ℝ) (θ0 : ∀ i, V i) (Δ : ∀ i, κ i → V i)
    (Uo : Set (∀ i, V i)) (hUo : IsOpen Uo) (hC2 : ContDiffOn ℝ 2 L Uo)
    (hseg : ∀ x : ∀ i, κ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, θ0 + t • (fun i => Δ i (x i)) ∈ Uo)
    (c : (∀ i, κ i) → ℝ) (cmax : ℝ) (hcmax : ∀ x, c x ≤ cmax)
    (hA3 : ∀ x : ∀ i, κ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |fderiv ℝ (fderiv ℝ L) (θ0 + t • (fun i => Δ i (x i))) (fun i => Δ i (x i)) (fun i => Δ i (x i)) -
        fderiv ℝ (fderiv ℝ L) θ0 (fun i => Δ i (x i)) (fun i => Δ i (x i))| ≤ c x * t)
    {lb : ℝ} (hlb : ∀ x : ∀ i, κ i,
      lb ≤ value (modelA (fderiv ℝ L θ0) Δ) (modelQ (fderiv ℝ (fderiv ℝ L) θ0) Δ) x)
    (xh xs : ∀ i, κ i) :
    L (θ0 + fun i => Δ i (xh i)) - L (θ0 + fun i => Δ i (xs i)) ≤
      value (modelA (fderiv ℝ L θ0) Δ) (modelQ (fderiv ℝ (fderiv ℝ L) θ0) Δ) xh + c xh / 6 -
        (lb - cmax / 6) := by
  have hr : ∀ x : ∀ i, κ i, |L (θ0 + fun i => Δ i (x i)) - L θ0 -
      value (modelA (fderiv ℝ L θ0) Δ) (modelQ (fderiv ℝ (fderiv ℝ L) θ0) Δ) x| ≤ c x / 6 := by
    intro x
    rw [value_eq_second_order]
    exact second_order_remainder L θ0 (fun i => Δ i (x i)) (c x) Uo hUo (hseg x) hC2 (hA3 x)
  have h1 := (abs_le.1 (hr xh)).2
  have h2 := (abs_le.1 (hr xs)).1
  have h3 := hcmax xs
  have h4 := hlb xs
  linarith

/-- **T13 at the level of `OPT`.** With first-order coefficients `g` and squared norms `u2 ≥ 0`, a
block shift `sh ≥ -γ` gives a separable multiple-choice knapsack whose exact optimum is at least that of the
T10 lower envelope (`sh = -γ`). -/
theorem OPT_shift_ge_envelope (c : Opt κ → ℕ) (g u2 : Opt κ → ℝ) (hu : ∀ p, 0 ≤ u2 p)
    (γ sh : Fin m → ℝ) (hsh : ∀ i, -γ i ≤ sh i) (B : ℕ) :
    OPT (sepInstance c (fun p => g p + (-γ p.1) / 2 * u2 p)) B ≤
      OPT (sepInstance c (fun p => g p + sh p.1 / 2 * u2 p)) B := by
  refine OPT_sepInstance_mono c _ _ (fun p => ?_) B
  have := mul_le_mul_of_nonneg_right (hsh p.1) (hu p)
  linarith

end Link

/-! ## T15: hardness (subset-sum embedding) -/

section Hardness

/-- **T15.** Two options per layer (`Δ_i = 0` or `b_i = 1`), first order `g_i = -T w_i`, Hessian
`H = w wᵀ` (positive semidefinite, rank one): the second-order model is
`(1/2)(∑ w_i b_i - T)² - T²/2`, so it attains `-T²/2` iff some choice has `∑ w_i b_i = T`. -/
theorem subset_sum_value {n : ℕ} (w b : Fin n → ℝ) (T : ℝ) :
    ∑ i, (-T * w i) * b i + (∑ i, ∑ j, (w i * b i) * (w j * b j)) / 2 =
      ((∑ i, w i * b i) - T) ^ 2 / 2 - T ^ 2 / 2 := by
  have h1 : ∑ i, ∑ j, (w i * b i) * (w j * b j) = (∑ i, w i * b i) * (∑ j, w j * b j) :=
    (Finset.sum_mul_sum _ _ _ _).symm
  have h2 : ∑ i, (-T * w i) * b i = -T * ∑ i, w i * b i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  ring

theorem subset_sum_iff {n : ℕ} (w b : Fin n → ℝ) (T : ℝ) :
    ∑ i, (-T * w i) * b i + (∑ i, ∑ j, (w i * b i) * (w j * b j)) / 2 = -(T ^ 2 / 2) ↔
      ∑ i, w i * b i = T := by
  rw [subset_sum_value]
  constructor
  · intro h
    have : ((∑ i, w i * b i) - T) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  · intro h
    rw [h]; ring

end Hardness

end Formal.Stats.BitAllocationInteractions
