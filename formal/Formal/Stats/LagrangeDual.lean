import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Lagrangian Weak Duality, Complementary Slackness, Branch-and-Bound, and Polyak Steps

Kernel-checked Lean 4.34.1 / Mathlib theorems for exact Lagrangian weak duality,
complementary-slackness zero-duality-gap optimality certificates, branch-and-bound
pruning soundness, Polyak step-size Hilbert-space contraction, and dual concavity.
-/

namespace Formal.Stats.LagrangeDual

open scoped BigOperators

/-- Lagrangian `L(x, λ) = f(x) + ∑ i, λ i * g i x`. -/
def lagrangian {X ι : Type*} [Fintype ι] (f : X → ℝ) (g : ι → X → ℝ) (lam : ι → ℝ) (x : X) : ℝ :=
  f x + ∑ i, lam i * g i x

/-- Theorem 1 (Exact Lagrangian Weak Duality):
For any primal-feasible `xStar` (`∀ i, g i xStar ≤ 0`), nonnegative multipliers
`lam ≥ 0`, and dual value `d ≤ L(xStar, lam)`, weak duality holds: `d ≤ f xStar`. -/
theorem weak_duality_exact {X ι : Type*} [Fintype ι]
    (f : X → ℝ) (g : ι → X → ℝ) (lam : ι → ℝ) (xStar : X) (d : ℝ)
    (hfeas : ∀ i, g i xStar ≤ 0) (hlam : ∀ i, 0 ≤ lam i)
    (hd : d ≤ lagrangian f g lam xStar) :
    d ≤ f xStar := by
  unfold lagrangian at hd
  have hsum : ∑ i, lam i * g i xStar ≤ 0 :=
    Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hlam i) (hfeas i))
  linarith

/-- Theorem 2 (Complementary Slackness Zero-Duality-Gap Certificate):
If `xStar` minimizes `L(·, lam)` globally with `lam ≥ 0` and satisfies
complementary slackness `∀ i, lam i * g i xStar = 0`, then `L(xStar, lam) = f xStar`
and `f xStar ≤ f x` for every primal-feasible `x`. -/
theorem comp_slack_cert {X ι : Type*} [Fintype ι]
    (f : X → ℝ) (g : ι → X → ℝ) (lam : ι → ℝ) (xStar : X)
    (hlam : ∀ i, 0 ≤ lam i)
    (hmin : ∀ x, lagrangian f g lam xStar ≤ lagrangian f g lam x)
    (hcs : ∀ i, lam i * g i xStar = 0) :
    (lagrangian f g lam xStar = f xStar) ∧
    (∀ x, (∀ i, g i x ≤ 0) → f xStar ≤ f x) := by
  have hzero : lagrangian f g lam xStar = f xStar := by
    unfold lagrangian
    simp [hcs]
  refine ⟨hzero, ?_⟩
  intro x hx
  have hle : f xStar ≤ lagrangian f g lam x := by
    rw [← hzero]
    exact hmin x
  exact weak_duality_exact f g lam x (f xStar) hx hlam hle

/-- Theorem 3 (Branch-and-Bound Pruning Soundness):
If every candidate `x` in branch `S` satisfies `lb ≤ f x` and an incumbent
satisfies `f xInc ≤ lb`, then no candidate in `S` improves strictly on `xInc`. -/
theorem bnb_prune_sound {X : Type*} (f : X → ℝ) (S : Set X) (lb : ℝ) (xInc : X)
    (hlb : ∀ x ∈ S, lb ≤ f x) (hinc : f xInc ≤ lb) :
    ∀ x ∈ S, f xInc ≤ f x := by
  intro x hx
  exact le_trans hinc (hlb x hx)

/-- Theorem 4 (Polyak Step-Size Exact Hilbert-Space Contraction):
For a convex subgradient inequality `f x - fStar ≤ inner ℝ g (x - xStar)` with
`g ≠ 0` and `f x > fStar`, taking the Polyak step `η = (f x - fStar) / ‖g‖^2`
strictly contracts squared distance to `xStar` by at least `(f x - fStar)^2 / ‖g‖^2`. -/
theorem polyak_step_contract {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x xStar g : E) (fx fStar : ℝ)
    (hg : g ≠ 0) (hgap : fStar < fx)
    (hsub : fx - fStar ≤ inner ℝ g (x - xStar)) :
    let eta := (fx - fStar) / ‖g‖ ^ 2
    let xNext := x - eta • g
    (‖xNext - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - (fx - fStar) ^ 2 / ‖g‖ ^ 2) ∧
    (‖xNext - xStar‖ ^ 2 < ‖x - xStar‖ ^ 2) := by
  dsimp only
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos hgn
  set eta := (fx - fStar) / ‖g‖ ^ 2
  have heta_pos : 0 < eta := div_pos (by linarith) hg2
  have hrearr : x - eta • g - xStar = (x - xStar) - eta • g := by abel
  have hexp : ‖x - eta • g - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * eta * inner ℝ g (x - xStar) + eta ^ 2 * ‖g‖ ^ 2 := by
    rw [hrearr, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt heta_pos),
        mul_pow, inner_smul_right, real_inner_comm (x - xStar) g]
    ring
  have hsimp : -2 * eta * (fx - fStar) + eta ^ 2 * ‖g‖ ^ 2 = -(fx - fStar) ^ 2 / ‖g‖ ^ 2 := by
    dsimp only [eta]
    field_simp [ne_of_gt hg2]
    ring
  have hle : ‖x - eta • g - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - (fx - fStar) ^ 2 / ‖g‖ ^ 2 := by
    rw [hexp]
    have hmul : 2 * eta * (fx - fStar) ≤ 2 * eta * inner ℝ g (x - xStar) :=
      mul_le_mul_of_nonneg_left hsub (by linarith)
    have : -(fx - fStar) ^ 2 / ‖g‖ ^ 2 = -((fx - fStar) ^ 2 / ‖g‖ ^ 2) := by ring
    linarith
  have hdrop : 0 < (fx - fStar) ^ 2 / ‖g‖ ^ 2 := div_pos (sq_pos_of_pos (by linarith)) hg2
  exact ⟨hle, by linarith⟩

/-- Theorem 5 (Dual Function Concavity Envelope):
For `θ ∈ [0, 1]`, any dual lower bounds `d1 ≤ L(x, lam1)` and `d2 ≤ L(x, lam2)`
satisfy `θ d1 + (1 - θ) d2 ≤ L(x, θ lam1 + (1 - θ) lam2)` pointwise in `x`. -/
theorem dual_concavity_bound {X ι : Type*} [Fintype ι]
    (f : X → ℝ) (g : ι → X → ℝ) (lam1 lam2 : ι → ℝ) (d1 d2 theta : ℝ) (x : X)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1)
    (hd1 : d1 ≤ lagrangian f g lam1 x) (hd2 : d2 ≤ lagrangian f g lam2 x) :
    theta * d1 + (1 - theta) * d2 ≤
      lagrangian f g (fun i => theta * lam1 i + (1 - theta) * lam2 i) x := by
  have haff : lagrangian f g (fun i => theta * lam1 i + (1 - theta) * lam2 i) x =
      theta * lagrangian f g lam1 x + (1 - theta) * lagrangian f g lam2 x := by
    unfold lagrangian
    have hsum : ∑ i, (theta * lam1 i + (1 - theta) * lam2 i) * g i x =
        theta * ∑ i, lam1 i * g i x + (1 - theta) * ∑ i, lam2 i * g i x := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsum]
    ring
  rw [haff]
  nlinarith

end Formal.Stats.LagrangeDual
