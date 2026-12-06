import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Lagrangian weak duality, complementary slackness, pruning, Polyak steps

Lean 4 / Mathlib statements. The dual function is the real infimum
`dualFn f g lam = ⨅ x, L(x, lam)`; since `⨅` over `ℝ` is junk when the range is unbounded
below, weak duality and concavity carry an explicit `BddBelow` hypothesis (otherwise the dual
value is `-∞` and the bounds are vacuous). Contents: weak duality from the definition of the
infimum, complementary-slackness certificate, an incumbent-versus-bound pruning lemma (plain
transitivity) and its dual-bound instance, Polyak step contraction, and concavity of the dual
function.
-/

namespace Formal.Stats.LagrangeDual

open scoped BigOperators

/-- Lagrangian `L(x, λ) = f(x) + ∑ i, λ i * g i x`. -/
def lagrangian {X ι : Type*} [Fintype ι] (f : X → ℝ) (g : ι → X → ℝ) (lam : ι → ℝ) (x : X) : ℝ :=
  f x + ∑ i, lam i * g i x

/-- Dual function `d(lam) = ⨅ x, L(x, lam)` (real infimum; meaningful when the range of
`L(·, lam)` is bounded below, otherwise Mathlib returns the junk value `0`). -/
noncomputable def dualFn {X ι : Type*} [Fintype ι] (f : X → ℝ) (g : ι → X → ℝ)
    (lam : ι → ℝ) : ℝ :=
  ⨅ x, lagrangian f g lam x

/-- For primal-feasible `x` and `lam ≥ 0`, `L(x, lam) ≤ f x`. -/
theorem lagrangian_le_primal {X ι : Type*} [Fintype ι]
    (f : X → ℝ) (g : ι → X → ℝ) (lam : ι → ℝ) (x : X)
    (hfeas : ∀ i, g i x ≤ 0) (hlam : ∀ i, 0 ≤ lam i) :
    lagrangian f g lam x ≤ f x := by
  unfold lagrangian
  have hsum : ∑ i, lam i * g i x ≤ 0 :=
    Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hlam i) (hfeas i))
  linarith

/-- **Weak duality** (e.g. Boyd-Vandenberghe 2004, §5.1.3). If `L(·, lam)` is bounded below,
`lam ≥ 0` and `x` is primal feasible, then `dualFn f g lam ≤ f x`; proved from the definition
of the dual function as an infimum. -/
theorem weak_duality {X ι : Type*} [Fintype ι]
    (f : X → ℝ) (g : ι → X → ℝ) (lam : ι → ℝ) (x : X)
    (hbdd : BddBelow (Set.range (lagrangian f g lam)))
    (hfeas : ∀ i, g i x ≤ 0) (hlam : ∀ i, 0 ≤ lam i) :
    dualFn f g lam ≤ f x :=
  (ciInf_le hbdd x).trans (lagrangian_le_primal f g lam x hfeas hlam)

/-- Complementary-slackness certificate: if `xStar` minimizes `L(·, lam)` globally with
`lam ≥ 0` and `∀ i, lam i * g i xStar = 0`, and `xStar` is primal feasible, then
`L(xStar, lam) = f xStar` and `f xStar ≤ f x` for every primal-feasible `x`, i.e. `xStar` is
globally primal optimal. (Feasibility of `xStar` is a hypothesis: the inequality over feasible
`x` holds without it, but optimality does not.) -/
theorem comp_slack_cert {X ι : Type*} [Fintype ι]
    (f : X → ℝ) (g : ι → X → ℝ) (lam : ι → ℝ) (xStar : X)
    (hfeas : ∀ i, g i xStar ≤ 0) (hlam : ∀ i, 0 ≤ lam i)
    (hmin : ∀ x, lagrangian f g lam xStar ≤ lagrangian f g lam x)
    (hcs : ∀ i, lam i * g i xStar = 0) :
    (lagrangian f g lam xStar = f xStar) ∧
    (∀ i, g i xStar ≤ 0) ∧
    (∀ x, (∀ i, g i x ≤ 0) → f xStar ≤ f x) := by
  have hzero : lagrangian f g lam xStar = f xStar := by
    unfold lagrangian
    simp [hcs]
  refine ⟨hzero, hfeas, ?_⟩
  intro x hx
  calc f xStar = lagrangian f g lam xStar := hzero.symm
    _ ≤ lagrangian f g lam x := hmin x
    _ ≤ f x := lagrangian_le_primal f g lam x hx hlam

/-- Pruning lemma (transitivity of `≤`): if every candidate `x ∈ S` satisfies `lb ≤ f x` and
the incumbent satisfies `f xInc ≤ lb`, then no candidate in `S` is strictly better than the
incumbent. This is the pruning rule of branch and bound; the statement is just `le_trans`. -/
theorem bnb_prune_sound {X : Type*} (f : X → ℝ) (S : Set X) (lb : ℝ) (xInc : X)
    (hlb : ∀ x ∈ S, lb ≤ f x) (hinc : f xInc ≤ lb) :
    ∀ x ∈ S, f xInc ≤ f x := by
  intro x hx
  exact le_trans hinc (hlb x hx)

/-- Pruning by a Lagrangian dual bound: if `L(·, lam)` is bounded below, `lam ≥ 0` and
`f xInc ≤ dualFn f g lam`, then `f xInc ≤ f x` for every primal-feasible `x`. -/
theorem prune_by_dual_bound {X ι : Type*} [Fintype ι]
    (f : X → ℝ) (g : ι → X → ℝ) (lam : ι → ℝ) (xInc : X)
    (hbdd : BddBelow (Set.range (lagrangian f g lam))) (hlam : ∀ i, 0 ≤ lam i)
    (hinc : f xInc ≤ dualFn f g lam) :
    ∀ x, (∀ i, g i x ≤ 0) → f xInc ≤ f x :=
  fun x hx => hinc.trans (weak_duality f g lam x hbdd hx hlam)

/-- Polyak step contraction (Polyak 1969; Boyd-Xiao-Mutapcic 2003):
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

/-- **Concavity of the dual function.** If `L(·, lam1)` and `L(·, lam2)` are bounded below
and `θ ∈ [0,1]`, then `L(·, θ lam1 + (1-θ) lam2)` is bounded below and
`θ d(lam1) + (1-θ) d(lam2) ≤ d(θ lam1 + (1-θ) lam2)` (`X` nonempty). -/
theorem dualFn_concave {X ι : Type*} [Fintype ι] [Nonempty X]
    (f : X → ℝ) (g : ι → X → ℝ) (lam1 lam2 : ι → ℝ) (theta : ℝ)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1)
    (hb1 : BddBelow (Set.range (lagrangian f g lam1)))
    (hb2 : BddBelow (Set.range (lagrangian f g lam2))) :
    BddBelow (Set.range (lagrangian f g (fun i => theta * lam1 i + (1 - theta) * lam2 i))) ∧
    theta * dualFn f g lam1 + (1 - theta) * dualFn f g lam2 ≤
      dualFn f g (fun i => theta * lam1 i + (1 - theta) * lam2 i) := by
  have haff : ∀ x, lagrangian f g (fun i => theta * lam1 i + (1 - theta) * lam2 i) x =
      theta * lagrangian f g lam1 x + (1 - theta) * lagrangian f g lam2 x := by
    intro x
    unfold lagrangian
    have hsum : ∑ i, (theta * lam1 i + (1 - theta) * lam2 i) * g i x =
        theta * ∑ i, lam1 i * g i x + (1 - theta) * ∑ i, lam2 i * g i x := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsum]
    ring
  have hpt : ∀ x, theta * dualFn f g lam1 + (1 - theta) * dualFn f g lam2 ≤
      lagrangian f g (fun i => theta * lam1 i + (1 - theta) * lam2 i) x := by
    intro x
    rw [haff]
    have h1 : dualFn f g lam1 ≤ lagrangian f g lam1 x := ciInf_le hb1 x
    have h2 : dualFn f g lam2 ≤ lagrangian f g lam2 x := ciInf_le hb2 x
    nlinarith [mul_le_mul_of_nonneg_left h1 ht0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht1)]
  exact ⟨⟨_, by rintro _ ⟨x, rfl⟩; exact hpt x⟩, le_ciInf hpt⟩

end Formal.Stats.LagrangeDual
