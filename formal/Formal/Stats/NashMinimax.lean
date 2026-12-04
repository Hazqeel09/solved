import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Minimax Weak Duality, Cyclic RPS Nash, 2x2 Saddle Points, and Replicator KL

Kernel-checked Lean 4.34.1 / Mathlib theorems for universal weak minimax
duality, exact 3x3 cyclic Rock-Paper-Scissors zero-sum Nash vs. pure exploitability,
exact 2x2 mixed-strategy saddle points, Nash exploitability rigidity, and
zero-sum interior replicator KL-Lyapunov conservation.
-/

namespace Formal.Stats.NashMinimax

open scoped BigOperators

/-- Theorem 1 (Universal Weak Minimax Inequality):
If `m x ≤ f x y` for all `y` and `f x y ≤ M y` for all `x`, then `m x ≤ M y`
for every strategy pair `(x, y)` (so `sup_x inf_y f ≤ inf_y sup_x f`). -/
theorem weak_minimax_ineq {X Y : Type*} (f : X → Y → ℝ) (m : X → ℝ) (M : Y → ℝ)
    (hm : ∀ x y, m x ≤ f x y) (hM : ∀ x y, f x y ≤ M y) :
    ∀ x y, m x ≤ M y := by
  intro x y
  exact le_trans (hm x y) (hM x y)

/-- 3x3 cyclic Rock-Paper-Scissors expected payoff for row `p` vs. column `q`. -/
def rpsPayoff (p1 p2 p3 q1 q2 q3 : ℝ) : ℝ :=
  p1 * (q3 - q2) + p2 * (q1 - q3) + p3 * (q2 - q1)

/-- Theorem 2 (3x3 Cyclic RPS Nash Value Zero vs. Pure Exploitability One):
Uniform strategy `(1/3, 1/3, 1/3)` guarantees exact payoff `0` against every
opponent strategy `(q1, q2, q3)`, whereas every pure strategy suffers `-1`
against its cyclic counter-strategy. -/
theorem rps_nash_exploit (q1 q2 q3 : ℝ) :
    (rpsPayoff (1 / 3) (1 / 3) (1 / 3) q1 q2 q3 = 0) ∧
    (rpsPayoff 1 0 0 0 1 0 = -1) ∧
    (rpsPayoff 0 1 0 0 0 1 = -1) ∧
    (rpsPayoff 0 0 1 1 0 0 = -1) := by
  unfold rpsPayoff
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Theorem 3 (Exact 2x2 Asymmetric Zero-Sum Mixed Saddle Point):
For `A = [[a, -b], [-c, d]]` with `a, b, c, d > 0`, mixed probabilities
`p* = (c + d) / D` and `q* = (b + d) / D` (`D = a + b + c + d`) lie in `(0, 1)`
and equalize payoff to exact saddle value `v* = (a d - b c) / D` against every
opponent mix `p, q ∈ ℝ`. -/
theorem two_by_two_saddle (a b c d p q : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let D := a + b + c + d
    let pStar := (c + d) / D
    let qStar := (b + d) / D
    let vStar := (a * d - b * c) / D
    let u := fun x y => x * (a * y - b * (1 - y)) + (1 - x) * (-c * y + d * (1 - y))
    (0 < pStar ∧ pStar < 1) ∧
    (0 < qStar ∧ qStar < 1) ∧
    (u pStar q = vStar) ∧
    (u p qStar = vStar) := by
  dsimp only
  have hD : 0 < a + b + c + d := by linarith
  have hDne : a + b + c + d ≠ 0 := ne_of_gt hD
  refine ⟨⟨div_pos (by linarith) hD, (div_lt_one hD).mpr (by linarith)⟩,
          ⟨div_pos (by linarith) hD, (div_lt_one hD).mpr (by linarith)⟩, ?_, ?_⟩
  · field_simp [hDne]
    ring
  · field_simp [hDne]
    ring

/-- Theorem 4 (Nash Exploitability Nonnegativity and Equilibrium Rigidity):
For best-response ceilings `br1 ≥ u1` and `br2 ≥ u2`, total exploitability
`(br1 - u1) + (br2 - u2)` is nonnegative and equals `0` iff both players achieve
zero unilateral regret (`br1 = u1 ∧ br2 = u2`). -/
theorem nash_exploit_nonneg (u1 u2 br1 br2 : ℝ)
    (h1 : u1 ≤ br1) (h2 : u2 ≤ br2) :
    (0 ≤ (br1 - u1) + (br2 - u2)) ∧
    ((br1 - u1) + (br2 - u2) = 0 ↔ br1 = u1 ∧ br2 = u2) := by
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h0
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨e1, e2⟩
    linarith

/-- Theorem 5 (Zero-Sum Interior Replicator KL-Lyapunov Conservation):
For interior Nash weights `pStar` (`∑ pStar_i = 1`), current strategy `p`
(`∑ p_i = 1`), and fitness vector `f` satisfying zero mean `∑ p_i f_i = 0` and
Nash indifference `∑ pStar_i f_i = 0`, the replicator KL time derivative
`-∑ pStar_i (f_i - ∑ p_j f_j)` vanishes identically. -/
theorem kl_lyapunov_zero_sum {ι : Type*} [Fintype ι]
    (pStar p f : ι → ℝ)
    (_hpStar : ∑ i, pStar i = 1)
    (hmean : ∑ j, p j * f j = 0)
    (hnash : ∑ i, pStar i * f i = 0) :
    -(∑ i, pStar i * (f i - ∑ j, p j * f j)) = 0 := by
  rw [hmean]
  simp_rw [sub_zero]
  rw [hnash, neg_zero]

end Formal.Stats.NashMinimax
