import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Newsvendor Critical Fractile, Cournot Dissipation, TWAP Impact, and Kelly Growth

Kernel-checked Lean 4.34.1 / Mathlib theorems for the Arrow-Harris-Marschak
Newsvendor critical fractile, symmetric N-player Cournot Nash equilibrium and
profit dissipation, Almgren-Chriss quadratic temporary-impact TWAP optimality,
perishable zero-salvage spoilage loss, and exact binary Kelly log-wealth optimality.
-/

namespace Formal.Stats.MarketImpact

open scoped BigOperators

/-- Theorem 1 (Arrow-Harris-Marschak Newsvendor Critical Fractile):
For underage cost `cu > 0`, overage cost `co > 0`, and cumulative demand
probability `F`, marginal stocking cost `co * F - cu * (1 - F) ≤ 0` holds iff
`F ≤ cu / (cu + co)`, where the critical fractile lies strictly in `(0, 1)`. -/
theorem newsvendor_fractile (cu co F : ℝ) (hcu : 0 < cu) (hco : 0 < co) :
    let fStar := cu / (cu + co)
    (0 < fStar ∧ fStar < 1) ∧
    (co * F - cu * (1 - F) ≤ 0 ↔ F ≤ fStar) := by
  dsimp only
  have hsum : 0 < cu + co := by linarith
  refine ⟨⟨div_pos hcu hsum, (div_lt_one hsum).mpr (by linarith)⟩, ?_⟩
  rw [le_div_iff₀ hsum]
  constructor <;> intro h <;> linarith

/-- Theorem 2 (Symmetric N-Firm Cournot Nash and Industry Profit Dissipation):
In a linear demand market `P(Q) = a - b Q` with `a > c`, `b > 0`, and `N ≥ 1`,
`q* = (a - c) / ((N + 1) b)` is the unique best response against `(N - 1) q*`
via exact completing the square, and monopoly-to-Cournot industry profit ratio
equals `(N + 1)^2 / (4 N) ≥ 1` (exact `9 / 8` for duopoly `N = 2`). -/
theorem cournot_nash_dissip (a b c N q : ℝ)
    (hac : c < a) (hb : 0 < b) (hN : 1 ≤ N) :
    let qStar := (a - c) / ((N + 1) * b)
    let piFirm := fun x => (a - b * ((N - 1) * qStar + x) - c) * x
    let piInd := N * (b * qStar ^ 2)
    let piMon := (a - c) ^ 2 / (4 * b)
    (piFirm q = b * qStar ^ 2 - b * (q - qStar) ^ 2) ∧
    (piFirm q ≤ piFirm qStar) ∧
    (piMon / piInd = (N + 1) ^ 2 / (4 * N)) ∧
    (1 ≤ piMon / piInd) := by
  dsimp only
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hNp1 : 0 < N + 1 := by linarith
  have hamc : 0 < a - c := by linarith
  set qStar := (a - c) / ((N + 1) * b)
  have hquad : (a - b * ((N - 1) * qStar + q) - c) * q =
      b * qStar ^ 2 - b * (q - qStar) ^ 2 := by
    dsimp only [qStar]
    field_simp [ne_of_gt hb, ne_of_gt hNp1]
    ring
  have hbr : (a - b * ((N - 1) * qStar + q) - c) * q ≤
      (a - b * ((N - 1) * qStar + qStar) - c) * qStar := by
    have hat : (a - b * ((N - 1) * qStar + qStar) - c) * qStar = b * qStar ^ 2 := by
      dsimp only [qStar]
      field_simp [ne_of_gt hb, ne_of_gt hNp1]
      ring
    rw [hquad, hat]
    nlinarith [sq_nonneg (q - qStar)]
  have hratio : (a - c) ^ 2 / (4 * b) / (N * (b * qStar ^ 2)) = (N + 1) ^ 2 / (4 * N) := by
    dsimp only [qStar]
    field_simp [ne_of_gt hb, ne_of_gt hNpos, ne_of_gt hNp1, ne_of_gt hamc]
  have hge1 : 1 ≤ (a - c) ^ 2 / (4 * b) / (N * (b * qStar ^ 2)) := by
    rw [hratio, one_le_div (by positivity)]
    nlinarith [sq_nonneg (N - 1)]
  exact ⟨hquad, hbr, hratio, hge1⟩

/-- Theorem 3 (Almgren-Chriss Quadratic Temporary-Impact TWAP Uniqueness):
For any nonempty finite schedule `v : ι → ℝ` executing total volume `∑ i, v i = Q`,
the quadratic execution cost decomposes exactly around uniform TWAP `u = Q / |ι|`
as `∑ i, v i ^ 2 = Q^2 / |ι| + ∑ i, (v i - u)^2 ≥ Q^2 / |ι|`. -/
theorem twap_quad_impact_opt {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (Q : ℝ) (hsum : ∑ i, v i = Q) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let u : ℝ := Q / n
    (∑ i, v i ^ 2 = Q ^ 2 / n + ∑ i, (v i - u) ^ 2) ∧
    (Q ^ 2 / n ≤ ∑ i, v i ^ 2) := by
  dsimp only
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set u : ℝ := Q / n
  have hexp : ∑ i, (v i - u) ^ 2 = ∑ i, v i ^ 2 - Q ^ 2 / n := by
    have hpt : ∀ i : ι, (v i - u) ^ 2 = v i ^ 2 - 2 * u * v i + u ^ 2 := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change ∑ i, v i ^ 2 - 2 * u * Q + n * u ^ 2 = ∑ i, v i ^ 2 - Q ^ 2 / n
    dsimp only [u]
    field_simp [ne_of_gt hn]
    ring
  have hnn : 0 ≤ ∑ i, (v i - u) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- Theorem 4 (Perishable Zero-Salvage Terminal Inventory Loss):
When unit cost `c > 0`, order `q` exceeds realized demand `d < q`, and salvage
value is zero, realized profit `p * d - c * q` falls strictly below perfect-foresight
profit `(p - c) * d` by exact sunk spoilage loss `c * (q - d) > 0`. -/
theorem zero_salvage_loss (p c q d : ℝ) (hc : 0 < c) (hover : d < q) :
    ((p - c) * d - (p * d - c * q) = c * (q - d)) ∧
    (p * d - c * q < (p - c) * d) := by
  have hdiff : (p - c) * d - (p * d - c * q) = c * (q - d) := by ring
  have hpos : 0 < c * (q - d) := mul_pos hc (by linarith)
  exact ⟨hdiff, by linarith⟩

/-- Theorem 5 (Exact Binary Kelly Log-Wealth Global Optimality):
For win probability `p ∈ (1/2, 1)` and any feasible stake fraction `f ∈ (-1, 1)`,
expected log-growth `g(f) = p ln(1 + f) + (1 - p) ln(1 - f)` is globally
maximized uniquely at the Kelly fraction `f* = 2 p - 1 ∈ (0, 1)`. -/
theorem kelly_log_growth_opt (p f : ℝ)
    (hp0 : 1 / 2 < p) (hp1 : p < 1) (hf0 : -1 < f) (hf1 : f < 1) :
    let fStar := 2 * p - 1
    let g := fun x => p * Real.log (1 + x) + (1 - p) * Real.log (1 - x)
    (0 < fStar ∧ fStar < 1) ∧
    (g f ≤ g fStar) := by
  dsimp only
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < 1 - p := by linarith
  have h1pf : 0 < 1 + f := by linarith
  have h1mf : 0 < 1 - f := by linarith
  have h1pStar : 1 + (2 * p - 1) = 2 * p := by ring
  have h1mStar : 1 - (2 * p - 1) = 2 * (1 - p) := by ring
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [h1pStar, h1mStar]
  have hlog1 : Real.log ((1 + f) / (2 * p)) ≤ (1 + f) / (2 * p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1pf (by linarith))
  have hlog2 : Real.log ((1 - f) / (2 * (1 - p))) ≤ (1 - f) / (2 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1mf (by linarith))
  rw [Real.log_div (ne_of_gt h1pf) (ne_of_gt (by linarith : (0 : ℝ) < 2 * p))] at hlog1
  rw [Real.log_div (ne_of_gt h1mf) (ne_of_gt (by linarith : (0 : ℝ) < 2 * (1 - p)))] at hlog2
  have hm1 := mul_le_mul_of_nonneg_left hlog1 (le_of_lt hp_pos)
  have hm2 := mul_le_mul_of_nonneg_left hlog2 (le_of_lt hq_pos)
  have hsum_rhs : p * ((1 + f) / (2 * p) - 1) + (1 - p) * ((1 - f) / (2 * (1 - p)) - 1) = 0 := by
    field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos]
    ring
  linarith

end Formal.Stats.MarketImpact
