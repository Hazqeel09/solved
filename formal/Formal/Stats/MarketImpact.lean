import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Newsvendor, Cournot, quadratic-impact TWAP, spoilage arithmetic, and Kelly growth

Kernel-checked Lean 4 / Mathlib statements, all textbook facts:

* newsvendor marginal condition and optimality of the critical-fractile order quantity for a
  finite demand distribution (Arrow, Harris and Marschak 1951);
* symmetric linear-demand Cournot equilibrium (Cournot 1838): best-response uniqueness and the
  monopoly-to-Cournot industry-profit ratio;
* a quadratic-cost schedule is minimised exactly by the uniform schedule (the equal-split case of the
  linear-temporary-impact model of Almgren and Chriss 2001);
* an arithmetic identity for unsold stock with zero salvage value;
* binary Kelly criterion (Kelly 1956): the log-growth maximiser is unique.

No claim about market performance or profitability is made.
-/

namespace Formal.Stats.MarketImpact

open scoped BigOperators

/-- Result 1 (Newsvendor marginal condition):
For underage cost `cu > 0`, overage cost `co > 0`, and a number `F` (read as the demand
distribution function at the current order quantity), the marginal expected cost `co * F - cu * (1 - F) ≤ 0` holds iff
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


/-- Expected profit of ordering `q` units when demand `D` takes values in `{0, …, N}` with
`P(D = d) = w d`, unit price `p`, unit cost `c`, and zero salvage value:
`E[p · min(D, q) - c q]`. -/
def nvProfit (N : ℕ) (w : ℕ → ℝ) (p c : ℝ) (q : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (N + 1), w d * (p * ((min d q : ℕ) : ℝ) - c * (q : ℝ))

/-- Demand distribution function `F(q) = P(D ≤ q)`. -/
def nvCdf (N : ℕ) (w : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (N + 1), if d ≤ q then w d else 0

/-- Marginal value of the `(q+1)`-st unit: `π(q+1) - π(q) = p (1 - F(q)) - c`
(Arrow, Harris and Marschak 1951). -/
theorem nv_increment (N : ℕ) (w : ℕ → ℝ) (p c : ℝ) (hw : ∑ d ∈ Finset.range (N + 1), w d = 1)
    (q : ℕ) :
    nvProfit N w p c (q + 1) - nvProfit N w p c q = p * (1 - nvCdf N w q) - c := by
  unfold nvProfit nvCdf
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ d ∈ Finset.range (N + 1),
      w d * (p * ((min d (q + 1) : ℕ) : ℝ) - c * ((q + 1 : ℕ) : ℝ)) -
        w d * (p * ((min d q : ℕ) : ℝ) - c * (q : ℝ)) =
      p * (w d - (if d ≤ q then w d else 0)) - c * w d := by
    intro d _
    by_cases h : d ≤ q
    · have h1 : min d (q + 1) = d := min_eq_left (by omega)
      have h2 : min d q = d := min_eq_left h
      rw [h1, h2, if_pos h]; push_cast; ring
    · have h1 : min d (q + 1) = q + 1 := min_eq_right (by omega)
      have h2 : min d q = q := min_eq_right (by omega)
      rw [h1, h2, if_neg h]; push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hw]
  ring

lemma nvCdf_mono (N : ℕ) (w : ℕ → ℝ) (hw0 : ∀ d, 0 ≤ w d) {q r : ℕ} (h : q ≤ r) :
    nvCdf N w q ≤ nvCdf N w r := by
  unfold nvCdf
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hq : d ≤ q
  · rw [if_pos hq, if_pos (hq.trans h)]
  · rw [if_neg hq]
    split_ifs
    · exact hw0 d
    · exact le_refl _

/-- **Newsvendor optimality** (Arrow, Harris and Marschak 1951), finite demand
support, zero salvage and price `p > 0`. Let `ρ = (p - c)/p` (critical ratio `cu/(cu+co)` with
`cu = p - c`, `co = c`). If `q0` satisfies `F(q) < ρ` for every `q < q0` and `ρ ≤ F(q0)`
(i.e. `q0` is the smallest order quantity with `F(q0) ≥ ρ`), then `q0` maximises expected
profit over all integer order quantities `q`. -/
theorem newsvendor_optimal_order (N : ℕ) (w : ℕ → ℝ) (p c : ℝ)
    (hw0 : ∀ d, 0 ≤ w d) (hw : ∑ d ∈ Finset.range (N + 1), w d = 1) (hp : 0 < p)
    (q0 : ℕ) (hlo : ∀ q < q0, nvCdf N w q < (p - c) / p)
    (hhi : (p - c) / p ≤ nvCdf N w q0) (q : ℕ) :
    nvProfit N w p c q ≤ nvProfit N w p c q0 := by
  have hup : ∀ r ≥ q0, nvProfit N w p c (r + 1) ≤ nvProfit N w p c r := by
    intro r hr
    have h1 := nv_increment N w p c hw r
    have h2 : (p - c) / p ≤ nvCdf N w r := hhi.trans (nvCdf_mono N w hw0 hr)
    rw [div_le_iff₀ hp] at h2
    nlinarith
  have hdown : ∀ r < q0, nvProfit N w p c r ≤ nvProfit N w p c (r + 1) := by
    intro r hr
    have h1 := nv_increment N w p c hw r
    have h2 := hlo r hr
    rw [lt_div_iff₀ hp] at h2
    nlinarith
  rcases le_total q0 q with h | h
  · induction q, h using Nat.le_induction with
    | base => exact le_refl _
    | succ r hr ih => exact (hup r hr).trans ih
  · have key : ∀ k, k ≤ q0 → nvProfit N w p c (q0 - k) ≤ nvProfit N w p c q0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have e : q0 - (k + 1) + 1 = q0 - k := by omega
        have := hdown (q0 - (k + 1)) (by omega)
        rw [e] at this
        exact this.trans (ih (by omega))
    have := key (q0 - q) (by omega)
    rwa [show q0 - (q0 - q) = q by omega] at this

/-- Result 4 (Symmetric N-Firm Cournot Nash and industry profit ratio):
In a linear demand market `P(Q) = a - b Q` with `a > c`, `b > 0`, and `N ≥ 1`,
`q* = (a - c) / ((N + 1) b)` is the unique maximiser of firm profit against `(N - 1)` rivals each producing `q*`
(completing the square; `N` is a real number `≥ 1` here, and quantities are unconstrained reals), and monopoly-to-Cournot industry profit ratio
equals `(N + 1)^2 / (4 N) ≥ 1` (`9 / 8` for duopoly `N = 2`). -/
theorem cournot_nash_dissip (a b c N q : ℝ)
    (hac : c < a) (hb : 0 < b) (hN : 1 ≤ N) :
    let qStar := (a - c) / ((N + 1) * b)
    let piFirm := fun x => (a - b * ((N - 1) * qStar + x) - c) * x
    let piInd := N * (b * qStar ^ 2)
    let piMon := (a - c) ^ 2 / (4 * b)
    (piFirm q = b * qStar ^ 2 - b * (q - qStar) ^ 2) ∧
    (piFirm q ≤ piFirm qStar) ∧
    (piMon / piInd = (N + 1) ^ 2 / (4 * N)) ∧
    (1 ≤ piMon / piInd) ∧
    (piFirm q = piFirm qStar → q = qStar) := by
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
  have huniq : (a - b * ((N - 1) * qStar + q) - c) * q =
      (a - b * ((N - 1) * qStar + qStar) - c) * qStar → q = qStar := by
    intro h
    have hat : (a - b * ((N - 1) * qStar + qStar) - c) * qStar = b * qStar ^ 2 := by
      dsimp only [qStar]
      field_simp [ne_of_gt hb, ne_of_gt hNp1]
      ring
    have h1 : b * (q - qStar) ^ 2 = 0 := by
      have := hquad
      rw [hat] at h
      linarith
    have h2 : (q - qStar) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h (ne_of_gt hb)
      · exact h
    have := pow_eq_zero_iff (two_ne_zero) |>.mp h2
    linarith
  exact ⟨hquad, hbr, hratio, hge1, huniq⟩

/-- Result 5 (Equal-split minimises quadratic cost, with uniqueness; the TWAP case of Almgren-Chriss temporary impact):
For any nonempty finite schedule `v : ι → ℝ` executing total volume `∑ i, v i = Q`,
the quadratic execution cost decomposes exactly around uniform TWAP `u = Q / |ι|`
as `∑ i, v i ^ 2 = Q^2 / |ι| + ∑ i, (v i - u)^2 ≥ Q^2 / |ι|`. -/
theorem twap_quad_impact_opt {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (Q : ℝ) (hsum : ∑ i, v i = Q) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let u : ℝ := Q / n
    (∑ i, v i ^ 2 = Q ^ 2 / n + ∑ i, (v i - u) ^ 2) ∧
    (Q ^ 2 / n ≤ ∑ i, v i ^ 2) ∧
    (∑ i, v i ^ 2 = Q ^ 2 / n → ∀ i, v i = u) := by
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
  refine ⟨by linarith, by linarith, fun heq i => ?_⟩
  have hz : ∑ i, (v i - u) ^ 2 = 0 := by linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i - u))).mp hz i
    (Finset.mem_univ i)
  have h0 : v i - u = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp this
  linarith

/-- Result 6 (Zero-salvage unsold-stock arithmetic identity):
When unit cost `c > 0`, order `q` exceeds realized demand `d < q`, and salvage
value is zero, realized profit `p * d - c * q` falls strictly below perfect-foresight
profit `(p - c) * d` by the sunk spoilage loss `c * (q - d) > 0`. -/
theorem zero_salvage_loss (p c q d : ℝ) (hc : 0 < c) (hover : d < q) :
    ((p - c) * d - (p * d - c * q) = c * (q - d)) ∧
    (p * d - c * q < (p - c) * d) := by
  have hdiff : (p - c) * d - (p * d - c * q) = c * (q - d) := by ring
  have hpos : 0 < c * (q - d) := mul_pos hc (by linarith)
  exact ⟨hdiff, by linarith⟩

/-- Result 7 (Binary Kelly criterion, uniqueness of the maximiser):
For win probability `p ∈ (1/2, 1)` and any feasible stake fraction `f ∈ (-1, 1)`,
expected log-growth `g(f) = p ln(1 + f) + (1 - p) ln(1 - f)` is globally
maximized uniquely at the Kelly fraction `f* = 2 p - 1 ∈ (0, 1)`. -/
theorem kelly_log_growth_opt (p f : ℝ)
    (hp0 : 1 / 2 < p) (hp1 : p < 1) (hf0 : -1 < f) (hf1 : f < 1) :
    let fStar := 2 * p - 1
    let g := fun x => p * Real.log (1 + x) + (1 - p) * Real.log (1 - x)
    (0 < fStar ∧ fStar < 1) ∧
    (g f ≤ g fStar) ∧
    (g f = g fStar → f = fStar) := by
  dsimp only
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < 1 - p := by linarith
  have h1pf : 0 < 1 + f := by linarith
  have h1mf : 0 < 1 - f := by linarith
  have h1pStar : 1 + (2 * p - 1) = 2 * p := by ring
  have h1mStar : 1 - (2 * p - 1) = 2 * (1 - p) := by ring
  have h2p : (0 : ℝ) < 2 * p := by linarith
  have h2q : (0 : ℝ) < 2 * (1 - p) := by linarith
  have hlog1 : Real.log ((1 + f) / (2 * p)) ≤ (1 + f) / (2 * p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1pf h2p)
  have hlog2 : Real.log ((1 - f) / (2 * (1 - p))) ≤ (1 - f) / (2 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1mf h2q)
  rw [Real.log_div (ne_of_gt h1pf) (ne_of_gt h2p)] at hlog1
  rw [Real.log_div (ne_of_gt h1mf) (ne_of_gt h2q)] at hlog2
  have hm1 := mul_le_mul_of_nonneg_left hlog1 (le_of_lt hp_pos)
  have hm2 := mul_le_mul_of_nonneg_left hlog2 (le_of_lt hq_pos)
  have hsum_rhs : p * ((1 + f) / (2 * p) - 1) + (1 - p) * ((1 - f) / (2 * (1 - p)) - 1) = 0 := by
    field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos]
    ring
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [h1pStar, h1mStar]
    linarith
  · intro heq
    rw [h1pStar, h1mStar] at heq
    by_contra hne
    have hx : (1 + f) / (2 * p) ≠ 1 := by
      intro h
      apply hne
      have := (div_eq_one_iff_eq (ne_of_gt h2p)).mp h
      linarith
    have hs := Real.log_lt_sub_one_of_pos (div_pos h1pf h2p) hx
    rw [Real.log_div (ne_of_gt h1pf) (ne_of_gt h2p)] at hs
    have hm1s := mul_lt_mul_of_pos_left hs hp_pos
    linarith

end Formal.Stats.MarketImpact
