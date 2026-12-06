import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

/-!
# Little's law on a finite sample path, and algebra of the Pollaczek-Khinchine formula

**Genuine content.**

* `littles_law_finite_trace`: for a finite deterministic trace of `m` customers with arrival
  times `a i` and departure times `d i` (`0 ≤ a i ≤ d i ≤ T`), the integral over `[0, T]` of the
  number in system `N(t) = #{i | a i ≤ t < d i}` equals `∑ (d i - a i)`.  Hence the time-average
  number in system equals the arrival rate times the mean sojourn time (`little_time_average`).
  This is Little's law as a sample-path identity (Stidham 1974; El-Taha–Stidham 1999).
* `pkWait_of_mean_value`: the Pollaczek-Khinchine mean-wait formula is the solution of the
  mean-value equations `Lq = λ Wq` and `Wq = Lq E[S] + λ E[S²]/2`.  These two equations
  (Little plus the PASTA/residual-service argument) are **modelling assumptions** here;
  deriving them from an M/G/1 probability model is not formalized.

**Formula algebra (not probability theory).**  `pkWait`, `kingmanApprox` are closed-form
*definitions*.  The remaining theorems are properties of those formulas (monotonicity, ratio
identities, `1/(1-ρ)` blow-up).  They say nothing about an actual G/G/1 queue; Kingman's formula
is a heavy-traffic *approximation* (Kingman 1961, 1962), not an identity.
-/

namespace Formal.Stats.QueueTraffic

open MeasureTheory Set
open scoped BigOperators

/-! ### Little's law on a finite trace -/

/-- Number of customers in system at time `t`: `#{i | a i ≤ t < d i}`, written as a sum of
indicators of `[a i, d i)`. -/
noncomputable def occupancy {m : ℕ} (a d : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (Set.Ico (a i) (d i)).indicator (fun _ => (1 : ℝ)) t

lemma integral_indicator_Ico (a d T : ℝ) (ha : 0 ≤ a) (had : a ≤ d) (hdT : d ≤ T) :
    ∫ t in (0 : ℝ)..T, (Set.Ico a d).indicator (fun _ => (1 : ℝ)) t = d - a := by
  have hT : (0 : ℝ) ≤ T := le_trans ha (le_trans had hdT)
  rw [intervalIntegral.integral_of_le hT, integral_indicator_const _ measurableSet_Ico,
    Measure.real, Measure.restrict_apply measurableSet_Ico]
  have hsub1 : Set.Ioo a d ⊆ Set.Ico a d ∩ Set.Ioc 0 T := by
    intro t ht
    exact ⟨⟨ht.1.le, ht.2⟩, ⟨lt_of_le_of_lt ha ht.1, le_trans ht.2.le hdT⟩⟩
  have hsub2 : Set.Ico a d ∩ Set.Ioc 0 T ⊆ Set.Icc a d := fun t ht => ⟨ht.1.1, ht.1.2.le⟩
  have hlo := measure_mono (μ := volume) hsub1
  have hhi := measure_mono (μ := volume) hsub2
  rw [Real.volume_Ioo] at hlo
  rw [Real.volume_Icc] at hhi
  have h1 : volume (Set.Ico a d ∩ Set.Ioc 0 T) = ENNReal.ofReal (d - a) :=
    le_antisymm hhi hlo
  simp only [smul_eq_mul, mul_one]
  rw [h1, ENNReal.toReal_ofReal (sub_nonneg.mpr had)]

/-- **Little's law on a finite trace.**  If customer `i` is in the system during `[a i, d i)`
with `0 ≤ a i ≤ d i ≤ T`, then `∫₀ᵀ N(t) dt = ∑ᵢ (d i - a i)`: the area under the occupancy
curve is the total time spent in the system. -/
theorem littles_law_finite_trace {m : ℕ} (a d : Fin m → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (ha : ∀ i, 0 ≤ a i) (had : ∀ i, a i ≤ d i) (hdT : ∀ i, d i ≤ T) :
    ∫ t in (0 : ℝ)..T, occupancy a d t = ∑ i, (d i - a i) := by
  unfold occupancy
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_indicator_Ico (a i) (d i) T (ha i) (had i) (hdT i)
  · intro i _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Ico

/-- **Little's law, time-average form.**  For `m > 0` customers on `[0, T]`, `T > 0`, the time
average number in system `L = (1/T) ∫₀ᵀ N` equals `λ W` with `λ = m / T` (arrival rate) and
`W = (∑ᵢ (d i - a i)) / m` (mean sojourn time). -/
theorem little_time_average {m : ℕ} (hm : 0 < m) (a d : Fin m → ℝ) (T : ℝ) (hT : 0 < T)
    (ha : ∀ i, 0 ≤ a i) (had : ∀ i, a i ≤ d i) (hdT : ∀ i, d i ≤ T) :
    (1 / T) * ∫ t in (0 : ℝ)..T, occupancy a d t =
      ((m : ℝ) / T) * ((∑ i, (d i - a i)) / (m : ℝ)) := by
  rw [littles_law_finite_trace a d T hT.le ha had hdT]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

/-! ### Pollaczek-Khinchine formula -/

/-- The Pollaczek-Khinchine closed form `ρ E[S] (1 + cs²) / (2 (1 - ρ))`.  This is a *definition*;
`pkWait_of_mean_value` shows which equations it solves. -/
noncomputable def pkWait (rho es cs2 : ℝ) : ℝ :=
  rho * es * (1 + cs2) / (2 * (1 - rho))

/-- **Mean-value derivation of P-K** (Harchol-Balter, *Performance Modeling and Design
of Computer Systems*, ch. 23).  Modelling assumptions (hypotheses `hlittle`, `hmv`):
`Lq = λ Wq` (Little) and `Wq = Lq E[S] + λ E[S²]/2` (a Poisson arrival sees `Lq` waiting customers,
each costing `E[S]`, plus the residual service of the one in service, whose mean contribution is
`ρ · E[S²]/(2E[S]) = λ E[S²]/2`).  With `E[S²] = E[S]² (1 + cs²)` and `ρ = λ E[S] < 1`,
the unique solution is `Wq = pkWait ρ E[S] cs²`. -/
theorem pkWait_of_mean_value (lam es cs2 Wq Lq : ℝ)
    (hrho : lam * es < 1)
    (hlittle : Lq = lam * Wq)
    (hmv : Wq = Lq * es + lam * (es ^ 2 * (1 + cs2)) / 2) :
    Wq = pkWait (lam * es) es cs2 := by
  unfold pkWait
  have h1 : 0 < 1 - lam * es := by linarith
  have hlin : Wq * (1 - lam * es) = lam * (es ^ 2 * (1 + cs2)) / 2 := by
    rw [hlittle] at hmv; nlinarith [hmv]
  rw [eq_div_iff (by positivity)]
  nlinarith [hlin]

/-- Properties of the formula: deterministic service (`cs² = 0`, M/D/1) gives half the
`pkWait` of exponential service (`cs² = 1`, M/M/1), and `pkWait` is strictly increasing in `cs²`. -/
theorem pk_md1_vs_mm1_half (rho es c1 c2 : ℝ)
    (hr0 : 0 < rho) (hr1 : rho < 1) (hes : 0 < es) (h12 : c1 < c2) :
    (pkWait rho es 0 = pkWait rho es 1 / 2) ∧
    (pkWait rho es c1 < pkWait rho es c2) := by
  unfold pkWait
  have h1mr : 0 < 1 - rho := by linarith
  refine ⟨?_, ?_⟩
  · field_simp [ne_of_gt h1mr]
    ring
  · apply div_lt_div_of_pos_right _ (by linarith)
    have hre : 0 < rho * es := mul_pos hr0 hes
    nlinarith

/-- With `E[S] = 1/μ` and `cs² = 1`, `pkWait` is the M/M/1 waiting time `ρ / (μ (1 - ρ))`. -/
theorem pkWait_mm1 (rho mu : ℝ) (hr1 : rho < 1) (hmu : 0 < mu) :
    pkWait rho (1 / mu) 1 = rho / (mu * (1 - rho)) := by
  unfold pkWait
  have h1mr : 1 - rho ≠ 0 := by linarith
  field_simp
  ring

/-- Formula property: slack `0 < 1 - ρ ≤ ε` forces `pkWait ≥ ρ E[S](1 + cs²)/(2ε)`. -/
theorem heavy_traffic_blow (rho es cs2 eps : ℝ)
    (hr0 : 0 < rho) (hr1 : rho < 1) (hes : 0 < es) (hcs : 0 ≤ cs2)
    (hslack : 1 - rho ≤ eps) :
    rho * es * (1 + cs2) / (2 * eps) ≤ pkWait rho es cs2 := by
  unfold pkWait
  have hnum : 0 ≤ rho * es * (1 + cs2) := by positivity
  have hd : 0 < 2 * (1 - rho) := by linarith
  exact div_le_div_of_nonneg_left hnum hd (by linarith)

/-- **Speed-up scaling for the formula** (single fast server vs. separate slow queues at equal
utilization): service `k` times faster (`E[S] ↦ E[S]/k`) divides `pkWait` by exactly `k`.
(This is a scaling property of `pkWait`, not a comparison of M/M/k with k×M/M/1.) -/
theorem pkWait_speedup (rho es cs2 k : ℝ) (hr0 : 0 < rho) (hr1 : rho < 1) (hes : 0 < es)
    (hcs : 0 ≤ cs2) (hk : 1 < k) :
    (pkWait rho (es / k) cs2 = pkWait rho es cs2 / k) ∧
    (pkWait rho (es / k) cs2 < pkWait rho es cs2) := by
  have hk0 : 0 < k := lt_trans zero_lt_one hk
  have h1mr : 0 < 1 - rho := by linarith
  have heq : pkWait rho (es / k) cs2 = pkWait rho es cs2 / k := by
    unfold pkWait; field_simp
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < pkWait rho es cs2 := by
    unfold pkWait; positivity
  exact div_lt_self hpos hk

/-- Kingman's heavy-traffic *approximation* `(ρ/(1-ρ)) · ((ca² + cs²)/2) · E[S]` for the mean wait
in a G/G/1 queue (Kingman 1961, 1962), taken here as a definition. -/
noncomputable def kingmanApprox (rho ca2 cs2 es : ℝ) : ℝ :=
  (rho / (1 - rho)) * ((ca2 + cs2) / 2) * es

/-- Formula property: `kingmanApprox` is strictly increasing in the arrival variability `ca²`
and in utilization `ρ ∈ (0,1)`.  No statement about an actual G/G/1 queue is made. -/
theorem kingmanApprox_mono (rho1 rho2 ca1 ca2 cs es : ℝ)
    (hr1 : 0 < rho1) (hr12 : rho1 < rho2) (hr2 : rho2 < 1)
    (hca12 : ca1 < ca2) (hpos : 0 < ca1 + cs) (hes : 0 < es) :
    (kingmanApprox rho1 ca1 cs es < kingmanApprox rho1 ca2 cs es) ∧
    (kingmanApprox rho1 ca1 cs es < kingmanApprox rho2 ca1 cs es) := by
  unfold kingmanApprox
  have hd1 : 0 < 1 - rho1 := by linarith
  have hd2 : 0 < 1 - rho2 := by linarith
  have hr_pos : 0 < rho1 / (1 - rho1) := div_pos hr1 hd1
  have hvar_pos : 0 < (ca1 + cs) / 2 := by linarith
  have h1 : (rho1 / (1 - rho1)) * ((ca1 + cs) / 2) * es <
      (rho1 / (1 - rho1)) * ((ca2 + cs) / 2) * es := by
    have hlt : (ca1 + cs) / 2 < (ca2 + cs) / 2 := by linarith
    have hm := mul_lt_mul_of_pos_left hlt hr_pos
    exact mul_lt_mul_of_pos_right hm hes
  have h2 : (rho1 / (1 - rho1)) * ((ca1 + cs) / 2) * es <
      (rho2 / (1 - rho2)) * ((ca1 + cs) / 2) * es := by
    have hratio : rho1 / (1 - rho1) < rho2 / (1 - rho2) := by
      rw [div_lt_div_iff₀ hd1 hd2]
      nlinarith
    have hm := mul_lt_mul_of_pos_right hratio hvar_pos
    exact mul_lt_mul_of_pos_right hm hes
  exact ⟨h1, h2⟩

end Formal.Stats.QueueTraffic
