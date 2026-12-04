import Mathlib.Tactic

/-!
# Little's Law, Pollaczek-Khinchine M/G/1 Waiting Times, and Heavy-Traffic Walls

Kernel-checked Lean 4.34.1 / Mathlib theorems for Little's Law and queue
stability, Pollaczek-Khinchine M/G/1 waiting time with exact 2x M/D/1 vs. M/M/1
dominance, heavy-traffic 1/(1 - rho) explosion, Kingman G/G/1 variability
monotonicity, and multi-server pooling speedup.
-/

namespace Formal.Stats.QueueTraffic

/-- Pollaczek-Khinchine M/G/1 mean waiting time `W_q = ρ E_S (1 + cs2) / (2 (1 - ρ))`. -/
noncomputable def pkWait (rho es cs2 : ℝ) : ℝ :=
  rho * es * (1 + cs2) / (2 * (1 - rho))

/-- Theorem 1 (Little's Law and Queue Utilization Stability Threshold):
For arrival rate `λ > 0`, mean service time `es > 0`, and waiting times
`0 < W1 < W2`, traffic intensity `ρ = λ * es < 1` iff `λ < 1 / es`, and
mean occupancy `L = λ * W` strictly increases with `W`. -/
theorem littles_law_stab (lam es W1 W2 : ℝ)
    (hlam : 0 < lam) (hes : 0 < es) (h12 : W1 < W2) :
    (lam * es < 1 ↔ lam < 1 / es) ∧
    (lam * W1 < lam * W2) := by
  exact ⟨(lt_div_iff₀ hes).symm, mul_lt_mul_of_pos_left h12 hlam⟩

/-- Theorem 2 (Pollaczek-Khinchine Exact 2x M/D/1 vs. M/M/1 Superiority):
For utilization `ρ ∈ (0, 1)` and mean service time `es > 0`, deterministic
service (`cs2 = 0`, M/D/1) achieves exactly half the waiting time of exponential
service (`cs2 = 1`, M/M/1), and `pkWait` strictly increases with `cs2`. -/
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

/-- Theorem 3 (Heavy-Traffic 1 / (1 - rho) Waiting-Time Explosion):
Whenever utilization slack obeys `0 < 1 - ρ ≤ ε` (`ρ > 0, es > 0, cs2 ≥ 0`),
M/G/1 waiting time exceeds `ρ * es * (1 + cs2) / (2 * ε)`, diverging inversely
with remaining capacity slack `1 - ρ`. -/
theorem heavy_traffic_blow (rho es cs2 eps : ℝ)
    (hr0 : 0 < rho) (hr1 : rho < 1) (hes : 0 < es) (hcs : 0 ≤ cs2)
    (hslack : 1 - rho ≤ eps) :
    rho * es * (1 + cs2) / (2 * eps) ≤ pkWait rho es cs2 := by
  unfold pkWait
  have hnum : 0 ≤ rho * es * (1 + cs2) := by positivity
  have hd : 0 < 2 * (1 - rho) := by linarith
  exact div_le_div_of_nonneg_left hnum hd (by linarith)

/-- Theorem 4 (Kingman G/G/1 Variability Monotonicity):
Kingman's G/G/1 waiting-time law `(ρ / (1 - ρ)) * ((ca2 + cs2) / 2) * es`
strictly increases in arrival variability `ca2`, service variability `cs2`, and
utilization `ρ ∈ (0, 1)`. -/
theorem kingman_gg1_mono (rho1 rho2 ca1 ca2 cs es : ℝ)
    (hr1 : 0 < rho1) (hr12 : rho1 < rho2) (hr2 : rho2 < 1)
    (hca1 : 0 < ca1) (hca12 : ca1 < ca2) (hcs : 0 ≤ cs) (hes : 0 < es) :
    let W := fun r ca => (r / (1 - r)) * ((ca + cs) / 2) * es
    (W rho1 ca1 < W rho1 ca2) ∧
    (W rho1 ca1 < W rho2 ca1) := by
  dsimp only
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

/-- Theorem 5 (Single-Queue Multi-Server Pooling k-Fold Speedup):
Pooling `k > 1` independent rate-`μ` queues into a unified rate-`k μ` server
at identical utilization `ρ ∈ (0, 1)` reduces mean waiting time by exact factor `k`. -/
theorem pooling_wait_drop (rho mu k : ℝ)
    (hr0 : 0 < rho) (hr1 : rho < 1) (hmu : 0 < mu) (hk : 1 < k) :
    let wSep := rho / (mu * (1 - rho))
    let wPool := rho / (k * mu * (1 - rho))
    (wPool = wSep / k) ∧ (wPool < wSep) := by
  dsimp only
  have h1mr : 0 < 1 - rho := by linarith
  have hkpos : 0 < k := lt_trans zero_lt_one hk
  have hd_sep : 0 < mu * (1 - rho) := mul_pos hmu h1mr
  have heq : rho / (k * mu * (1 - rho)) = rho / (mu * (1 - rho)) / k := by
    field_simp [ne_of_gt hmu, ne_of_gt h1mr, ne_of_gt hkpos]
  have hlt : rho / (k * mu * (1 - rho)) < rho / (mu * (1 - rho)) := by
    apply div_lt_div_of_pos_left hr0 hd_sep
    nlinarith
  exact ⟨heq, hlt⟩

end Formal.Stats.QueueTraffic
