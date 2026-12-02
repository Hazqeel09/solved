import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Perch-and-Ambush Energy Reduction, Erlang-B Blocking, Alternating Recharge, and Peclet Flux

Five exact queueing-theory and drift-diffusion theorems for intermittent perched agents:
1. `perch_energy_reduction`: Exact duty-cycle power ratio `ρ + (1 - ρ) (P_idle / P_fly)` strictly
   below 1 whenever `λ T_s < 1` and `P_idle < P_fly`.
2. `erlang_b_blocking_exact`: Exact Erlang-B blocking probabilities `B(1, a) = a / (1 + a)` and
   `B(2, a) = (a^2 / 2) / (1 + a + a^2 / 2)`, proving strict dominance `B(2, a) < B(1, a)` and
   quadratic low-traffic collapse `B(2, a) ≤ (a / 2) * B(1, a)`.
3. `alternating_zero_block`: Exact zero-downtime alternating-agent threshold
   `T_chg ≤ N / λ ↔ λ ≤ N * P_chg / E`, simplifying to `λ ≤ P_chg / E_s` when `E = N E_s`.
4. `peclet_flux_concentration`: Exact radial drift-diffusion Peclet flux enhancement
   `G(Pe) = Pe / (1 - exp(-Pe))`, proving the sharp global sandwich `max(1, Pe) < G(Pe) < 1 + Pe`
   for every `Pe > 0`.
5. `ambush_sortie_capacity`: Exact usable-energy sortie count ceiling `N ≤ (1 - η_res) E / (P_fly T_s)`.
-/

namespace Formal.Stats.PerchQueue

/-- **Theorem 1 (Perch-and-Ambush Duty-Cycle & Power Reduction Ratio).**
For active duty fraction `ρ ∈ [0, 1]`, flight power `P_fly > 0`, and idle standby power
`0 ≤ P_idle < P_fly`, average perch-and-ambush power `P_perch = ρ * P_fly + (1 - ρ) * P_idle`
satisfies:
(a) `P_perch / P_fly = ρ + (1 - ρ) * (P_idle / P_fly)`;
(b) `ρ < 1 → P_perch / P_fly < 1` (strict energy savings over continuous patrol);
(c) If `P_idle = 0`, then `P_perch / P_fly = ρ`. -/
theorem perch_energy_reduction {ρ Pfly Pidle : ℝ}
    (hPfly : 0 < Pfly) (hPidle : Pidle < Pfly) :
    let Pperch : ℝ := ρ * Pfly + (1 - ρ) * Pidle
    Pperch / Pfly = ρ + (1 - ρ) * (Pidle / Pfly) ∧
      (ρ < 1 → Pperch / Pfly < 1) ∧
      (Pidle = 0 → Pperch / Pfly = ρ) := by
  intro Pperch
  have hid : Pperch / Pfly = ρ + (1 - ρ) * (Pidle / Pfly) := by
    dsimp [Pperch]
    field_simp [ne_of_gt hPfly]
  refine ⟨hid, ?_, ?_⟩
  · intro hlt
    rw [hid]
    have hfrac : Pidle / Pfly < 1 := (div_lt_one hPfly).mpr hPidle
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hlt
    nlinarith
  · intro hz
    rw [hid, hz]
    ring

/-- **Theorem 2 (Erlang-B Exact 1-Server vs. 2-Server Blocking Dominance).**
For offered traffic `a > 0`, the Erlang-B loss probabilities `B₁(a) = a / (1 + a)` and
`B₂(a) = (a^2 / 2) / (1 + a + a^2 / 2)` satisfy:
(a) `0 < B₂(a) ∧ B₂(a) < B₁(a) ∧ B₁(a) < 1`;
(b) Quadratic low-traffic collapse: `B₂(a) ≤ (a / 2) * B₁(a)` for all `a > 0`. -/
theorem erlang_b_blocking_exact {a : ℝ} (ha : 0 < a) :
    let B1 : ℝ := a / (1 + a)
    let B2 : ℝ := (a ^ 2 / 2) / (1 + a + a ^ 2 / 2)
    0 < B2 ∧ B2 < B1 ∧ B1 < 1 ∧ B2 ≤ (a / 2) * B1 := by
  intro B1 B2
  have hd1 : 0 < 1 + a := by linarith
  have hd2 : 0 < 1 + a + a ^ 2 / 2 := by positivity
  refine ⟨by dsimp [B2]; positivity, ?_, ?_, ?_⟩
  · dsimp [B1, B2]
    rw [div_lt_div_iff₀ hd2 hd1]
    nlinarith [sq_pos_of_pos ha]
  · dsimp [B1]
    exact (div_lt_one hd1).mpr (by linarith)
  · dsimp [B1, B2]
    have hrhs : (a / 2) * (a / (1 + a)) = (a ^ 2 / 2) / (1 + a) := by ring
    rw [hrhs]
    exact div_le_div_of_nonneg_left (by positivity) hd1 (by nlinarith [sq_pos_of_pos ha])

/-- **Theorem 3 (Zero-Downtime Alternating-Agent Recharge Threshold).**
An agent with battery energy `E > 0` performing `N > 0` sorties at target arrival rate `λ > 0`
has active mission span `T_avail = N / λ` and recharge time `T_chg = E / P_chg` (`P_chg > 0`).
(a) Zero recharge blocking `T_chg ≤ T_avail` holds iff `λ ≤ N * P_chg / E`.
(b) When `E = N * E_s` (`E_s > 0`), this threshold simplifies to `λ ≤ P_chg / E_s` (independent of `E`). -/
theorem alternating_zero_block {E N rate Pchg Es : ℝ}
    (hE : 0 < E) (hN : 0 < N) (hr : 0 < rate) (hP : 0 < Pchg) (hEs : 0 < Es) :
    (E / Pchg ≤ N / rate ↔ rate ≤ N * Pchg / E) ∧
      (E = N * Es → N * Pchg / E = Pchg / Es) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      have h1 : E * rate ≤ N * Pchg := (div_le_div_iff₀ hP hr).mp h
      exact (le_div_iff₀ hE).mpr (by linarith)
    · intro h
      have h1 : rate * E ≤ N * Pchg := (le_div_iff₀ hE).mp h
      exact (div_le_div_iff₀ hP hr).mpr (by linarith)
  · intro hEeq
    rw [hEeq]
    field_simp [ne_of_gt hN, ne_of_gt hEs]

/-- **Theorem 4 (Steady-State Drift-Diffusion Peclet Flux Concentration Sandwich).**
For any strictly positive Peclet number `Pe > 0`, the radial drift-to-diffusion flux enhancement
factor `G(Pe) = Pe / (1 - exp(-Pe))` obeys the sharp universal two-sided sandwich:
`1 < G(Pe) ∧ Pe < G(Pe) ∧ G(Pe) < 1 + Pe`. -/
theorem peclet_flux_concentration {Pe : ℝ} (hPe : 0 < Pe) :
    let G : ℝ := Pe / (1 - Real.exp (-Pe))
    1 < G ∧ Pe < G ∧ G < 1 + Pe := by
  intro G
  have hexp_pos : 0 < Real.exp (-Pe) := Real.exp_pos (-Pe)
  have hexp_lt1 : Real.exp (-Pe) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hPe)
  have hden : 0 < 1 - Real.exp (-Pe) := sub_pos.mpr hexp_lt1
  refine ⟨?_, ?_, ?_⟩
  · dsimp [G]
    rw [one_lt_div hden]
    have hlt := Real.add_one_lt_exp (ne_of_lt (neg_lt_zero.mpr hPe))
    linarith
  · dsimp [G]
    rw [lt_div_iff₀ hden]
    nlinarith
  · dsimp [G]
    rw [div_lt_iff₀ hden]
    have hlt := Real.add_one_lt_exp (ne_of_gt hPe)
    have hmul : (1 + Pe) * Real.exp (-Pe) < Real.exp Pe * Real.exp (-Pe) :=
      mul_lt_mul_of_pos_right (by linarith) hexp_pos
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    nlinarith

/-- **Theorem 5 (Battery Reserve Sortie Capacity Law).**
With total battery energy `E > 0`, reserve fraction `η_res ∈ [0, 1)`, flight power `P_fly > 0`,
and sortie duration `T_s > 0`, executing `N ≥ 0` sorties stays within usable energy
`N * (P_fly * T_s) ≤ (1 - η_res) * E` iff `N ≤ (1 - η_res) * E / (P_fly * T_s)`. -/
theorem ambush_sortie_capacity {E ηres Pfly Ts N : ℝ}
    (hP : 0 < Pfly) (hT : 0 < Ts) :
    N * (Pfly * Ts) ≤ (1 - ηres) * E ↔ N ≤ (1 - ηres) * E / (Pfly * Ts) := by
  exact (le_div_iff₀ (mul_pos hP hT)).symm

end Formal.Stats.PerchQueue
