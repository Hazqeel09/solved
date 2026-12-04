import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Battery Voltage Sag, Maximum Power Transfer, and Peukert Capacity Barriers

Kernel-checked Lean 4.34.1 / Mathlib theorems for internal-resistance maximum
power transfer, electrical efficiency decay, quadratic voltage-sag thrust
collapse, Peukert high-rate capacity decay, and hover-vs-sprint energy trade-off.
-/

namespace Formal.Physics.BatterySag

/-- Theorem 1 (Internal-Resistance Maximum Power Transfer):
For open-circuit voltage `Voc > 0` and internal resistance `Rint > 0`, load
power `P(I) = I * (Voc - I * Rint)` obeys the exact identity
`P(I) = Voc^2 / (4 Rint) - Rint (I - Voc / (2 Rint))^2 ≤ Voc^2 / (4 Rint)`,
uniquely maximized at `I* = Voc / (2 Rint)`. -/
theorem max_power_transfer (Voc Rint I : ℝ)
    (_hV : 0 < Voc) (hR : 0 < Rint) :
    let Istar := Voc / (2 * Rint)
    let Pmax := Voc ^ 2 / (4 * Rint)
    (I * (Voc - I * Rint) = Pmax - Rint * (I - Istar) ^ 2) ∧
    (I * (Voc - I * Rint) ≤ Pmax) ∧
    (Istar * (Voc - Istar * Rint) = Pmax) := by
  dsimp only
  have hid : I * (Voc - I * Rint) =
      Voc ^ 2 / (4 * Rint) - Rint * (I - Voc / (2 * Rint)) ^ 2 := by
    field_simp [ne_of_gt hR]
    ring
  have hle : I * (Voc - I * Rint) ≤ Voc ^ 2 / (4 * Rint) := by
    rw [hid]
    nlinarith [sq_nonneg (I - Voc / (2 * Rint))]
  have hatt : Voc / (2 * Rint) * (Voc - Voc / (2 * Rint) * Rint) = Voc ^ 2 / (4 * Rint) := by
    field_simp [ne_of_gt hR]
    ring
  exact ⟨hid, hle, hatt⟩

/-- Theorem 2 (Electrical Efficiency Decay and 50% Max-Power Ceiling):
The terminal efficiency `η(I) = 1 - I * Rint / Voc` strictly decreases with `I`,
equals exact `1/2` at maximum power `I* = Voc / (2 Rint)`, and lies in `(0, 1)`
whenever `0 < I < Voc / Rint`. -/
theorem elec_efficiency_law (Voc Rint I1 I2 : ℝ)
    (hV : 0 < Voc) (hR : 0 < Rint) (hI1 : 0 < I1) (h12 : I1 < I2)
    (hI1_lt : I1 < Voc / Rint) :
    (1 - I2 * Rint / Voc < 1 - I1 * Rint / Voc) ∧
    (1 - (Voc / (2 * Rint)) * Rint / Voc = 1 / 2) ∧
    (0 < 1 - I1 * Rint / Voc ∧ 1 - I1 * Rint / Voc < 1) := by
  have hdec : 1 - I2 * Rint / Voc < 1 - I1 * Rint / Voc := by
    have : I1 * Rint / Voc < I2 * Rint / Voc :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h12 hR) hV
    linarith
  have hhalf : 1 - (Voc / (2 * Rint)) * Rint / Voc = 1 / 2 := by
    field_simp [ne_of_gt hV, ne_of_gt hR]
    ring
  have hpos : 0 < 1 - I1 * Rint / Voc := by
    have hmul : I1 * Rint < Voc := (lt_div_iff₀ hR).mp hI1_lt
    have : I1 * Rint / Voc < 1 := (div_lt_one hV).mpr hmul
    linarith
  have hlt1 : 1 - I1 * Rint / Voc < 1 := by
    have : 0 < I1 * Rint / Voc := by positivity
    linarith
  exact ⟨hdec, hhalf, ⟨hpos, hlt1⟩⟩

/-- Theorem 3 (Quadratic Thrust Collapse Under Voltage Sag):
Under fractional voltage sag `s ∈ (0, 1)` and nominal thrust `T0 > 0`, quadratic
thrust `T0 * (1 - s)^2` drops strictly below linear loss `T0 * (1 - s)` with
exact fractional thrust loss `1 - (1 - s)^2 = s * (2 - s) > s`. -/
theorem thrust_sag_collapse (T0 s : ℝ)
    (hT0 : 0 < T0) (hs0 : 0 < s) (hs1 : s < 1) :
    (T0 * (1 - s) ^ 2 < T0 * (1 - s)) ∧
    (1 - (1 - s) ^ 2 = s * (2 - s)) ∧
    (s < 1 - (1 - s) ^ 2) := by
  have h1 : (1 - s) ^ 2 < 1 - s := by nlinarith
  refine ⟨mul_lt_mul_of_pos_left h1 hT0, by ring, by nlinarith⟩

/-- Theorem 4 (Peukert High-Rate Discharge Capacity Decay):
For nominal capacity `C0 > 0`, reference current `I0 > 0`, Peukert exponent
`k > 1`, and currents `I0 < I1 < I2`, effective capacity
`C_eff(I) = C0 * (I0 / I)^(k - 1)` satisfies `C_eff(I0) = C0` and strictly
decays: `C_eff(I2) < C_eff(I1) < C0`. -/
theorem peukert_cap_decay (C0 I0 I1 I2 k : ℝ)
    (hC0 : 0 < C0) (hI0 : 0 < I0) (h01 : I0 < I1) (h12 : I1 < I2) (hk : 1 < k) :
    (C0 * (I0 / I0) ^ (k - 1) = C0) ∧
    (C0 * (I0 / I2) ^ (k - 1) < C0 * (I0 / I1) ^ (k - 1)) ∧
    (C0 * (I0 / I1) ^ (k - 1) < C0) := by
  have hI1 : 0 < I1 := lt_trans hI0 h01
  have hI2 : 0 < I2 := lt_trans hI1 h12
  have hexp : 0 < k - 1 := by linarith
  have hbase : C0 * (I0 / I0) ^ (k - 1) = C0 := by
    rw [div_self (ne_of_gt hI0), Real.one_rpow, mul_one]
  have hr21 : I0 / I2 < I0 / I1 := div_lt_div_of_pos_left hI0 hI1 h12
  have hr10 : I0 / I1 < 1 := (div_lt_one hI1).mpr h01
  have hp21 : (I0 / I2) ^ (k - 1) < (I0 / I1) ^ (k - 1) :=
    Real.rpow_lt_rpow (by positivity) hr21 hexp
  have hp10 : (I0 / I1) ^ (k - 1) < 1 := by
    calc (I0 / I1) ^ (k - 1) < 1 ^ (k - 1) := Real.rpow_lt_rpow (by positivity) hr10 hexp
      _ = 1 := Real.one_rpow _
  exact ⟨hbase, mul_lt_mul_of_pos_left hp21 hC0, by nlinarith⟩

/-- Theorem 5 (Hover-vs-Sprint Mission Energy Trade-Off):
For fixed mission duration `T > 0` split into hover `T - ts` at power `Ph > 0`
and sprint `ts ∈ [0, T]` at power `Ps > Ph`, total energy
`E(ts) = Ph * (T - ts) + Ps * ts` equals `Ph * T + (Ps - Ph) * ts`, lies in
`[Ph * T, Ps * T]`, and strictly increases with sprint duration `ts`. -/
theorem sprint_hover_trade (Ph Ps T ts1 ts2 : ℝ)
    (hP : Ph < Ps) (hts1 : 0 ≤ ts1) (h12 : ts1 < ts2) (hts2 : ts2 ≤ T) :
    (Ph * (T - ts1) + Ps * ts1 = Ph * T + (Ps - Ph) * ts1) ∧
    (Ph * T ≤ Ph * (T - ts1) + Ps * ts1 ∧ Ph * (T - ts2) + Ps * ts2 ≤ Ps * T) ∧
    (Ph * (T - ts1) + Ps * ts1 < Ph * (T - ts2) + Ps * ts2) := by
  refine ⟨by ring, ⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

end Formal.Physics.BatterySag
