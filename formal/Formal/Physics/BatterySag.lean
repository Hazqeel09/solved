import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

/-!
# Battery equivalent circuit: maximum power transfer (with uniqueness) and Peukert-law discharge

Substantive results:
* `max_power_transfer`: for a Thevenin source (`Voc`, `Rint`), load power as a function of
  current attains its maximum `Voc^2/(4 Rint)` exactly at `I = Voc/(2 Rint)`, and only there.
* `max_power_transfer_load`: the same in load-resistance form `P(R) = Voc^2 R/(R+Rint)^2`:
  `P(R) ≤ Voc^2/(4 Rint)` with equality iff `R = Rint`; efficiency `R/(R+Rint)` is `1/2` there
  and strictly increasing in `R`.
* `peukert_constant_current_optimal`: under Peukert's law (capacity drain rate `I^k`, `k > 1`)
  delivering a fixed charge `Q` in fixed total time `T` over time slots of positive lengths, the
  total Peukert drain `∑ τ_i I_i^k` is at least `T (Q/T)^k`, with equality iff the current is
  the same in every slot (Jensen with strict convexity of `x ↦ x^k`).

Elementary leftovers, kept and relabelled as such: `elec_efficiency_law`, `thrust_sag_collapse`,
`peukert_cap_decay`, `sprint_hover_trade`.
-/

namespace Formal.Physics.BatterySag

/-- Maximum power transfer in current form. For `Voc, Rint > 0`, load power `P(I) = I (Voc - I Rint)`
satisfies `P(I) = Pmax - Rint (I - I*)^2` with `I* = Voc/(2 Rint)`, `Pmax = Voc^2/(4 Rint)`;
hence `P(I) ≤ Pmax`, `P(I*) = Pmax`, and `P(I) = Pmax ↔ I = I*` (unique maximizer). -/
theorem max_power_transfer (Voc Rint I : ℝ)
    (_hV : 0 < Voc) (hR : 0 < Rint) :
    let Istar := Voc / (2 * Rint)
    let Pmax := Voc ^ 2 / (4 * Rint)
    (I * (Voc - I * Rint) = Pmax - Rint * (I - Istar) ^ 2) ∧
    (I * (Voc - I * Rint) ≤ Pmax) ∧
    (Istar * (Voc - Istar * Rint) = Pmax) ∧
    (I * (Voc - I * Rint) = Pmax ↔ I = Istar) := by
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
  refine ⟨hid, hle, hatt, ?_⟩
  constructor
  · intro h
    rw [hid] at h
    have h0 : Rint * (I - Voc / (2 * Rint)) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 (ne_of_gt hR)
    · have := pow_eq_zero_iff (two_ne_zero) |>.mp h1
      linarith
  · intro h
    rw [h]
    exact hatt

/-- Maximum power transfer in load-resistance form. For `Voc, Rint, R > 0` the power delivered to a
resistive load is `P(R) = Voc^2 R/(R+Rint)^2`. Then `P(R) ≤ Voc^2/(4 Rint)`, with equality iff
`R = Rint`; the efficiency `R/(R+Rint)` equals `1/2` at `R = Rint` and is strictly increasing in `R`. -/
theorem max_power_transfer_load (Voc Rint R R' : ℝ)
    (hV : 0 < Voc) (hRi : 0 < Rint) (hR : 0 < R) (hR' : 0 < R') :
    (Voc ^ 2 * R / (R + Rint) ^ 2 ≤ Voc ^ 2 / (4 * Rint)) ∧
    (Voc ^ 2 * R / (R + Rint) ^ 2 = Voc ^ 2 / (4 * Rint) ↔ R = Rint) ∧
    (Rint / (Rint + Rint) = 1 / 2) ∧
    (R < R' → R / (R + Rint) < R' / (R' + Rint)) := by
  have hd : 0 < (R + Rint) ^ 2 := by positivity
  have hid : Voc ^ 2 / (4 * Rint) - Voc ^ 2 * R / (R + Rint) ^ 2 =
      Voc ^ 2 * (R - Rint) ^ 2 / (4 * Rint * (R + Rint) ^ 2) := by
    field_simp
    ring
  have hnn : 0 ≤ Voc ^ 2 * (R - Rint) ^ 2 / (4 * Rint * (R + Rint) ^ 2) := by positivity
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have h0 : Voc ^ 2 * (R - Rint) ^ 2 / (4 * Rint * (R + Rint) ^ 2) = 0 := by linarith
      have hden : 0 < 4 * Rint * (R + Rint) ^ 2 := by positivity
      rw [div_eq_zero_iff] at h0
      rcases h0 with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 (by positivity)
        · have := pow_eq_zero_iff (two_ne_zero) |>.mp h2
          linarith
      · exact absurd h1 (ne_of_gt hden)
    · intro h
      subst h
      field_simp
      ring
  · field_simp
    norm_num
  · intro hlt
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- Elementary (algebra; relabelled). Electrical efficiency decay:
The terminal efficiency `η(I) = 1 - I * Rint / Voc` strictly decreases with `I`,
equals `1/2` at maximum power `I* = Voc / (2 Rint)`, and lies in `(0, 1)`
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

/-- Elementary (algebra, `(1-s)^2 < 1-s`; relabelled). Thrust loss under voltage sag, taking thrust proportional to the squared voltage fraction as a premise:
Under fractional voltage sag `s ∈ (0, 1)` and nominal thrust `T0 > 0`, quadratic
thrust `T0 * (1 - s)^2` drops strictly below linear loss `T0 * (1 - s)` with
fractional thrust loss `1 - (1 - s)^2 = s * (2 - s) > s`. -/
theorem thrust_sag_collapse (T0 s : ℝ)
    (hT0 : 0 < T0) (hs0 : 0 < s) (hs1 : s < 1) :
    (T0 * (1 - s) ^ 2 < T0 * (1 - s)) ∧
    (1 - (1 - s) ^ 2 = s * (2 - s)) ∧
    (s < 1 - (1 - s) ^ 2) := by
  have h1 : (1 - s) ^ 2 < 1 - s := by nlinarith
  refine ⟨mul_lt_mul_of_pos_left h1 hT0, by ring, by nlinarith⟩

/-- Elementary (monotonicity of `rpow`; relabelled). Peukert effective capacity decay:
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

/-- Elementary (affine function; relabelled). Hover-vs-sprint mission energy:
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

/-- **Constant current is Peukert-optimal.** Let `k > 1`, slots `i` of positive length `τ i` with
nonnegative currents `I i`, total time `T = ∑ τ i`, delivered charge `Q = ∑ τ i I i`. The Peukert
drain (capacity fraction up to the constant `1/C_p`) is `∑ τ i (I i)^k`. Then
`T (Q/T)^k ≤ ∑ τ i (I i)^k`, with equality iff all currents are equal (to `Q/T`). -/
theorem peukert_constant_current_optimal {ι : Type*} [Fintype ι] [Nonempty ι]
    (τ I : ι → ℝ) (k : ℝ) (hk : 1 < k) (hτ : ∀ i, 0 < τ i) (hI : ∀ i, 0 ≤ I i) :
    let T := ∑ i, τ i
    let Q := ∑ i, τ i * I i
    T * (Q / T) ^ k ≤ ∑ i, τ i * I i ^ k ∧
      (T * (Q / T) ^ k = ∑ i, τ i * I i ^ k ↔ ∀ i j, I i = I j) := by
  intro T Q
  have hT : 0 < T := Finset.sum_pos (fun i _ => hτ i) Finset.univ_nonempty
  have hw0 : ∀ i ∈ (Finset.univ : Finset ι), 0 < τ i / T := fun i _ => div_pos (hτ i) hT
  have hw1 : ∑ i, τ i / T = 1 := by
    rw [← Finset.sum_div]; exact div_self (ne_of_gt hT)
  have hmem : ∀ i ∈ (Finset.univ : Finset ι), I i ∈ Set.Ici (0 : ℝ) := fun i _ => hI i
  have hsc := strictConvexOn_rpow hk
  have hmean : ∑ i, (τ i / T) • I i = Q / T := by
    simp only [smul_eq_mul, Q, Finset.sum_div, div_mul_eq_mul_div]
  have hrhs : ∑ i, (τ i / T) • I i ^ k = (∑ i, τ i * I i ^ k) / T := by
    simp only [smul_eq_mul, Finset.sum_div, div_mul_eq_mul_div]
  have hle := hsc.convexOn.map_sum_le (fun i hi => (hw0 i hi).le) hw1 hmem
  have heq := hsc.map_sum_eq_iff_of_pos hw0 hw1 hmem
  simp only [hmean, hrhs] at hle heq
  have hTne : T ≠ 0 := ne_of_gt hT
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hle hT.le
    rwa [mul_div_cancel₀ _ hTne] at this
  · constructor
    · intro h
      have h' : (Q / T) ^ k = (∑ i, τ i * I i ^ k) / T := by
        field_simp at h ⊢
        linarith
      intro i j
      exact heq.mp h' (Finset.mem_univ i) (Finset.mem_univ j)
    · intro h
      have h' := heq.mpr (fun i _ j _ => h i j)
      rw [h', mul_div_cancel₀ _ hTne]

end Formal.Physics.BatterySag
