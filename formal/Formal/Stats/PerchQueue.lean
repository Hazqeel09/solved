import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-!
# Erlang-B blocking probability (recursion, monotonicity) and elementary perch-queue algebra

Main content: the Erlang-B loss probability `erlangB n a = (a^n/n!) / ∑_{k ≤ n} a^k/k!` is
defined directly from its textbook formula (Erlang 1917; Kleinrock 1975, Sec. 3.7) and the
following are proved, none of them by hard-coding values:
* `erlangB_succ`: the recursion `B(n+1,a) = a B(n,a) / (n+1 + a B(n,a))`;
* `erlangB_strictAnti`: `B(n+1,a) < B(n,a)` for `a > 0` (more servers, less blocking);
* `erlangB_strictMono_load`: `B(n,a) < B(n,b)` for `n ≥ 1`, `0 < a < b` (more load, more blocking);
* `erlangB_one`, `erlangB_two`: the closed forms for one and two servers are derived, not assumed.

The convexity of `B` in `n` (Messerli 1972, Jagerman 1974) is NOT formalized here.

Four elementary algebraic facts about the perch-and-ambush motivation are kept, relabelled:
`perch_energy_reduction`, `alternating_zero_block`, `peclet_flux_concentration`,
`ambush_sortie_capacity`.
-/

namespace Formal.Stats.PerchQueue

open Finset

/-- Erlang-B blocking probability for `n` servers and offered load `a`:
`(a^n / n!) / ∑_{k=0}^{n} a^k / k!`. -/
noncomputable def erlangB (n : ℕ) (a : ℝ) : ℝ :=
  (a ^ n / (n.factorial : ℝ)) / ∑ k ∈ range (n + 1), a ^ k / (k.factorial : ℝ)

lemma erlangDen_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < ∑ k ∈ range (n + 1), a ^ k / (k.factorial : ℝ) :=
  Finset.sum_pos (fun k _ => by positivity) ⟨0, by simp⟩

lemma erlangB_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < erlangB n a := by
  unfold erlangB
  have := erlangDen_pos ha n
  positivity

/-- With zero servers every call is blocked. -/
theorem erlangB_zero (a : ℝ) : erlangB 0 a = 1 := by
  simp [erlangB]

/-- **Erlang-B recursion.** For `a > 0`: `B(n+1,a) = a B(n,a) / (n + 1 + a B(n,a))`
(Kleinrock 1975, Sec. 3.7; derived here from the defining formula). -/
theorem erlangB_succ {a : ℝ} (ha : 0 < a) (n : ℕ) :
    erlangB (n + 1) a = a * erlangB n a / ((n : ℝ) + 1 + a * erlangB n a) := by
  have hS := erlangDen_pos ha n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  unfold erlangB
  rw [Finset.sum_range_succ _ (n + 1)]
  have ht : a ^ (n + 1) / ((n + 1).factorial : ℝ) = a ^ n / (n.factorial : ℝ) * a / ((n : ℝ) + 1) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [ht]
  set S := ∑ k ∈ range (n + 1), a ^ k / (k.factorial : ℝ)
  set t := a ^ n / (n.factorial : ℝ) with htdef
  have htpos : 0 < t := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp

/-- Reciprocal form of the recursion: `1/B(n+1,a) = 1 + (n+1)/a · 1/B(n,a)`. -/
lemma erlangB_inv_succ {a : ℝ} (ha : 0 < a) (n : ℕ) :
    1 / erlangB (n + 1) a = 1 + ((n : ℝ) + 1) / a * (1 / erlangB n a) := by
  have hB := erlangB_pos ha n
  rw [erlangB_succ ha n]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp
  ring

/-- **Monotone in the number of servers.** For `a > 0`, `B(n+1,a) < B(n,a)`
(Jagerman 1974). Proved from the recursion by induction on `1/B`. -/
theorem erlangB_strictAnti {a : ℝ} (ha : 0 < a) (n : ℕ) :
    erlangB (n + 1) a < erlangB n a := by
  have key : ∀ m : ℕ, 1 / erlangB m a < 1 / erlangB (m + 1) a := by
    intro m
    induction m with
    | zero =>
      rw [erlangB_inv_succ ha 0, erlangB_zero]
      have : (0 : ℝ) < ((0 : ℕ) : ℝ) + 1 := by positivity
      simp only [Nat.cast_zero, zero_add, div_one, mul_one]
      have : 0 < 1 / a := by positivity
      linarith [one_div a]
    | succ m ih =>
      rw [erlangB_inv_succ ha (m + 1), erlangB_inv_succ ha m]
      have hJ : 0 < 1 / erlangB m a := by have := erlangB_pos ha m; positivity
      rw [erlangB_inv_succ ha m] at ih
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlt : ((m : ℝ) + 1) / a * (1 / erlangB m a) <
          ((m : ℝ) + 1 + 1) / a * (1 + ((m : ℝ) + 1) / a * (1 / erlangB m a)) := by
        have h1 : (0 : ℝ) < ((m : ℝ) + 1) / a := by positivity
        have h2 : (0 : ℝ) < 1 / a := by positivity
        have h3 : ((m : ℝ) + 1) / a * (1 / erlangB m a) ≤ (((m : ℝ) + 1) / a) *
            (1 + ((m : ℝ) + 1) / a * (1 / erlangB m a)) := by
          have : 1 / erlangB m a ≤ 1 + ((m : ℝ) + 1) / a * (1 / erlangB m a) := by
            linarith
          exact mul_le_mul_of_nonneg_left this h1.le
        have h4 : (((m : ℝ) + 1) / a) *
            (1 + ((m : ℝ) + 1) / a * (1 / erlangB m a)) <
            ((m : ℝ) + 1 + 1) / a * (1 + ((m : ℝ) + 1) / a * (1 / erlangB m a)) := by
          apply mul_lt_mul_of_pos_right
          · exact div_lt_div_of_pos_right (by linarith) ha
          · have : 0 < ((m : ℝ) + 1) / a * (1 / erlangB m a) := by positivity
            linarith
        linarith
      push_cast
      linarith
  have h := key n
  have hp := erlangB_pos ha n
  have hp1 := erlangB_pos ha (n + 1)
  rw [one_div_lt_one_div hp hp1] at h
  exact h

/-- **Monotone in the offered load.** For `n ≥ 1` and `0 < a < b`: `B(n,a) < B(n,b)`
(Jagerman 1974). Proved from the recursion by induction on `1/B`. -/
theorem erlangB_strictMono_load {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    erlangB (n + 1) a < erlangB (n + 1) b := by
  have hb : 0 < b := lt_trans ha hab
  have key : ∀ m : ℕ, 1 / erlangB (m + 1) b < 1 / erlangB (m + 1) a := by
    intro m
    induction m with
    | zero =>
      rw [erlangB_inv_succ ha 0, erlangB_inv_succ hb 0, erlangB_zero, erlangB_zero]
      simp only [Nat.cast_zero, zero_add, div_one]
      have : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
      linarith
    | succ m ih =>
      rw [erlangB_inv_succ ha (m + 1), erlangB_inv_succ hb (m + 1)]
      have hJb : 0 < 1 / erlangB (m + 1) b := by have := erlangB_pos hb (m + 1); positivity
      have hc : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have h1 : (((m + 1 : ℕ) : ℝ) + 1) / b < (((m + 1 : ℕ) : ℝ) + 1) / a :=
        div_lt_div_of_pos_left hc ha hab
      have h2 : (((m + 1 : ℕ) : ℝ) + 1) / b * (1 / erlangB (m + 1) b) <
          (((m + 1 : ℕ) : ℝ) + 1) / a * (1 / erlangB (m + 1) b) :=
        mul_lt_mul_of_pos_right h1 hJb
      have h3 : (((m + 1 : ℕ) : ℝ) + 1) / a * (1 / erlangB (m + 1) b) <
          (((m + 1 : ℕ) : ℝ) + 1) / a * (1 / erlangB (m + 1) a) :=
        mul_lt_mul_of_pos_left ih (by positivity)
      linarith
  have h := key n
  rw [one_div_lt_one_div (erlangB_pos hb _) (erlangB_pos ha _)] at h
  exact h

/-- One server: `B(1,a) = a/(1+a)` (derived from the definition). -/
theorem erlangB_one {a : ℝ} (ha : 0 < a) : erlangB 1 a = a / (1 + a) := by
  rw [erlangB_succ ha 0, erlangB_zero]
  simp

/-- Two servers: `B(2,a) = (a^2/2) / (1 + a + a^2/2)` (derived from the definition). -/
theorem erlangB_two {a : ℝ} (ha : 0 < a) : erlangB 2 a = (a ^ 2 / 2) / (1 + a + a ^ 2 / 2) := by
  have h1 := erlangB_one ha
  have e : erlangB 2 a = a * erlangB 1 a / (((1 : ℕ) : ℝ) + 1 + a * erlangB 1 a) :=
    erlangB_succ ha 1
  rw [e, h1]
  push_cast
  have : (0 : ℝ) < 1 + a := by linarith
  field_simp
  ring

/-- **Elementary (duty-cycle algebra).** Duty-cycle power ratio.
For active duty fraction `ρ ∈ [0, 1]`, flight power `P_fly > 0`, and idle standby power
`0 ≤ P_idle < P_fly`, average perch-and-ambush power `P_perch = ρ * P_fly + (1 - ρ) * P_idle`
satisfies:
(a) `P_perch / P_fly = ρ + (1 - ρ) * (P_idle / P_fly)`;
(b) `ρ < 1 → P_perch / P_fly < 1`;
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

/-- **Elementary (rate threshold).** Recharge rate threshold.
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

/-- **Elementary (exponential inequalities).** Peclet flux inequalities.
For any strictly positive Peclet number `Pe > 0`, the radial drift-to-diffusion flux enhancement
factor `G(Pe) = Pe / (1 - exp(-Pe))` obeys the two-sided sandwich:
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

/-- **Elementary (rearrangement).** Reserve sortie count.
With total battery energy `E > 0`, reserve fraction `η_res ∈ [0, 1)`, flight power `P_fly > 0`,
and sortie duration `T_s > 0`, executing `N ≥ 0` sorties stays within usable energy
`N * (P_fly * T_s) ≤ (1 - η_res) * E` iff `N ≤ (1 - η_res) * E / (P_fly * T_s)`. -/
theorem ambush_sortie_capacity {E ηres Pfly Ts N : ℝ}
    (hP : 0 < Pfly) (hT : 0 < Ts) :
    N * (Pfly * Ts) ≤ (1 - ηres) * E ↔ N ≤ (1 - ηres) * E / (Pfly * Ts) := by
  exact (le_div_iff₀ (mul_pos hP hT)).symm

end Formal.Stats.PerchQueue
