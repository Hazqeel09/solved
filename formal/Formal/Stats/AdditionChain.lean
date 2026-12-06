import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

/-!
# Addition chains: doubling cap, length floors, and the binary-method upper bound

Lean 4 / Mathlib statements about finite addition chains `a 0 = 1, a 1, ..., a L`, where each
entry is the sum of two earlier (or equal) positions.

* `chain_doubling_cap`: `a k ≤ 2^k`; `chain_log2_floor`, `non_pow2_extra_step`: the textbook
  lower bounds `ℓ(N) ≥ ⌈log₂ N⌉` (Knuth, TAOCP vol. 2, §4.6.3).
* `binary_method_chain_length`: for every `N ≥ 1` an explicit chain of length
  `L ≤ ⌊log₂ N⌋ + ν(N) - 1` reaches `N`, where `ν(N)` is the number of ones in the binary
  expansion (built by induction: the left-to-right binary method).
* `slp_degree_doubling`: the same doubling recursion for degree sequences.
-/

namespace Formal.Stats.AdditionChain

/-- `a` is an addition chain of length `L`: `a 0 = 1` and for `k < L`,
`a (k+1) = a i + a j` for some `i, j ≤ k`. -/
def IsChainTo (a : ℕ → ℕ) (L : ℕ) : Prop :=
  a 0 = 1 ∧ ∀ k, k < L → ∃ i ≤ k, ∃ j ≤ k, a (k + 1) = a i + a j

/-- Doubling cap: every entry of an addition chain satisfies `a k ≤ 2^k` for `k ≤ L`. -/
theorem chain_doubling_cap (a : ℕ → ℕ) (L : ℕ) (hchain : IsChainTo a L) :
    ∀ k, k ≤ L → a k ≤ 2 ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | r
    · simp [hchain.1]
    · obtain ⟨i, hi, j, hj, hstep⟩ := hchain.2 r (by omega)
      have hi' : a i ≤ 2 ^ r :=
        le_trans (ih i (by omega) (by omega)) (Nat.pow_le_pow_right (by norm_num) hi)
      have hj' : a j ≤ 2 ^ r :=
        le_trans (ih j (by omega) (by omega)) (Nat.pow_le_pow_right (by norm_num) hj)
      rw [hstep]
      have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega

/-- Length floor: if a chain of length `L` reaches `N ≥ 1`, then `N ≤ 2^L`,
`⌈log₂ N⌉ ≤ L` (as `Nat.clog 2 N ≤ L`) and `ln N / ln 2 ≤ L`. -/
theorem chain_log2_floor (a : ℕ → ℕ) (L N : ℕ)
    (hchain : IsChainTo a L) (hN : 1 ≤ N) (hreach : a L = N) :
    (N ≤ 2 ^ L) ∧ (Nat.clog 2 N ≤ L) ∧ (Real.log (N : ℝ) / Real.log 2 ≤ (L : ℝ)) := by
  have hcap := chain_doubling_cap a L hchain L le_rfl
  rw [hreach] at hcap
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcast : (N : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hcap
  have hlog : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hN_pos hcast
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨hcap, (Nat.clog_le_iff_le_pow (by norm_num)).mpr hcap,
    (div_le_iff₀ hlog2).mpr hlog⟩

/-- If `2^m < N` and a chain of length `L` reaches `N`, then `m + 1 ≤ L`. -/
theorem non_pow2_extra_step (a : ℕ → ℕ) (m L N : ℕ)
    (hchain : IsChainTo a L) (hgt : 2 ^ m < N) (hreach : a L = N) : m + 1 ≤ L := by
  have hcap := chain_doubling_cap a L hchain L le_rfl
  rw [hreach] at hcap
  have hm_lt : m < L :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_lt_of_le hgt hcap)
  omega

/-- Appending one step: from a chain of length `L` and positions `i, j ≤ L`, there is a chain
of length `L + 1` that agrees on `0..L` and whose last entry is `a i + a j`. -/
theorem chain_append (a : ℕ → ℕ) (L i j : ℕ) (h : IsChainTo a L) (hi : i ≤ L) (hj : j ≤ L) :
    ∃ a', IsChainTo a' (L + 1) ∧ a' (L + 1) = a i + a j ∧ ∀ k, k ≤ L → a' k = a k := by
  refine ⟨fun k => if k ≤ L then a k else a i + a j, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [h.1]
  · intro k hk
    by_cases hkL : k < L
    · obtain ⟨p, hp, q, hq, hs⟩ := h.2 k hkL
      refine ⟨p, hp, q, hq, ?_⟩
      simp [show k + 1 ≤ L by omega, show p ≤ L by omega, show q ≤ L by omega,
        hs]
    · have hk' : k = L := by omega
      subst hk'
      refine ⟨i, hi, j, hj, ?_⟩
      simp [hi, hj]
  · simp
  · intro k hk; simp [hk]

/-- **Binary method upper bound** (left-to-right binary method; Knuth, TAOCP 2, §4.6.3).
For every `N ≥ 1` there is an addition chain of length `L` ending at `N` with
`L + 1 ≤ ⌊log₂ N⌋ + ν(N)`, i.e. `L ≤ ⌊log₂ N⌋ + ν(N) - 1`, where `ν(N)` is the sum of the
binary digits of `N`. -/
theorem binary_method_chain_length (N : ℕ) (hN : 1 ≤ N) :
    ∃ a L, IsChainTo a L ∧ a L = N ∧ L + 1 ≤ Nat.log 2 N + (Nat.digits 2 N).sum := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h1 : N = 1
    · subst h1
      refine ⟨fun _ => 1, 0, ⟨rfl, fun k hk => by omega⟩, rfl, ?_⟩
      simp
    · have hN2 : 2 ≤ N := by omega
      obtain ⟨a, L, hch, hreach, hlen⟩ := ih (N / 2) (by omega) (by omega)
      have hdig : (Nat.digits 2 N).sum = N % 2 + (Nat.digits 2 (N / 2)).sum := by
        rw [Nat.digits_def' (by norm_num) (by omega)]
        simp
      have hlog : Nat.log 2 N = Nat.log 2 (N / 2) + 1 := by
        have := Nat.log_div_base 2 N
        have hpos : 1 ≤ Nat.log 2 N := Nat.log_pos (by norm_num) hN2
        omega
      obtain ⟨a1, hch1, hv1, hag1⟩ := chain_append a L L L hch le_rfl le_rfl
      rcases Nat.mod_two_eq_zero_or_one N with hev | hod
      · refine ⟨a1, L + 1, hch1, ?_, ?_⟩
        · rw [hv1, hreach]; omega
        · omega
      · obtain ⟨a2, hch2, hv2, hag2⟩ :=
          chain_append a1 (L + 1) (L + 1) 0 hch1 le_rfl (by omega)
        refine ⟨a2, L + 2, hch2, ?_, ?_⟩
        · have h0 : a1 0 = 1 := hch1.1
          rw [hv2, h0, hv1, hreach]; omega
        · omega

/-- Degree-doubling ceiling for straight-line programs: for any `d` with `d 0 = 1` and
`d (k+1) ≤ d i + d j` for some `i, j ≤ k` (for `k < L`), every `d k ≤ 2^k` (`k ≤ L`).
This is the same induction as `chain_doubling_cap`. -/
theorem slp_degree_doubling (d : ℕ → ℕ) (L : ℕ) (hd0 : d 0 = 1)
    (hstep : ∀ k, k < L → ∃ i ≤ k, ∃ j ≤ k, d (k + 1) ≤ d i + d j) :
    ∀ k, k ≤ L → d k ≤ 2 ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | r
    · simp [hd0]
    · obtain ⟨i, hi, j, hj, hle⟩ := hstep r (by omega)
      have hi' : d i ≤ 2 ^ r :=
        le_trans (ih i (by omega) (by omega)) (Nat.pow_le_pow_right (by norm_num) hi)
      have hj' : d j ≤ 2 ^ r :=
        le_trans (ih j (by omega) (by omega)) (Nat.pow_le_pow_right (by norm_num) hj)
      have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega

end Formal.Stats.AdditionChain
