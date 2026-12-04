import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Addition-Chain Complexity and Straight-Line Program Degree Barriers

Kernel-checked Lean 4.34.1 / Mathlib theorems for exact addition-chain doubling
upper bounds, logarithmic chain-length lower floors, double-and-add binary
method upper bounds, non-power-of-two extra-step lower walls, and straight-line
program multiplicative degree doubling ceilings.
-/

namespace Formal.Stats.AdditionChain

/-- Predicate that `a : ℕ → ℕ` is a valid addition chain starting at `a 0 = 1`. -/
def IsAddChain (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ k, ∃ i ≤ k, ∃ j ≤ k, a (k + 1) = a i + a j

/-- Theorem 1 (Addition-Chain Doubling Upper Bound):
Every element `a k` of an addition chain obeys `a k ≤ 2^k` and
`(a k : ℝ) ≤ (2 : ℝ)^k`. -/
theorem chain_doubling_cap (a : ℕ → ℕ) (hchain : IsAddChain a) (k : ℕ) :
    (a k ≤ 2 ^ k) ∧ ((a k : ℝ) ≤ (2 : ℝ) ^ k) := by
  have hstrong : ∀ n : ℕ, ∀ m ≤ n, a m ≤ 2 ^ m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      simp [hchain.1]
    | succ r ih =>
      intro m hm
      rcases Nat.lt_or_eq_of_le hm with hlt | heq
      · exact ih m (Nat.lt_succ_iff.mp hlt)
      · subst heq
        rcases hchain.2 r with ⟨i, hi, j, hj, hstep⟩
        rw [hstep]
        have hi_le : a i ≤ 2 ^ r := le_trans (ih i hi) (Nat.pow_le_pow_right (by norm_num) hi)
        have hj_le : a j ≤ 2 ^ r := le_trans (ih j hj) (Nat.pow_le_pow_right (by norm_num) hj)
        have hpow : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by ring
        omega
  have hnat : a k ≤ 2 ^ k := hstrong k k le_rfl
  exact ⟨hnat, by exact_mod_cast hnat⟩

/-- Theorem 2 (Logarithmic Addition-Chain Length Lower Floor):
If an addition chain computes `a L = N ≥ 1`, then `N ≤ 2^L` and
`ln N / ln 2 ≤ L`. -/
theorem chain_log2_floor (a : ℕ → ℕ) (L N : ℕ)
    (hchain : IsAddChain a) (hN : 1 ≤ N) (hreach : a L = N) :
    (N ≤ 2 ^ L) ∧ (Real.log (N : ℝ) / Real.log 2 ≤ (L : ℝ)) := by
  have hcap := (chain_doubling_cap a hchain L).1
  rw [hreach] at hcap
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hcast : (N : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hcap
  have hlog : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hN_pos hcast
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨hcap, (div_le_iff₀ hlog2).mpr hlog⟩

/-- Theorem 3 (Binary Double-and-Add Method Upper Bound):
For `2^m ≤ N`, the binary method's `2 m` step ceiling obeys
`(2 * m : ℝ) ≤ 2 * (ln N / ln 2)`. -/
theorem binary_method_ceil (m N : ℕ) (hpow : 2 ^ m ≤ N) :
    ((2 * m : ℕ) : ℝ) ≤ 2 * (Real.log (N : ℝ) / Real.log 2) := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcast : (2 : ℝ) ^ m ≤ (N : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ m) ≤ Real.log (N : ℝ) := Real.log_le_log h2m_pos hcast
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_le : (m : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hlog
  push_cast
  linarith

/-- Theorem 4 (Strict Non-Power-of-Two Extra-Step Wall):
If `2^m < N` and an addition chain reaches `a L = N`, then strictly `m + 1 ≤ L`
and `((m + 1 : ℕ) : ℝ) ≤ (L : ℝ)`. -/
theorem non_pow2_extra_step (a : ℕ → ℕ) (m L N : ℕ)
    (hchain : IsAddChain a) (hgt : 2 ^ m < N) (hreach : a L = N) :
    (m + 1 ≤ L) ∧ (((m + 1 : ℕ) : ℝ) ≤ (L : ℝ)) := by
  have hcap := (chain_doubling_cap a hchain L).1
  rw [hreach] at hcap
  have hpow_lt : 2 ^ m < 2 ^ L := lt_of_lt_of_le hgt hcap
  have hm_lt : m < L := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
  have hnat : m + 1 ≤ L := Nat.succ_le_of_lt hm_lt
  exact ⟨hnat, by exact_mod_cast hnat⟩

/-- Theorem 5 (Straight-Line Program Multiplicative Degree Doubling Ceiling):
For any degree sequence `d : ℕ → ℕ` with `d 0 = 1` where each step obeys
`d (k + 1) ≤ d i + d j` for some `i, j ≤ k`, every node satisfies `d k ≤ 2^k`
and `(d k : ℝ) ≤ (2 : ℝ)^k`. -/
theorem slp_degree_doubling (d : ℕ → ℕ) (hd0 : d 0 = 1)
    (hstep : ∀ k, ∃ i ≤ k, ∃ j ≤ k, d (k + 1) ≤ d i + d j) (k : ℕ) :
    (d k ≤ 2 ^ k) ∧ ((d k : ℝ) ≤ (2 : ℝ) ^ k) := by
  have hstrong : ∀ n : ℕ, ∀ m ≤ n, d m ≤ 2 ^ m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      simp [hd0]
    | succ r ih =>
      intro m hm
      rcases Nat.lt_or_eq_of_le hm with hlt | heq
      · exact ih m (Nat.lt_succ_iff.mp hlt)
      · subst heq
        rcases hstep r with ⟨i, hi, j, hj, hle⟩
        have hi_le : d i ≤ 2 ^ r := le_trans (ih i hi) (Nat.pow_le_pow_right (by norm_num) hi)
        have hj_le : d j ≤ 2 ^ r := le_trans (ih j hj) (Nat.pow_le_pow_right (by norm_num) hj)
        have hpow : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by ring
        omega
  have hnat : d k ≤ 2 ^ k := hstrong k k le_rfl
  exact ⟨hnat, by exact_mod_cast hnat⟩

end Formal.Stats.AdditionChain
