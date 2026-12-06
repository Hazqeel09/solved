import Mathlib.Tactic

/-!
# Sterbenz's lemma and round-to-odd double rounding on binary floating-point grids

Kernel-checked Lean 4.34.1 / Mathlib development.

* `IsFloat p emin x` models a binary floating-point format with `p`-bit significands, a
  minimum exponent `emin` (gradual underflow) and no overflow bound: `x = m * 2^e` with
  integers `m`, `e`, `emin ≤ e` and `|m| < 2^p`. `sterbenz_float` proves Sterbenz's lemma
  for this format: `y / 2 ≤ x ≤ 2 y` implies that `x - y` is a format number.
* `roundNE` (nearest, ties to even) and `roundOdd` (round to odd) act on real numbers
  scaled to a grid of integer multiples of one unit in the last place. `double_rounding_scaled`
  proves the Boldo-Melquiond round-to-odd double-rounding theorem for a grid refined by a factor
  `2^j`, `j ≥ 2`: rounding to odd on the fine grid and then to nearest-even on the coarse grid
  equals rounding to nearest-even directly. `double_rounding_fails_one_extra_bit` shows that
  `j = 1` is not enough. The statement is for one binade (no exponent change); this is
  stated in the docstrings.
* Three elementary lemmas (argmax margin, half-ulp bound, cancellation condition number) are
  kept as supporting facts.
-/

namespace Formal.Stats.FloatRoundOdd

open Classical

/-- Binary floating-point format with `p`-bit significands and minimum exponent `emin`:
the numbers `m * 2^e` with `m, e` integers, `emin ≤ e`, `|m| < 2^p` (subnormals included,
no maximum exponent). -/
def IsFloat (p : ℕ) (emin : ℤ) (x : ℝ) : Prop :=
  ∃ m e : ℤ, emin ≤ e ∧ |m| < 2 ^ p ∧ x = (m : ℝ) * (2 : ℝ) ^ e

theorem isFloat_neg {p : ℕ} {emin : ℤ} {x : ℝ} (h : IsFloat p emin x) : IsFloat p emin (-x) := by
  obtain ⟨m, e, he, hm, rfl⟩ := h
  exact ⟨-m, e, he, by simpa using hm, by push_cast; ring⟩

theorem isFloat_zero (p : ℕ) (emin : ℤ) : IsFloat p emin 0 :=
  ⟨0, emin, le_rfl, by simp, by simp⟩

/-- Core of Sterbenz's lemma for `0 ≤ x ≤ y ≤ 2 x`. -/
theorem sterbenz_core {p : ℕ} {emin : ℤ} {x y : ℝ} (hx : IsFloat p emin x)
    (hy : IsFloat p emin y) (h0 : 0 ≤ x) (hxy : x ≤ y) (hy2 : y ≤ 2 * x) :
    IsFloat p emin (y - x) := by
  obtain ⟨mx, ex, hex, hmx, rfl⟩ := hx
  obtain ⟨my, ey, hey, hmy, rfl⟩ := hy
  have hpx : (0 : ℝ) < (2 : ℝ) ^ ex := zpow_pos (by norm_num) ex
  have hpy : (0 : ℝ) < (2 : ℝ) ^ ey := zpow_pos (by norm_num) ey
  have hmx0 : (0 : ℝ) ≤ mx := by
    by_contra hneg; push Not at hneg; nlinarith
  have hmy0 : (0 : ℝ) ≤ my := by
    by_contra hneg; push Not at hneg; nlinarith
  have hmx0' : 0 ≤ mx := by exact_mod_cast hmx0
  have hmy0' : 0 ≤ my := by exact_mod_cast hmy0
  have hmxp : mx < 2 ^ p := by rwa [abs_of_nonneg hmx0'] at hmx
  have hmyp : my < 2 ^ p := by rwa [abs_of_nonneg hmy0'] at hmy
  rcases le_total ex ey with h | h
  · -- ex ≤ ey: y is a multiple of 2^ex
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ey = ex + d := ⟨(ey - ex).toNat, by omega⟩
    set k : ℤ := my * 2 ^ d - mx with hk
    have hkR : ((my : ℝ) * (2 : ℝ) ^ ey - (mx : ℝ) * (2 : ℝ) ^ ex) = (k : ℝ) * (2 : ℝ) ^ ex := by
      rw [hd, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      simp only [hk]; push_cast; ring
    have hkle : (k : ℝ) * 2 ^ ex ≤ (mx : ℝ) * 2 ^ ex := by
      rw [← hkR]; linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) * 2 ^ ex := by rw [← hkR]; linarith
    have hkle' : (k : ℝ) ≤ mx := le_of_mul_le_mul_right hkle hpx
    have hk0' : (0 : ℝ) ≤ k := by
      by_contra hneg; push Not at hneg; nlinarith
    have hkle'' : k ≤ mx := by exact_mod_cast hkle'
    have hk0'' : 0 ≤ k := by exact_mod_cast hk0'
    exact ⟨k, ex, hex, by rw [abs_of_nonneg hk0'']; omega, hkR⟩
  · -- ey ≤ ex: x is a multiple of 2^ey
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ex = ey + d := ⟨(ex - ey).toNat, by omega⟩
    set k : ℤ := my - mx * 2 ^ d with hk
    have hkR : ((my : ℝ) * (2 : ℝ) ^ ey - (mx : ℝ) * (2 : ℝ) ^ ex) = (k : ℝ) * (2 : ℝ) ^ ey := by
      rw [hd, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      simp only [hk]; push_cast; ring
    have hkle : (k : ℝ) * 2 ^ ey ≤ (my : ℝ) * 2 ^ ey := by
      rw [← hkR]; nlinarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) * 2 ^ ey := by rw [← hkR]; linarith
    have hkle' : (k : ℝ) ≤ my := le_of_mul_le_mul_right hkle hpy
    have hk0' : (0 : ℝ) ≤ k := by
      by_contra hneg; push Not at hneg; nlinarith
    have hkle'' : k ≤ my := by exact_mod_cast hkle'
    have hk0'' : 0 ≤ k := by exact_mod_cast hk0'
    exact ⟨k, ey, hey, by rw [abs_of_nonneg hk0'']; omega, hkR⟩

/-- Sterbenz's lemma (Sterbenz 1974, Thm 4.3.1) for the format `IsFloat p emin`:
if `x, y` are format numbers with `y / 2 ≤ x ≤ 2 y` then `x - y` is a format number, so
the floating-point subtraction `x ⊖ y` is exact. -/
theorem sterbenz_float {p : ℕ} {emin : ℤ} {x y : ℝ} (hx : IsFloat p emin x)
    (hy : IsFloat p emin y) (hlo : y / 2 ≤ x) (hhi : x ≤ 2 * y) :
    IsFloat p emin (x - y) := by
  have hy0 : 0 ≤ y := by linarith
  have hx0 : 0 ≤ x := by linarith
  rcases le_total x y with h | h
  · have := sterbenz_core hx hy hx0 h (by linarith)
    have := isFloat_neg this
    simpa using this
  · exact sterbenz_core hy hx hy0 h hhi

/-- The factor-two hypothesis of Sterbenz's lemma cannot be dropped: in the format with
`p = 2`, `emin = 0`, the numbers `6 = 3 * 2` and `1` are format numbers but `6 - 1 = 5` is not. -/
theorem sterbenz_hypothesis_needed :
    IsFloat 2 0 6 ∧ IsFloat 2 0 1 ∧ ¬ IsFloat 2 0 (6 - 1) := by
  refine ⟨⟨3, 1, by norm_num, by norm_num, by norm_num⟩, ⟨1, 0, by norm_num, by norm_num,
    by norm_num⟩, ?_⟩
  rintro ⟨m, e, he, hm, h5⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, e = d := ⟨e.toNat, by omega⟩
  rw [zpow_natCast] at h5
  have h5' : (5 : ℤ) = m * 2 ^ d := by exact_mod_cast (by linarith : (5 : ℝ) = m * 2 ^ d)
  have hm' : |m| < 4 := by simpa using hm
  rcases d with _ | d
  · simp at h5'; subst h5'; norm_num at hm'
  · have h2 : (2 : ℤ) ∣ 5 := ⟨m * 2 ^ d, by rw [h5', pow_succ]; ring⟩
    omega

/-- Round to nearest on the integer grid, ties to even. -/
noncomputable def roundNE (y : ℝ) : ℤ :=
  if y - ⌊y⌋ < 1 / 2 then ⌊y⌋
  else if 1 / 2 < y - ⌊y⌋ then ⌊y⌋ + 1
  else if Even ⌊y⌋ then ⌊y⌋ else ⌊y⌋ + 1

/-- Round to odd on the integer grid: an integer is kept; otherwise the neighbouring integer
that is odd is returned. -/
noncomputable def roundOdd (s : ℝ) : ℤ :=
  if s = ⌊s⌋ then ⌊s⌋ else if Odd ⌊s⌋ then ⌊s⌋ else ⌊s⌋ + 1

/-- `roundNE y` is a nearest integer to `y`. -/
theorem roundNE_dist_le (y : ℝ) : |y - (roundNE y : ℝ)| ≤ 1 / 2 := by
  have h1 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have h2 : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
  unfold roundNE
  split_ifs with a b c
  · rw [abs_le]; constructor <;> linarith
  · push_cast; rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · push_cast; rw [abs_le]; constructor <;> linarith

/-- At an exact tie `n + 1/2`, `roundNE` returns an even integer. -/
theorem roundNE_tie_even (n : ℤ) : Even (roundNE ((n : ℝ) + 1 / 2)) := by
  have hf : ⌊(n : ℝ) + 1 / 2⌋ = n := by
    rw [Int.floor_eq_iff]; constructor <;> norm_num
  unfold roundNE
  rw [hf]
  have e1 : ¬ ((n : ℝ) + 1 / 2 - n < 1 / 2) := by norm_num
  have e2 : ¬ (1 / 2 < (n : ℝ) + 1 / 2 - n) := by norm_num
  rw [if_neg e1, if_neg e2]
  by_cases hn : Even n
  · rw [if_pos hn]; exact hn
  · rw [if_neg hn]; exact (Int.not_even_iff_odd.mp hn).add_one

theorem roundOdd_spec (s : ℝ) :
    (s = ⌊s⌋ ∧ roundOdd s = ⌊s⌋) ∨
    (s ≠ ⌊s⌋ ∧ Odd (roundOdd s) ∧ (roundOdd s = ⌊s⌋ ∨ roundOdd s = ⌊s⌋ + 1)) := by
  unfold roundOdd
  by_cases h : s = ⌊s⌋
  · left; exact ⟨h, if_pos h⟩
  · right
    rw [if_neg h]
    refine ⟨h, ?_⟩
    by_cases ho : Odd ⌊s⌋
    · rw [if_pos ho]; exact ⟨ho, Or.inl rfl⟩
    · rw [if_neg ho]
      exact ⟨(Int.not_odd_iff_even.mp ho).add_one, Or.inr rfl⟩

theorem roundOdd_ge_floor (s : ℝ) : ⌊s⌋ ≤ roundOdd s := by
  rcases roundOdd_spec s with ⟨_, h⟩ | ⟨_, _, h | h⟩ <;> omega

theorem roundOdd_le_floor_add_one (s : ℝ) : roundOdd s ≤ ⌊s⌋ + 1 := by
  rcases roundOdd_spec s with ⟨_, h⟩ | ⟨_, _, h | h⟩ <;> omega

/-- Round-to-odd preserves integer upper/lower comparisons against even integers. -/
theorem roundOdd_lt_iff (s : ℝ) (e : ℤ) (he : Even e) : (s < e ↔ roundOdd s < e) := by
  have hfl : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
  have hfl2 : s < ⌊s⌋ + 1 := Int.lt_floor_add_one s
  have hlo := roundOdd_ge_floor s
  have hhi := roundOdd_le_floor_add_one s
  constructor
  · intro h
    have h1 : ⌊s⌋ < e := by exact_mod_cast lt_of_le_of_lt hfl h
    have hne : roundOdd s ≠ e := by
      intro hre
      rcases roundOdd_spec s with ⟨hs, h2⟩ | ⟨_, hodd, _⟩
      · omega
      · rw [hre] at hodd; exact (Int.not_even_iff_odd.mpr hodd) he
    omega
  · intro h
    have h1 : ⌊s⌋ < e := by omega
    have h2 : ⌊s⌋ + 1 ≤ e := h1
    have : ((⌊s⌋ : ℤ) : ℝ) + 1 ≤ e := by exact_mod_cast h2
    linarith

theorem roundOdd_eq_iff (s : ℝ) (e : ℤ) (he : Even e) : (s = e ↔ roundOdd s = e) := by
  constructor
  · intro h
    have hf : ⌊s⌋ = e := by rw [h]; exact Int.floor_intCast e
    rcases roundOdd_spec s with ⟨_, h2⟩ | ⟨h1, _, _⟩
    · rw [h2, hf]
    · exact absurd (by rw [hf]; exact h) h1
  · intro h
    rcases roundOdd_spec s with ⟨h1, h2⟩ | ⟨_, hodd, _⟩
    · rw [h1, ← h2, h]
    · rw [h] at hodd; exact absurd he (Int.not_even_iff_odd.mpr hodd)

theorem roundOdd_gt_iff (s : ℝ) (e : ℤ) (he : Even e) : ((e : ℝ) < s ↔ e < roundOdd s) := by
  have h1 := roundOdd_lt_iff s e he
  have h2 := roundOdd_eq_iff s e he
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · exact absurd (h1.mpr hc) (not_lt.mpr h.le)
    · exact absurd (h2.mpr hc) (ne_of_gt h)
  · intro h
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · exact absurd (h1.mp hc) (not_lt.mpr h.le)
    · exact absurd (h2.mp hc) (ne_of_gt h)

/-- `roundNE` depends only on the floor and on the comparison of the fractional part with
`1/2`. -/
theorem roundNE_congr (y y' : ℝ) (hf : ⌊y⌋ = ⌊y'⌋)
    (h1 : y - ⌊y⌋ < 1 / 2 ↔ y' - ⌊y'⌋ < 1 / 2)
    (h2 : 1 / 2 < y - ⌊y⌋ ↔ 1 / 2 < y' - ⌊y'⌋) : roundNE y = roundNE y' := by
  unfold roundNE
  rw [← hf] at h1 h2 ⊢
  by_cases a : y - ⌊y⌋ < 1 / 2
  · rw [if_pos a, if_pos (h1.mp a)]
  · rw [if_neg a, if_neg (fun h => a (h1.mpr h))]
    by_cases b : 1 / 2 < y - ⌊y⌋
    · rw [if_pos b, if_pos (h2.mp b)]
    · rw [if_neg b, if_neg (fun h => b (h2.mpr h))]

/-- Double rounding through round-to-odd (Boldo-Melquiond 2008, Thm. 3, `To_Odd_Even_is_Even`; Figueroa 1995 is background on double rounding), for
one binade. `t` is a real number measured in units of the coarse grid (one unit in the last
place of the target format). `2 ^ (i + 2) * t` is the same number in units of a grid that is
`2 ^ (i + 2)` times finer, i.e. a format with at least two more significand bits.
Rounding to odd on the fine grid, then to nearest-even on the coarse grid, equals rounding
to nearest-even directly. -/
theorem double_rounding_scaled (i : ℕ) (t : ℝ) :
    roundNE ((roundOdd ((2 : ℝ) ^ (i + 2) * t) : ℝ) / (2 : ℝ) ^ (i + 2)) = roundNE t := by
  set N : ℝ := (2 : ℝ) ^ (i + 2) with hN
  have hNpos : 0 < N := by positivity
  set s : ℝ := N * t with hs
  set ρ : ℤ := roundOdd s with hρ
  set k : ℤ := ⌊t⌋ with hk
  have hkt : (k : ℝ) ≤ t := Int.floor_le t
  have ht : t < k + 1 := Int.lt_floor_add_one t
  have hNe : (N : ℝ) = ((2 ^ (i + 2) : ℤ) : ℝ) := by rw [hN]; push_cast; ring
  -- even integers
  have hev1 : Even (k * 2 ^ (i + 2)) := ⟨k * 2 ^ (i + 1), by ring⟩
  have hev2 : Even ((k + 1) * 2 ^ (i + 2)) := ⟨(k + 1) * 2 ^ (i + 1), by ring⟩
  have hev3 : Even (k * 2 ^ (i + 2) + 2 ^ (i + 1)) := ⟨k * 2 ^ (i + 1) + 2 ^ i, by ring⟩
  have hc1 : ((k * 2 ^ (i + 2) : ℤ) : ℝ) = k * N := by rw [hN]; push_cast; ring
  have hc2 : (((k + 1) * 2 ^ (i + 2) : ℤ) : ℝ) = (k + 1) * N := by rw [hN]; push_cast; ring
  have hc3 : ((k * 2 ^ (i + 2) + 2 ^ (i + 1) : ℤ) : ℝ) = k * N + N / 2 := by
    rw [hN]; push_cast; ring
  have hlo : (k * N : ℝ) ≤ s := by rw [hs]; nlinarith
  have hhi : s < (k + 1) * N := by rw [hs]; nlinarith
  -- floors agree
  have hfloor : ⌊(ρ : ℝ) / N⌋ = k := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hNpos]
      have : (k * 2 ^ (i + 2) : ℤ) ≤ ρ := by
        have h1 : ((k * 2 ^ (i + 2) : ℤ) : ℝ) ≤ s := by rw [hc1]; exact hlo
        have h2 : (k * 2 ^ (i + 2) : ℤ) ≤ ⌊s⌋ := Int.le_floor.mpr h1
        exact le_trans h2 (roundOdd_ge_floor s)
      have h3 : ((k * 2 ^ (i + 2) : ℤ) : ℝ) ≤ ρ := by exact_mod_cast this
      rw [hc1] at h3; exact h3
    · rw [div_lt_iff₀ hNpos]
      have h1 : s < (((k + 1) * 2 ^ (i + 2) : ℤ) : ℝ) := by rw [hc2]; exact hhi
      have h2 := (roundOdd_lt_iff s _ hev2).mp h1
      have h3 : (ρ : ℝ) < (((k + 1) * 2 ^ (i + 2) : ℤ) : ℝ) := by exact_mod_cast h2
      rw [hc2] at h3; exact h3
  have hfloor_t : ⌊t⌋ = k := rfl
  -- comparison with the midpoint
  have hlt : (t - ⌊t⌋ < 1 / 2) ↔ ((ρ : ℝ) / N - ⌊(ρ : ℝ) / N⌋ < 1 / 2) := by
    rw [hfloor, ← hk]
    have e1 : t - k < 1 / 2 ↔ s < ((k * 2 ^ (i + 2) + 2 ^ (i + 1) : ℤ) : ℝ) := by
      rw [hc3, hs]
      constructor <;> intro h <;> nlinarith
    have e2 : (ρ : ℝ) / N - k < 1 / 2 ↔ (ρ : ℝ) < ((k * 2 ^ (i + 2) + 2 ^ (i + 1) : ℤ) : ℝ) := by
      rw [hc3]
      constructor <;> intro h
      · have : (ρ : ℝ) / N < k + 1 / 2 := by linarith
        rw [div_lt_iff₀ hNpos] at this; nlinarith
      · have : (ρ : ℝ) / N < k + 1 / 2 := by
          rw [div_lt_iff₀ hNpos]; nlinarith
        linarith
    rw [e1, e2, roundOdd_lt_iff s _ hev3]
    exact Int.cast_lt.symm
  have hgt : (1 / 2 < t - ⌊t⌋) ↔ (1 / 2 < (ρ : ℝ) / N - ⌊(ρ : ℝ) / N⌋) := by
    rw [hfloor, ← hk]
    have e1 : 1 / 2 < t - k ↔ ((k * 2 ^ (i + 2) + 2 ^ (i + 1) : ℤ) : ℝ) < s := by
      rw [hc3, hs]
      constructor <;> intro h <;> nlinarith
    have e2 : 1 / 2 < (ρ : ℝ) / N - k ↔
        (((k * 2 ^ (i + 2) + 2 ^ (i + 1) : ℤ)) : ℝ) < (ρ : ℝ) := by
      rw [hc3]
      constructor <;> intro h
      · have : (k : ℝ) + 1 / 2 < (ρ : ℝ) / N := by linarith
        rw [lt_div_iff₀ hNpos] at this; nlinarith
      · have : (k : ℝ) + 1 / 2 < (ρ : ℝ) / N := by
          rw [lt_div_iff₀ hNpos]; nlinarith
        linarith
    rw [e1, e2, roundOdd_gt_iff s _ hev3]
    exact Int.cast_lt.symm
  symm
  exact roundNE_congr t _ (by rw [hfloor]) hlt hgt

/-- The double-rounding statement for real `x` and grid spacing `u > 0`, fine spacing
`u / 2^(i+2)`: with `RN_u y = roundNE (y / u) * u` and `RO_v y = roundOdd (y / v) * v`,
`RN_u (RO_{u / 2^(i+2)} x) = RN_u x`. -/
theorem double_rounding_real (i : ℕ) (u x : ℝ) (hu : 0 < u) :
    (roundNE (((roundOdd (x / (u / 2 ^ (i + 2))) : ℝ) * (u / 2 ^ (i + 2))) / u) : ℝ) * u =
      (roundNE (x / u) : ℝ) * u := by
  have hN : (0 : ℝ) < 2 ^ (i + 2) := by positivity
  have h1 : x / (u / 2 ^ (i + 2)) = 2 ^ (i + 2) * (x / u) := by field_simp
  have h2 : ((roundOdd (2 ^ (i + 2) * (x / u)) : ℝ) * (u / 2 ^ (i + 2))) / u =
      (roundOdd (2 ^ (i + 2) * (x / u)) : ℝ) / 2 ^ (i + 2) := by field_simp
  rw [h1, h2, double_rounding_scaled]

/-- One extra bit is not enough: with `j = 1` the scaled statement fails at `t = 5/8`. -/
theorem double_rounding_fails_one_extra_bit :
    roundNE ((roundOdd ((2 : ℝ) ^ 1 * (5 / 8)) : ℝ) / (2 : ℝ) ^ 1) ≠ roundNE (5 / 8) := by
  have h1 : ⌊(2 : ℝ) ^ 1 * (5 / 8)⌋ = 1 := by
    rw [Int.floor_eq_iff]; constructor <;> norm_num
  have hro : roundOdd ((2 : ℝ) ^ 1 * (5 / 8)) = 1 := by
    unfold roundOdd
    rw [h1, if_neg (by norm_num), if_pos (by decide)]
  have hf0 : ⌊(1 : ℝ) / 2⌋ = 0 := by
    rw [Int.floor_eq_iff]; constructor <;> norm_num
  have hf1 : ⌊(5 / 8 : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_iff]; constructor <;> norm_num
  have hl : roundNE (((1 : ℤ) : ℝ) / (2 : ℝ) ^ 1) = 0 := by
    unfold roundNE
    have : (((1 : ℤ) : ℝ) / (2 : ℝ) ^ 1) = 1 / 2 := by norm_num
    rw [this, hf0]
    rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by decide)]
  have hr : roundNE (5 / 8 : ℝ) = 1 := by
    unfold roundNE
    rw [hf1, if_neg (by norm_num), if_pos (by norm_num)]
    simp
  rw [hro, hl, hr]
  norm_num

/-- Round-to-odd stays inside the binade: if `2^(q-1) ≤ s < 2^q` with `q ≥ 1`, then
`2^(q-1) ≤ roundOdd s < 2^q`. Hence the fine-grid value is a `q`-bit significand and the
step does not cross a power of two. -/
theorem roundOdd_mem_binade (q : ℕ) (hq : 1 ≤ q) (s : ℝ)
    (h1 : (2 : ℝ) ^ (q - 1) ≤ s) (h2 : s < (2 : ℝ) ^ q) :
    (2 : ℤ) ^ (q - 1) ≤ roundOdd s ∧ roundOdd s < 2 ^ q := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  have hlo : (2 : ℤ) ^ q' ≤ ⌊s⌋ := by
    apply Int.le_floor.mpr; exact_mod_cast h1
  have hhi : ⌊s⌋ < 2 ^ (q' + 1) := by
    rw [Int.floor_lt]; exact_mod_cast h2
  refine ⟨le_trans (by simpa using hlo) (roundOdd_ge_floor s), ?_⟩
  have hge := roundOdd_le_floor_add_one s
  by_contra hcon
  push Not at hcon
  have hfe : ⌊s⌋ = 2 ^ (q' + 1) - 1 := by omega
  rcases roundOdd_spec s with ⟨_, h⟩ | ⟨_, hodd, _⟩
  · omega
  · have heven : Even ((2 : ℤ) ^ (q' + 1)) := by
      exact (Nat.even_pow.mpr ⟨even_two, by omega⟩ : Even ((2 : ℕ) ^ (q' + 1))) |> fun h => by
        exact_mod_cast h
    have : roundOdd s = 2 ^ (q' + 1) := by omega
    rw [this] at hodd
    exact absurd heven (Int.not_even_iff_odd.mpr hodd)

/-- Elementary lemma (2-delta argmax margin under bounded quantization error):
If quantized scores `q` deviate from true scores `z` by at most `δ` per entry
and winner `i*` beats every rival `i ≠ i*` by strictly more than `2 δ`, then
`i*` remains the strict unique top-1 maximizer of `q`. -/
theorem quant_argmax_margin {ι : Type*} (z q : ι → ℝ) (iStar : ι) (delta : ℝ)
    (herr : ∀ i, |q i - z i| ≤ delta)
    (hgap : ∀ i, i ≠ iStar → z i + 2 * delta < z iStar) :
    ∀ i, i ≠ iStar → q i < q iStar := by
  intro i hi
  have h1 : q i ≤ z i + delta := by
    have := (abs_le.mp (herr i)).2
    linarith
  have h2 : z iStar - delta ≤ q iStar := by
    have := (abs_le.mp (herr iStar)).1
    linarith
  have hg := hgap i hi
  linarith

/-- Elementary lemma (half-ulp error of round-half-up on a grid):
For positive spacing `u > 0` and any real `x`, the nearest integer grid multiple
`k = ⌊x / u + 1 / 2⌋` obeys `|x - k * u| ≤ u / 2`. -/
theorem nearest_half_ulp (x u : ℝ) (hu : 0 < u) :
    let k : ℤ := ⌊x / u + 1 / 2⌋
    |x - (k : ℝ) * u| ≤ u / 2 := by
  dsimp only
  set k : ℤ := ⌊x / u + 1 / 2⌋
  have hlo : (k : ℝ) ≤ x / u + 1 / 2 := Int.floor_le (x / u + 1 / 2)
  have hhi : x / u + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (x / u + 1 / 2)
  have hscaled_lo : (k : ℝ) * u ≤ x + u / 2 := by
    have := mul_le_mul_of_nonneg_right hlo (le_of_lt hu)
    have hsimp : (x / u + 1 / 2) * u = x + u / 2 := by
      field_simp [ne_of_gt hu]
    linarith
  have hscaled_hi : x + u / 2 < ((k : ℝ) + 1) * u := by
    have := mul_lt_mul_of_pos_right hhi hu
    have hsimp : (x / u + 1 / 2) * u = x + u / 2 := by
      field_simp [ne_of_gt hu]
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Elementary lemma (cancellation condition number):
For any `x, y : ℝ` with `x + y ≠ 0`, the addition condition number satisfies
`1 ≤ (|x| + |y|) / |x + y|`, and whenever cancellation shrinks the sum to
`|x + y| ≤ ε * (|x| + |y|)` (`ε > 0`), the condition number exceeds `1 / ε`. -/
theorem cancel_cond_blowup (x y eps : ℝ)
    (hsum : x + y ≠ 0) (heps : 0 < eps)
    (hcancel : |x + y| ≤ eps * (|x| + |y|)) :
    (1 ≤ (|x| + |y|) / |x + y|) ∧
    (1 / eps ≤ (|x| + |y|) / |x + y|) := by
  have hden : 0 < |x + y| := abs_pos.mpr hsum
  have htri : |x + y| ≤ |x| + |y| := abs_add_le x y
  refine ⟨(one_le_div hden).mpr htri, ?_⟩
  rw [div_le_div_iff₀ heps hden]
  linarith

end Formal.Stats.FloatRoundOdd
