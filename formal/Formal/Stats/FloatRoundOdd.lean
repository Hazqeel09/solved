import Mathlib.Tactic

/-!
# Sterbenz Subtraction, Boldo-Melquiond Round-to-Odd, and Quantization Margins

Kernel-checked Lean 4.34.1 / Mathlib theorems for exact Sterbenz fixed-exponent
subtraction, Boldo-Melquiond round-to-odd midpoint-tie immunity, 2-delta top-1
argmax preservation under bounded quantization, round-to-nearest half-ULP error,
and catastrophic cancellation condition-number blow-up.
-/

namespace Formal.Stats.FloatRoundOdd

/-- Theorem 1 (Exact Dyadic Sterbenz Subtraction):
For grid-aligned numbers `x = m * u` and `y = n * u` (`u > 0`, `y ≥ 0`) lying
within a factor of two (`y / 2 ≤ x ≤ 2 y`), the difference `x - y = (m - n) * u`
is exact on the same grid with bounded magnitude `|x - y| ≤ y`. -/
theorem sterbenz_exact_diff (m n : ℤ) (u : ℝ)
    (hu : 0 < u) (hy : 0 ≤ (n : ℝ) * u)
    (hlo : ((n : ℝ) * u) / 2 ≤ (m : ℝ) * u)
    (hhi : (m : ℝ) * u ≤ 2 * ((n : ℝ) * u)) :
    ((m : ℝ) * u - (n : ℝ) * u = ((m - n : ℤ) : ℝ) * u) ∧
    (|(m : ℝ) * u - (n : ℝ) * u| ≤ (n : ℝ) * u) ∧
    (|m - n| ≤ n) := by
  have heq : (m : ℝ) * u - (n : ℝ) * u = ((m - n : ℤ) : ℝ) * u := by
    push_cast
    ring
  have habs : |(m : ℝ) * u - (n : ℝ) * u| ≤ (n : ℝ) * u := by
    rw [abs_le]
    constructor <;> linarith
  have hint : |m - n| ≤ n := by
    have hmul : (|(m - n : ℤ)| : ℝ) * u ≤ (n : ℝ) * u := by
      have hcast : (|(m - n : ℤ)| : ℝ) * u = |(m : ℝ) * u - (n : ℝ) * u| := by
        rw [heq, abs_mul, abs_of_pos hu]
      linarith
    have hr : (|(m - n : ℤ)| : ℝ) ≤ (n : ℝ) := le_of_mul_le_mul_right hmul hu
    exact_mod_cast hr
  exact ⟨heq, habs, hint⟩

/-- Theorem 2 (Boldo-Melquiond Round-to-Odd Midpoint-Tie Immunity):
An odd integer significand `2 k + 1` never equals any even midpoint `2 m`, so
for any positive grid step `u > 0`, `(2 k + 1) * u ≠ (2 m) * u`, eliminating
double-rounding midpoint ambiguity. -/
theorem round_odd_no_tie (k m : ℤ) (u : ℝ) (hu : 0 < u) :
    (2 * k + 1 ≠ 2 * m) ∧
    (((2 * k + 1 : ℤ) : ℝ) * u ≠ ((2 * m : ℤ) : ℝ) * u) := by
  have hint : 2 * k + 1 ≠ 2 * m := by omega
  refine ⟨hint, ?_⟩
  intro hreal
  have h1 : ((2 * k + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := mul_right_cancel₀ (ne_of_gt hu) hreal
  exact hint (Int.cast_injective h1)

/-- Theorem 3 (2-Delta Argmax Margin Preservation Under Quantization):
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

/-- Theorem 4 (Round-to-Nearest Half-ULP Error Ceiling):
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

/-- Theorem 5 (Catastrophic Cancellation Condition-Number Blow-Up):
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
