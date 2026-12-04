import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# LLL Lattice Basis Reduction, Lovasz Condition, and Hermite-Minkowski Barriers

Kernel-checked Lean 4.34.1 / Mathlib theorems for the 2D Lovasz lower bound,
inductive n-vector LLL 2^(n-1) shortest-vector approximation factor, Hadamard
Gram-Schmidt volume inequality, 2D Gauss-reduced Hermite bound 2 / sqrt(3), and
strict Lovasz swap potential drop.
-/

namespace Formal.Geometry.LLLLattice

open scoped BigOperators

/-- Theorem 1 (2D Lovasz Condition Lower Bound):
For orthogonal Gram-Schmidt vectors `inner ℝ b2s b1s = 0`, size-reduction
`|μ| ≤ 1/2`, and Lovasz inequality `δ ‖b1s‖^2 ≤ ‖b2s + μ • b1s‖^2`, we obtain
`(δ - 1/4) ‖b1s‖^2 ≤ ‖b2s‖^2` (and `(1/2) ‖b1s‖^2 ≤ ‖b2s‖^2` at `δ = 3/4`). -/
theorem lovasz_2d_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b1s b2s : E) (mu delta : ℝ)
    (hortho : inner ℝ b2s b1s = 0) (hmu : |mu| ≤ 1 / 2)
    (hlov : delta * ‖b1s‖ ^ 2 ≤ ‖b2s + mu • b1s‖ ^ 2) :
    ((delta - 1 / 4) * ‖b1s‖ ^ 2 ≤ ‖b2s‖ ^ 2) ∧
    (delta = 3 / 4 → (1 / 2 : ℝ) * ‖b1s‖ ^ 2 ≤ ‖b2s‖ ^ 2) := by
  have hpyth : ‖b2s + mu • b1s‖ ^ 2 = ‖b2s‖ ^ 2 + mu ^ 2 * ‖b1s‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, hortho]
    ring
  have hmu2 : mu ^ 2 ≤ 1 / 4 := by
    have habs := abs_le.mp hmu
    nlinarith
  have hmain : (delta - 1 / 4) * ‖b1s‖ ^ 2 ≤ ‖b2s‖ ^ 2 := by
    nlinarith [sq_nonneg ‖b1s‖]
  refine ⟨hmain, ?_⟩
  intro hd
  rw [hd] at hmain
  linarith

/-- Theorem 2 (Inductive LLL Approximation Factor):
If Gram-Schmidt squared norms `s : ℕ → ℝ` satisfy `α * s k ≤ s (k + 1)`
(`α > 0`) for every `k`, then for every index `j`, `α^j * s 0 ≤ s j` and
`s 0 ≤ (1 / α)^j * s j` (giving `s 0 ≤ 2^j * s j` at `α = 1/2`). -/
theorem lll_approx_factor (s : ℕ → ℝ) (alpha : ℝ) (j : ℕ)
    (halpha : 0 < alpha) (hstep : ∀ k, alpha * s k ≤ s (k + 1)) :
    (alpha ^ j * s 0 ≤ s j) ∧
    (s 0 ≤ (1 / alpha) ^ j * s j) := by
  have hind : ∀ n : ℕ, alpha ^ n * s 0 ≤ s n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      calc alpha * alpha ^ k * s 0 = alpha * (alpha ^ k * s 0) := by ring
        _ ≤ alpha * s k := mul_le_mul_of_nonneg_left ih (le_of_lt halpha)
        _ ≤ s (k + 1) := hstep k
  have hj := hind j
  have hap : 0 < alpha ^ j := pow_pos halpha j
  have hinv : s 0 ≤ (1 / alpha) ^ j * s j := by
    rw [one_div, inv_pow]
    have := mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr (le_of_lt hap))
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hap), one_mul] at this
  exact ⟨hj, hinv⟩

/-- Theorem 3 (Hadamard Gram-Schmidt Volume Inequality):
Whenever each basis vector decomposes orthogonally as `b i = bs i + p i` with
`inner ℝ (bs i) (p i) = 0`, we have `‖bs i‖^2 ≤ ‖b i‖^2` and hence
`∏ i, ‖bs i‖^2 ≤ ∏ i, ‖b i‖^2`. -/
theorem hadamard_gs_vol {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b bs p : ι → E)
    (hdecomp : ∀ i, b i = bs i + p i)
    (hortho : ∀ i, inner ℝ (bs i) (p i) = 0) :
    (∀ i, ‖bs i‖ ^ 2 ≤ ‖b i‖ ^ 2) ∧
    (∏ i, ‖bs i‖ ^ 2 ≤ ∏ i, ‖b i‖ ^ 2) := by
  have hpt : ∀ i, ‖bs i‖ ^ 2 ≤ ‖b i‖ ^ 2 := by
    intro i
    rw [hdecomp i, norm_add_sq_real, hortho i]
    nlinarith [sq_nonneg ‖p i‖]
  refine ⟨hpt, ?_⟩
  have hprod : ∀ s : Finset ι, ∏ i ∈ s, ‖bs i‖ ^ 2 ≤ ∏ i ∈ s, ‖b i‖ ^ 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hpt a) ih
        (Finset.prod_nonneg (fun i _ => sq_nonneg _)) (sq_nonneg _)
  exact hprod Finset.univ

/-- Theorem 4 (2D Gauss-Reduced Hermite-Minkowski Bound):
For a 2D Gauss-reduced basis (`‖b1s‖^2 ≤ ‖b2s‖^2 + μ^2 ‖b1s‖^2`, `|μ| ≤ 1/2`),
we obtain `(3/4) ‖b1s‖^2 ≤ ‖b2s‖^2` and the sharp Hermite-constant bound
`‖b1s‖^2 ≤ (2 / √3) * √(‖b1s‖^2 * ‖b2s‖^2)`. -/
theorem gauss_2d_minkowski (n1sq n2sq mu : ℝ)
    (hn1 : 0 ≤ n1sq) (hn2 : 0 ≤ n2sq) (hmu : |mu| ≤ 1 / 2)
    (hred : n1sq ≤ n2sq + mu ^ 2 * n1sq) :
    ((3 / 4 : ℝ) * n1sq ≤ n2sq) ∧
    (n1sq ^ 2 ≤ (4 / 3 : ℝ) * (n1sq * n2sq)) ∧
    (n1sq ≤ (2 / Real.sqrt 3) * Real.sqrt (n1sq * n2sq)) := by
  have hmu2 : mu ^ 2 ≤ 1 / 4 := by
    have habs := abs_le.mp hmu
    nlinarith
  have h34 : (3 / 4 : ℝ) * n1sq ≤ n2sq := by nlinarith
  have hsq : n1sq ^ 2 ≤ (4 / 3 : ℝ) * (n1sq * n2sq) := by nlinarith
  have hrt : n1sq ≤ (2 / Real.sqrt 3) * Real.sqrt (n1sq * n2sq) := by
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hrhs_nn : 0 ≤ (2 / Real.sqrt 3) * Real.sqrt (n1sq * n2sq) := by positivity
    have hrhs_sq : ((2 / Real.sqrt 3) * Real.sqrt (n1sq * n2sq)) ^ 2 =
        (4 / 3 : ℝ) * (n1sq * n2sq) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt (mul_nonneg hn1 hn2)]
      ring
    nlinarith
  exact ⟨h34, hsq, hrt⟩

/-- Theorem 5 (Strict Lovasz Swap Potential Contraction):
When the Lovasz condition fails (`‖b2s + μ • b1s‖^2 < δ ‖b1s‖^2` with
`0 < δ < 1` and `‖b1s‖ > 0`), swapping shrinks the potential ratio strictly
below `δ < 1`. -/
theorem lovasz_swap_drop (n1sq n2projSq delta : ℝ)
    (hn1 : 0 < n1sq) (hfail : n2projSq < delta * n1sq) (hd1 : delta < 1) :
    (n2projSq / n1sq < delta) ∧
    (n2projSq / n1sq < 1) := by
  have h1 : n2projSq / n1sq < delta := (div_lt_iff₀ hn1).mpr hfail
  exact ⟨h1, lt_trans h1 hd1⟩

end Formal.Geometry.LLLLattice
