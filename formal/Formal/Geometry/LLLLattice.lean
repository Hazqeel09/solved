import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Tactic

/-!
# LLL-reduced bases: first-vector bound, Hadamard's inequality, 2D Hermite equality case

Lean 4 / Mathlib statements for the following.

* `lovasz_2d_bound`: the two-vector Lovasz step `(delta - 1/4) ‖b1*‖² ≤ ‖b2*‖²`.
* `lll_first_vector_bound`: for a basis satisfying the size-reduction and Lovasz
  conditions on its Gram-Schmidt vectors (Mathlib's `gramSchmidt`), the first vector obeys
  `‖b 0‖² ≤ (4/(4 delta - 1))^(n-1) ‖v‖²` for every nonzero integer combination `v`
  (Lenstra-Lenstra-Lovasz 1982, Prop. (1.11), with the general-`delta` factor from the remark after (1.6)). This is derived from the definitions, not
  assumed.
* `hadamard_det_le`, `hadamard_matrix_det_le`: Hadamard's inequality (wrapping Mathlib's
  `Orientation.abs_volumeForm_apply_le`).
* `gs_norm_le_norm`, `prod_gs_norm_le`: Gram-Schmidt norms are at most the basis norms.
* `gauss_2d_minkowski`, `hexagonal_attains_gauss_bound`: the 2D Gauss-reduced bound with
  constant `2/√3` and its equality case on the hexagonal basis.
* `lovasz_swap_drop`: a division rearrangement used in the swap step.
-/

namespace Formal.Geometry.LLLLattice

open scoped BigOperators
open Finset

section TwoDim

/-- (2D Lovasz step) For orthogonal Gram-Schmidt vectors `inner ℝ b2s b1s = 0`,
size-reduction `|μ| ≤ 1/2`, and Lovasz inequality `δ ‖b1s‖² ≤ ‖b2s + μ • b1s‖²`, we get
`(δ - 1/4) ‖b1s‖² ≤ ‖b2s‖²` (and `(1/2) ‖b1s‖² ≤ ‖b2s‖²` at `δ = 3/4`). -/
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

end TwoDim

section GramSchmidtData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Chain of adjacent Lovasz steps: if the vectors `bs i` are pairwise orthogonal, size-reduced
(`|μ i k| ≤ 1/2` for `k < i < n`) and satisfy the Lovasz inequality for `i + 1 < n`, then
`‖bs 0‖² ≤ (1/(δ - 1/4))^j ‖bs j‖²` for all `j < n`. -/
theorem gs_chain (bs : ℕ → E) (μ : ℕ → ℕ → ℝ) (δ : ℝ) (n : ℕ)
    (horth : ∀ i j, i ≠ j → inner ℝ (bs i) (bs j) = 0)
    (hsize : ∀ i k, k < i → i < n → |μ i k| ≤ 1 / 2)
    (hlov : ∀ i, i + 1 < n → δ * ‖bs i‖ ^ 2 ≤ ‖bs (i + 1) + μ (i + 1) i • bs i‖ ^ 2)
    (hδ : 1 / 4 < δ) :
    ∀ j, j < n → ‖bs 0‖ ^ 2 ≤ (1 / (δ - 1 / 4)) ^ j * ‖bs j‖ ^ 2 := by
  have hα : 0 < δ - 1 / 4 := by linarith
  have hαinv : 0 < 1 / (δ - 1 / 4) := one_div_pos.mpr hα
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : j < n := by omega
    have hstep := (lovasz_2d_bound (bs j) (bs (j + 1)) (μ (j + 1) j) δ
      (horth (j + 1) j (by omega)) (hsize (j + 1) j (by omega) hj) (hlov j hj)).1
    have h1 : ‖bs j‖ ^ 2 ≤ 1 / (δ - 1 / 4) * ‖bs (j + 1)‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hstep hαinv.le
      have heq : 1 / (δ - 1 / 4) * ((δ - 1 / 4) * ‖bs j‖ ^ 2) = ‖bs j‖ ^ 2 := by
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      linarith
    calc ‖bs 0‖ ^ 2 ≤ (1 / (δ - 1 / 4)) ^ j * ‖bs j‖ ^ 2 := ih hj'
      _ ≤ (1 / (δ - 1 / 4)) ^ j * (1 / (δ - 1 / 4) * ‖bs (j + 1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hαinv.le j)
      _ = (1 / (δ - 1 / 4)) ^ (j + 1) * ‖bs (j + 1)‖ ^ 2 := by ring

/-- `b i = bs i + ∑_{k<i} μ i k • bs k` with orthogonal `bs` gives `⟪b i, bs j⟫ = 0` for `i < j`. -/
theorem inner_b_bs_lt (bs b : ℕ → E) (μ : ℕ → ℕ → ℝ)
    (horth : ∀ i j, i ≠ j → inner ℝ (bs i) (bs j) = 0)
    (hdec : ∀ i, b i = bs i + ∑ k ∈ Iio i, μ i k • bs k) {i j : ℕ} (hij : i < j) :
    inner ℝ (b i) (bs j) = 0 := by
  rw [hdec i, inner_add_left, sum_inner, horth i j (by omega)]
  have : ∀ k ∈ Iio i, inner ℝ (μ i k • bs k) (bs j) = 0 := by
    intro k hk
    have hk' : k < i := mem_Iio.mp hk
    rw [inner_smul_left, horth k j (by omega)]
    simp
  rw [sum_eq_zero this]
  simp

/-- Under the same decomposition, `⟪b j, bs j⟫ = ‖bs j‖²`. -/
theorem inner_b_bs_self (bs b : ℕ → E) (μ : ℕ → ℕ → ℝ)
    (horth : ∀ i j, i ≠ j → inner ℝ (bs i) (bs j) = 0)
    (hdec : ∀ i, b i = bs i + ∑ k ∈ Iio i, μ i k • bs k) (j : ℕ) :
    inner ℝ (b j) (bs j) = ‖bs j‖ ^ 2 := by
  rw [hdec j, inner_add_left, sum_inner, real_inner_self_eq_norm_sq]
  have : ∀ k ∈ Iio j, inner ℝ (μ j k • bs k) (bs j) = 0 := by
    intro k hk
    have hk' : k < j := mem_Iio.mp hk
    rw [inner_smul_left, horth k j (by omega)]
    simp
  rw [sum_eq_zero this]
  simp

/-- The Gram-Schmidt vector is not longer than the basis vector:
`‖bs i‖ ≤ ‖b i‖` when `b i = bs i + ∑_{k<i} μ i k • bs k` with `bs` orthogonal. -/
theorem gs_norm_le_norm (bs b : ℕ → E) (μ : ℕ → ℕ → ℝ)
    (horth : ∀ i j, i ≠ j → inner ℝ (bs i) (bs j) = 0)
    (hdec : ∀ i, b i = bs i + ∑ k ∈ Iio i, μ i k • bs k) (i : ℕ) :
    ‖bs i‖ ≤ ‖b i‖ := by
  have hperp : inner ℝ (bs i) (∑ k ∈ Iio i, μ i k • bs k) = 0 := by
    rw [inner_sum]
    refine sum_eq_zero (fun k hk => ?_)
    have hk' : k < i := mem_Iio.mp hk
    rw [inner_smul_right, horth i k (by omega)]
    simp
  have hsq : ‖b i‖ ^ 2 = ‖bs i‖ ^ 2 + ‖∑ k ∈ Iio i, μ i k • bs k‖ ^ 2 := by
    conv_lhs => rw [hdec i]
    rw [norm_add_sq_real, hperp]
    ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [sq_nonneg ‖∑ k ∈ Iio i, μ i k • bs k‖]

/-- Product form: `∏_{i<n} ‖bs i‖ ≤ ∏_{i<n} ‖b i‖` for a Gram-Schmidt decomposition. -/
theorem prod_gs_norm_le (bs b : ℕ → E) (μ : ℕ → ℕ → ℝ)
    (horth : ∀ i j, i ≠ j → inner ℝ (bs i) (bs j) = 0)
    (hdec : ∀ i, b i = bs i + ∑ k ∈ Iio i, μ i k • bs k) (n : ℕ) :
    ∏ i ∈ range n, ‖bs i‖ ≤ ∏ i ∈ range n, ‖b i‖ :=
  by
  gcongr with i hi
  exact gs_norm_le_norm bs b μ horth hdec i

/-- `⟪∑_{i<n} z i • b i, bs j⟫ = z j ‖bs j‖²` when `z i = 0` for `j < i < n`. -/
theorem inner_lattice_vec (bs b : ℕ → E) (μ : ℕ → ℕ → ℝ) (z : ℕ → ℤ) (n j : ℕ)
    (horth : ∀ i j, i ≠ j → inner ℝ (bs i) (bs j) = 0)
    (hdec : ∀ i, b i = bs i + ∑ k ∈ Iio i, μ i k • bs k) (hj : j < n)
    (hz : ∀ i, j < i → i < n → z i = 0) :
    inner ℝ (∑ i ∈ range n, (z i : ℝ) • b i) (bs j) = (z j : ℝ) * ‖bs j‖ ^ 2 := by
  rw [sum_inner, sum_eq_single j]
  · rw [inner_smul_left, inner_b_bs_self bs b μ horth hdec j]
    simp
  · intro i hi hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [inner_smul_left, inner_b_bs_lt bs b μ horth hdec h]
      simp
    · rw [hz i h (mem_range.mp hi)]
      simp
  · intro h
    exact absurd (mem_range.mpr hj) h

/-- **First-vector bound from reducedness (abstract Gram-Schmidt data).** Let `bs` be pairwise
orthogonal and nonzero on `i < n`, `b i = bs i + ∑_{k<i} μ i k • bs k` (so `bs` is the
Gram-Schmidt orthogonalization of `b`), `|μ i k| ≤ 1/2` for `k < i < n` (size-reduced),
`δ ‖bs i‖² ≤ ‖bs (i+1) + μ (i+1) i • bs i‖²` for `i + 1 < n` (Lovasz), and `1/4 < δ ≤ 1`.
Then for every integer vector `z`, not zero on `i < n`,
`‖b 0‖² ≤ (4/(4δ-1))^(n-1) ‖∑_{i<n} z i • b i‖²`. -/
theorem lll_first_vector_bound_abstract (bs b : ℕ → E) (μ : ℕ → ℕ → ℝ) (δ : ℝ) (n : ℕ)
    (horth : ∀ i j, i ≠ j → inner ℝ (bs i) (bs j) = 0)
    (hdec : ∀ i, b i = bs i + ∑ k ∈ Iio i, μ i k • bs k)
    (hne : ∀ i, i < n → bs i ≠ 0)
    (hsize : ∀ i k, k < i → i < n → |μ i k| ≤ 1 / 2)
    (hlov : ∀ i, i + 1 < n → δ * ‖bs i‖ ^ 2 ≤ ‖bs (i + 1) + μ (i + 1) i • bs i‖ ^ 2)
    (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) (z : ℕ → ℤ) (hz : ∃ i, i < n ∧ z i ≠ 0) :
    ‖b 0‖ ^ 2 ≤ (4 / (4 * δ - 1)) ^ (n - 1) * ‖∑ i ∈ range n, (z i : ℝ) • b i‖ ^ 2 := by
  have hα : (4 / (4 * δ - 1)) = 1 / (δ - 1 / 4) := by
    have : (4 * δ - 1) = 4 * (δ - 1 / 4) := by ring
    rw [this]
    field_simp
  rw [hα]
  have hαpos : 0 < δ - 1 / 4 := by linarith
  have hα1 : 1 ≤ 1 / (δ - 1 / 4) := by
    rw [le_div_iff₀ hαpos]; linarith
  -- the largest index with nonzero coefficient
  obtain ⟨j, hjmem, hjmax⟩ := (range n |>.filter (fun i => z i ≠ 0)).exists_max_image id
    (by obtain ⟨i, hi, hzi⟩ := hz; exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hzi⟩⟩)
  obtain ⟨hjn, hzj⟩ := mem_filter.mp hjmem
  have hjn' : j < n := mem_range.mp hjn
  have hzero : ∀ i, j < i → i < n → z i = 0 := by
    intro i hji hin
    by_contra hzi
    have := hjmax i (mem_filter.mpr ⟨mem_range.mpr hin, hzi⟩)
    simp only [id] at this
    omega
  set v := ∑ i ∈ range n, (z i : ℝ) • b i with hv
  have hinner := inner_lattice_vec bs b μ z n j horth hdec hjn' hzero
  have hbspos : 0 < ‖bs j‖ := norm_pos_iff.mpr (hne j hjn')
  have hzabs : (1 : ℝ) ≤ |(z j : ℝ)| := by
    have : (1 : ℤ) ≤ |z j| := Int.one_le_abs hzj
    exact_mod_cast this
  have hcs : |inner ℝ v (bs j)| ≤ ‖v‖ * ‖bs j‖ := abs_real_inner_le_norm _ _
  rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖bs j‖)] at hcs
  have hbsv : ‖bs j‖ ≤ ‖v‖ := by
    have h1 : |(z j : ℝ)| * ‖bs j‖ ^ 2 ≤ ‖v‖ * ‖bs j‖ := hcs
    have h2 : ‖bs j‖ ^ 2 ≤ |(z j : ℝ)| * ‖bs j‖ ^ 2 := by nlinarith [sq_nonneg ‖bs j‖]
    have h3 : ‖bs j‖ * ‖bs j‖ ≤ ‖v‖ * ‖bs j‖ := by nlinarith
    exact le_of_mul_le_mul_right h3 hbspos
  have hb0 : b 0 = bs 0 := by rw [hdec 0]; simp
  have hchain := gs_chain bs μ δ n horth hsize hlov hδ j hjn'
  have hpow : (1 / (δ - 1 / 4)) ^ j ≤ (1 / (δ - 1 / 4)) ^ (n - 1) :=
    pow_le_pow_right₀ hα1 (by omega)
  have hsq : ‖bs j‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbsv 2
  rw [hb0]
  calc ‖bs 0‖ ^ 2 ≤ (1 / (δ - 1 / 4)) ^ j * ‖bs j‖ ^ 2 := hchain
    _ ≤ (1 / (δ - 1 / 4)) ^ (n - 1) * ‖v‖ ^ 2 :=
        mul_le_mul hpow hsq (sq_nonneg _) (pow_nonneg (by linarith) _)

/-- Coefficient `μ i k = ⟪gs k, b i⟫ / ‖gs k‖²` of the Gram-Schmidt decomposition (Mathlib's
`gramSchmidt`). -/
noncomputable def gsCoeff (b : ℕ → E) (i k : ℕ) : ℝ :=
  inner ℝ (InnerProductSpace.gramSchmidt ℝ b k) (b i) / ‖InnerProductSpace.gramSchmidt ℝ b k‖ ^ 2

/-- `b` is `δ`-LLL-reduced on its first `n` vectors: independent (the Gram-Schmidt vectors are
nonzero), size-reduced (`|μ i k| ≤ 1/2`), and the Lovasz condition
`δ ‖b*_i‖² ≤ ‖b*_{i+1} + μ_{i+1,i} b*_i‖²` holds (Lenstra-Lenstra-Lovasz 1982, reducedness conditions (1.4)-(1.5)). -/
structure IsLLLReduced (b : ℕ → E) (n : ℕ) (δ : ℝ) : Prop where
  gs_ne : ∀ i, i < n → InnerProductSpace.gramSchmidt ℝ b i ≠ 0
  size : ∀ i k, k < i → i < n → |gsCoeff b i k| ≤ 1 / 2
  lovasz : ∀ i, i + 1 < n →
    δ * ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2 ≤
      ‖InnerProductSpace.gramSchmidt ℝ b (i + 1) +
        gsCoeff b (i + 1) i • InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2

/-- **LLL first-vector bound** (Lenstra-Lenstra-Lovasz 1982, Prop. (1.11), general-`delta` factor from the remark after (1.6);
squared form). If `b` is `δ`-LLL-reduced on `n` vectors with `1/4 < δ ≤ 1`, then for every
integer vector `z` that is not identically zero on `i < n`,
`‖b 0‖² ≤ (4/(4δ-1))^(n-1) ‖∑_{i<n} z i • b i‖²`. In particular, for `δ = 3/4` the factor
is `2^(n-1)`. -/
theorem lll_first_vector_bound (b : ℕ → E) (n : ℕ) (δ : ℝ) (h : IsLLLReduced b n δ)
    (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) (z : ℕ → ℤ) (hz : ∃ i, i < n ∧ z i ≠ 0) :
    ‖b 0‖ ^ 2 ≤ (4 / (4 * δ - 1)) ^ (n - 1) * ‖∑ i ∈ range n, (z i : ℝ) • b i‖ ^ 2 := by
  refine lll_first_vector_bound_abstract (InnerProductSpace.gramSchmidt ℝ b) b (gsCoeff b) δ n
    (fun i j hij => InnerProductSpace.gramSchmidt_orthogonal ℝ b hij)
    (fun i => ?_) h.gs_ne h.size h.lovasz hδ hδ1 z hz
  have := InnerProductSpace.gramSchmidt_def'' ℝ b i
  simpa [gsCoeff] using this

/-- Root form of `lll_first_vector_bound`: `‖b 0‖ ≤ √((4/(4δ-1))^(n-1)) ‖v‖`. -/
theorem lll_first_vector_bound_norm (b : ℕ → E) (n : ℕ) (δ : ℝ) (h : IsLLLReduced b n δ)
    (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) (z : ℕ → ℤ) (hz : ∃ i, i < n ∧ z i ≠ 0) :
    ‖b 0‖ ≤ Real.sqrt ((4 / (4 * δ - 1)) ^ (n - 1)) * ‖∑ i ∈ range n, (z i : ℝ) • b i‖ := by
  have h2 := lll_first_vector_bound b n δ h hδ hδ1 z hz
  have hnn : 0 ≤ (4 / (4 * δ - 1)) ^ (n - 1) := by
    apply pow_nonneg; apply div_nonneg <;> linarith
  calc ‖b 0‖ = Real.sqrt (‖b 0‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((4 / (4 * δ - 1)) ^ (n - 1) * ‖∑ i ∈ range n, (z i : ℝ) • b i‖ ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = _ := by rw [Real.sqrt_mul hnn, Real.sqrt_sq (norm_nonneg _)]

end GramSchmidtData

section Hadamard

/-- **Hadamard's inequality** in a finite-dimensional real inner product space: for an
orthonormal basis `e` indexed by `Fin n` and any `n` vectors `v i`,
`|det_e (v)| ≤ ∏ ‖v i‖`. Wraps Mathlib's `Orientation.abs_volumeForm_apply_le`. -/
theorem hadamard_det_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (e : OrthonormalBasis (Fin n) ℝ E) (v : Fin n → E) :
    |e.toBasis.det v| ≤ ∏ i, ‖v i‖ := by
  have : Fact (Module.finrank ℝ E = n) := ⟨hdim⟩
  let o : Orientation ℝ E (Fin n) := e.toBasis.orientation
  rw [← o.volumeForm_robust' e v]
  exact o.abs_volumeForm_apply_le v

/-- **Hadamard's inequality for real matrices** (column form):
`|det M| ≤ ∏_j √(∑_i M i j ^ 2)`. -/
theorem hadamard_matrix_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det| ≤ ∏ j, Real.sqrt (∑ i, M i j ^ 2) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have h := hadamard_det_le hdim (EuclideanSpace.basisFun (Fin n) ℝ)
    (fun j => WithLp.toLp 2 (fun i => M i j))
  have hdet : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun j => WithLp.toLp 2 (fun i => M i j)) = M.det := by
    rw [Module.Basis.det_apply]
    congr 1
  rw [hdet] at h
  refine h.trans (le_of_eq (prod_congr rfl (fun j _ => ?_)))
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

end Hadamard

section Hermite2D

/-- (2D Gauss-reduced bound) For a 2D Gauss-reduced basis in Gram-Schmidt data
(`n1sq ≤ n2sq + μ² n1sq`, `|μ| ≤ 1/2`): `(3/4) n1sq ≤ n2sq` and
`n1sq ≤ (2/√3) √(n1sq n2sq)`, where `n1sq = ‖b1*‖²`, `n2sq = ‖b2*‖²` and `√(n1sq n2sq)` is
the covolume of the planar lattice. -/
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

/-- **Equality case on the hexagonal basis.** For `b1 = (1, 0)` and `b2 = (1/2, √3/2)`:
`μ = ⟪b2, b1⟫/⟪b1, b1⟫ = 1/2`, `‖b1‖² = 1`, `‖b2 - μ b1‖² = 3/4`; the Gauss-reducedness
hypothesis `n1sq ≤ n2sq + μ² n1sq` holds (with equality), and
`n1sq = (2/√3) √(n1sq n2sq)` holds with equality. This shows the constant `2/√3` in
`gauss_2d_minkowski` cannot be lowered (for this inequality in terms of `n1sq`, `n2sq`). -/
theorem hexagonal_attains_gauss_bound :
    let b1 : ℝ × ℝ := (1, 0)
    let b2 : ℝ × ℝ := (1 / 2, Real.sqrt 3 / 2)
    let mu : ℝ := (b2.1 * b1.1 + b2.2 * b1.2) / (b1.1 ^ 2 + b1.2 ^ 2)
    let n1sq : ℝ := b1.1 ^ 2 + b1.2 ^ 2
    let n2sq : ℝ := (b2.1 - mu * b1.1) ^ 2 + (b2.2 - mu * b1.2) ^ 2
    mu = 1 / 2 ∧ n1sq = 1 ∧ n2sq = 3 / 4 ∧ n1sq = n2sq + mu ^ 2 * n1sq ∧
      n1sq = (2 / Real.sqrt 3) * Real.sqrt (n1sq * n2sq) := by
  intro b1 b2 mu n1sq n2sq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmu : mu = 1 / 2 := by simp [mu, b1, b2]
  have hn1 : n1sq = 1 := by simp [n1sq, b1]
  have hn2 : n2sq = 3 / 4 := by
    simp only [n2sq, hmu, b1, b2]
    nlinarith [h3]
  refine ⟨hmu, hn1, hn2, ?_, ?_⟩
  · rw [hn1, hn2, hmu]; norm_num
  · rw [hn1, hn2]
    have : Real.sqrt (1 * (3 / 4 : ℝ)) = Real.sqrt 3 / 2 := by
      rw [show (1 * (3 / 4 : ℝ)) = (Real.sqrt 3 / 2) ^ 2 by nlinarith [h3]]
      exact Real.sqrt_sq (by positivity)
    rw [this]
    field_simp

end Hermite2D

/-- (Swap step, division form) If `n2projSq < δ · n1sq` with `n1sq > 0` and `δ < 1`, then
`n2projSq / n1sq < δ < 1`. This is the rearrangement used when a Lovasz swap replaces
`‖b1*‖²` by `‖b2* + μ b1*‖²`; it is not the full potential-function termination argument. -/
theorem lovasz_swap_drop (n1sq n2projSq delta : ℝ)
    (hn1 : 0 < n1sq) (hfail : n2projSq < delta * n1sq) (hd1 : delta < 1) :
    (n2projSq / n1sq < delta) ∧
    (n2projSq / n1sq < 1) := by
  have h1 : n2projSq / n1sq < delta := (div_lt_iff₀ hn1).mpr hfail
  exact ⟨h1, lt_trans h1 hd1⟩

end Formal.Geometry.LLLLattice
