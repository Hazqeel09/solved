import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Sparse recovery for a sensing matrix `A : Matrix κ ι ℝ`

Notation: `supp x = {i | x i ≠ 0}`, `x` is `s`-sparse if `|supp x| ≤ s`, and `‖x‖₁ = ∑ |x i|`.

* `NSP A s`: the (strict) null-space property of order `s`: for every nonzero `h ∈ ker A` and
  every `S` with `|S| ≤ s`, `‖h_S‖₁ < ‖h_{Sᶜ}‖₁`.
* `nsp_recovery` and `nsp_of_unique_l1`: `A` has the NSP of order `s` iff every `s`-sparse `x` is the
  unique `ℓ₁`-minimiser of `{z | A z = A x}` (Foucart–Rauhut, *A Mathematical Introduction to
  Compressive Sensing*, Ch. 4; Donoho–Huo 2001, Gribonval–Nielsen 2003).
* `robust_nsp_stability`: the (noiseless) stable `ρ`-NSP (called `RobustNSP` here; it has no noise term) gives the `ℓ₁` error bound
  `‖x̂ − x‖₁ ≤ (1+ρ)/(1−ρ) · 2‖x_{Sᶜ}‖₁` for any `x̂` with `A x̂ = A x`, `‖x̂‖₁ ≤ ‖x‖₁`
  (Cohen–Dahmen–DeVore 2009; Foucart–Rauhut Ch. 4, stable null-space property).
* `RIP A s δ`: the restricted isometry property of order `s` and constant `δ`.
  `rip_injective` / `l0_unique_of_rip`: RIP of order `2s` with `δ < 1` makes `A` injective on
  `2s`-sparse vectors, hence `s`-sparse vectors are uniquely determined by `A x` (`ℓ₀` uniqueness).
* `l0_unique_iff_no_sparse_kernel` and `measurements_lower_bound`: `ℓ₀` uniqueness at sparsity
  `s` is equivalent to "no nonzero `2s`-sparse vector in `ker A`" (spark `> 2s`) and forces
  `min (2s) (card ι) ≤ card κ` (rank–nullity / dimension count).

RIP ⇒ NSP (e.g. `δ_{2s} < 4/√41`, Foucart–Rauhut Ch. 6) is **not** formalized here.
-/

namespace Formal.Geometry.SparseNSP

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The support `{i | x i ≠ 0}`. -/
noncomputable def supp (x : ι → ℝ) : Finset ι := Finset.univ.filter fun i => x i ≠ 0

/-- Strict null-space property of order `s` for the sensing matrix `A`. -/
def NSP (A : Matrix κ ι ℝ) (s : ℕ) : Prop :=
  ∀ h : ι → ℝ, A.mulVec h = 0 → h ≠ 0 → ∀ S : Finset ι, S.card ≤ s →
    ∑ i ∈ S, |h i| < ∑ j ∈ Sᶜ, |h j|

/-- Stable (`ρ`) null-space property of order `s` (named `RobustNSP` here; there is no noise term). -/
def RobustNSP (A : Matrix κ ι ℝ) (s : ℕ) (ρ : ℝ) : Prop :=
  ∀ h : ι → ℝ, A.mulVec h = 0 → ∀ S : Finset ι, S.card ≤ s →
    ∑ i ∈ S, |h i| ≤ ρ * ∑ j ∈ Sᶜ, |h j|

/-- Restricted isometry property of order `s` with constant `δ`. -/
def RIP (A : Matrix κ ι ℝ) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ z : ι → ℝ, (supp z).card ≤ s →
    (1 - δ) * ∑ i, z i ^ 2 ≤ ∑ k, (A.mulVec z k) ^ 2 ∧
    ∑ k, (A.mulVec z k) ^ 2 ≤ (1 + δ) * ∑ i, z i ^ 2

/-- Every `s`-sparse vector is determined by its measurement (`ℓ₀` uniqueness). -/
def L0Unique (A : Matrix κ ι ℝ) (s : ℕ) : Prop :=
  ∀ x y : ι → ℝ, (supp x).card ≤ s → (supp y).card ≤ s → A.mulVec x = A.mulVec y → x = y

/-- Core `ℓ₁` estimate: if `x` vanishes off `S` and `‖h_S‖₁ < ‖h_{Sᶜ}‖₁` then
`‖x‖₁ < ‖x + h‖₁`. -/
theorem l1_lt_of_nsp_split (x h : ι → ℝ) (S : Finset ι)
    (hsupp : ∀ j ∈ Sᶜ, x j = 0)
    (hnsp : ∑ i ∈ S, |h i| < ∑ j ∈ Sᶜ, |h j|) :
    ∑ i, |x i| < ∑ i, |x i + h i| := by
  have hx_split : ∑ i, |x i| = ∑ i ∈ S, |x i| := by
    rw [← Finset.sum_add_sum_compl S (fun i => |x i|)]
    have hz : ∑ j ∈ Sᶜ, |x j| = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hsupp j hj, abs_zero]
    linarith
  have hxh_split : ∑ i, |x i + h i| = (∑ i ∈ S, |x i + h i|) + ∑ j ∈ Sᶜ, |h j| := by
    rw [← Finset.sum_add_sum_compl S (fun i => |x i + h i|)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsupp j hj, zero_add]
  have hS_lb : (∑ i ∈ S, |x i|) - (∑ i ∈ S, |h i|) ≤ ∑ i ∈ S, |x i + h i| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have htri : |x i| ≤ |x i + h i| + |h i| := by
      have := abs_add_le (x i + h i) (-h i)
      simpa [add_assoc] using this
    linarith
  linarith

/-- **NSP ⇒ unique `ℓ₁` recovery.** If `A` has the NSP of order `s`, `x` is `s`-sparse, and
`z ≠ x` has `A z = A x`, then `‖x‖₁ < ‖z‖₁`. -/
theorem nsp_recovery (A : Matrix κ ι ℝ) (s : ℕ) (hN : NSP A s)
    (x : ι → ℝ) (hx : (supp x).card ≤ s) (z : ι → ℝ)
    (hz : A.mulVec z = A.mulVec x) (hne : z ≠ x) :
    ∑ i, |x i| < ∑ i, |z i| := by
  set h : ι → ℝ := z - x with hh
  have hker : A.mulVec h = 0 := by rw [hh, Matrix.mulVec_sub, hz, sub_self]
  have hh0 : h ≠ 0 := sub_ne_zero.mpr hne
  have hnsp := hN h hker hh0 (supp x) hx
  have hsupp : ∀ j ∈ (supp x)ᶜ, x j = 0 := by
    intro j hj
    simp only [supp, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hj
    exact hj
  have := l1_lt_of_nsp_split x h (supp x) hsupp hnsp
  have e : ∀ i, x i + h i = z i := fun i => by simp [hh]
  simpa [e] using this

/-- **Unique `ℓ₁` recovery ⇒ NSP** (converse of `nsp_recovery`). -/
theorem nsp_of_unique_l1 (A : Matrix κ ι ℝ) (s : ℕ)
    (H : ∀ x : ι → ℝ, (supp x).card ≤ s → ∀ z : ι → ℝ,
      A.mulVec z = A.mulVec x → z ≠ x → ∑ i, |x i| < ∑ i, |z i|) :
    NSP A s := by
  intro h hker hh0 S hS
  set x : ι → ℝ := fun i => if i ∈ S then h i else 0 with hx
  set z : ι → ℝ := fun i => if i ∈ S then 0 else -h i with hz
  have hxz : x - z = h := by
    funext i; by_cases hi : i ∈ S <;> simp [hx, hz, hi]
  have hsupp : (supp x).card ≤ s := by
    refine le_trans (Finset.card_le_card ?_) hS
    intro i hi
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, hx] at hi
    by_contra hiS
    simp [hiS] at hi
  have hA : A.mulVec z = A.mulVec x := by
    have : A.mulVec (x - z) = 0 := by rw [hxz]; exact hker
    rw [Matrix.mulVec_sub, sub_eq_zero] at this
    exact this.symm
  have hne : z ≠ x := by
    intro hzx; apply hh0; rw [← hxz, hzx, sub_self]
  have key := H x hsupp z hA hne
  have e1 : ∑ i, |x i| = ∑ i ∈ S, |h i| := by
    simp only [hx, apply_ite abs, abs_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have e2 : ∑ i, |z i| = ∑ j ∈ Sᶜ, |h j| := by
    have : ∀ i, |z i| = if i ∈ Sᶜ then |h i| else 0 := by
      intro i; by_cases hi : i ∈ S <;> simp [hz, hi]
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e1, e2] at key
  exact key

/-- **Stable-NSP `ℓ₁` stability.** If `A` has the `ρ`-NSP of order `s` (`0 ≤ ρ < 1`),
`|S| ≤ s`, `A x̂ = A x` and `‖x̂‖₁ ≤ ‖x‖₁`, then
`‖x̂ − x‖₁ ≤ ((1+ρ)/(1−ρ)) · 2 ‖x_{Sᶜ}‖₁`. -/
theorem robust_nsp_stability (A : Matrix κ ι ℝ) (s : ℕ) (ρ : ℝ)
    (hr0 : 0 ≤ ρ) (hr1 : ρ < 1) (hR : RobustNSP A s ρ)
    (x xHat : ι → ℝ) (S : Finset ι) (hS : S.card ≤ s)
    (hA : A.mulVec xHat = A.mulVec x)
    (hmin : ∑ i, |xHat i| ≤ ∑ i, |x i|) :
    ∑ i, |xHat i - x i| ≤ ((1 + ρ) / (1 - ρ)) * (2 * ∑ j ∈ Sᶜ, |x j|) := by
  have hker : A.mulVec (xHat - x) = 0 := by rw [Matrix.mulVec_sub, hA, sub_self]
  have hrnsp : ∑ i ∈ S, |xHat i - x i| ≤ ρ * ∑ j ∈ Sᶜ, |xHat j - x j| := by
    simpa using hR (xHat - x) hker S hS
  set h : ι → ℝ := fun i => xHat i - x i with hh
  have hS' : (∑ i ∈ S, |x i|) - (∑ i ∈ S, |h i|) ≤ ∑ i ∈ S, |xHat i| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have htri : |x i| ≤ |xHat i| + |xHat i - x i| := by
      have := abs_add_le (xHat i) (-(xHat i - x i))
      have heq : xHat i + -(xHat i - x i) = x i := by ring
      rw [heq, abs_neg] at this
      exact this
    dsimp only [h]
    linarith
  have hSc : (∑ j ∈ Sᶜ, |h j|) - (∑ j ∈ Sᶜ, |x j|) ≤ ∑ j ∈ Sᶜ, |xHat j| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    have htri : |xHat j - x j| ≤ |xHat j| + |x j| := abs_sub (xHat j) (x j)
    dsimp only [h]
    linarith
  have hx_tot : (∑ i ∈ S, |x i|) + (∑ j ∈ Sᶜ, |x j|) = ∑ i, |x i| :=
    Finset.sum_add_sum_compl S (fun i => |x i|)
  have hxH_tot : (∑ i ∈ S, |xHat i|) + (∑ j ∈ Sᶜ, |xHat j|) = ∑ i, |xHat i| :=
    Finset.sum_add_sum_compl S (fun i => |xHat i|)
  have hh_tot : (∑ i ∈ S, |h i|) + (∑ j ∈ Sᶜ, |h j|) = ∑ i, |h i| :=
    Finset.sum_add_sum_compl S (fun i => |h i|)
  have htail_le : (1 - ρ) * (∑ j ∈ Sᶜ, |h j|) ≤ 2 * ∑ j ∈ Sᶜ, |x j| := by
    have : ∑ j ∈ Sᶜ, |h j| ≤ (∑ i ∈ S, |h i|) + 2 * ∑ j ∈ Sᶜ, |x j| := by linarith
    dsimp only [h] at this
    linarith
  have h1mr : 0 < 1 - ρ := by linarith
  have hsum_le : ∑ i, |h i| ≤ (1 + ρ) * ∑ j ∈ Sᶜ, |h j| := by
    dsimp only [h] at hh_tot ⊢
    linarith
  have hdiv : ∑ j ∈ Sᶜ, |h j| ≤ (2 * ∑ j ∈ Sᶜ, |x j|) / (1 - ρ) :=
    (le_div_iff₀ h1mr).mpr (by linarith)
  have h1pr : 0 ≤ 1 + ρ := by linarith
  have hmul : (1 + ρ) * ∑ j ∈ Sᶜ, |h j| ≤ (1 + ρ) * ((2 * ∑ j ∈ Sᶜ, |x j|) / (1 - ρ)) :=
    mul_le_mul_of_nonneg_left hdiv h1pr
  have hrearr : (1 + ρ) * ((2 * ∑ j ∈ Sᶜ, |x j|) / (1 - ρ)) =
      ((1 + ρ) / (1 - ρ)) * (2 * ∑ j ∈ Sᶜ, |x j|) := by ring
  dsimp only [h] at hsum_le
  linarith

/-- Cauchy–Schwarz for sparse vectors: `‖x_S‖₁ ≤ √|S| ‖x_S‖₂`. -/
theorem l1_l2_sparsity_cap (x : ι → ℝ) (S : Finset ι) :
    ((∑ i ∈ S, |x i|) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, x i ^ 2) ∧
    (∑ i ∈ S, |x i| ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, x i ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := S) (f := fun _ => (1 : ℝ)) (g := fun i => |x i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hnn1 : 0 ≤ ∑ i ∈ S, |x i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hrt : ∑ i ∈ S, |x i| ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, x i ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg S.card)]
    calc ∑ i ∈ S, |x i| = Real.sqrt ((∑ i ∈ S, |x i|) ^ 2) := (Real.sqrt_sq hnn1).symm
      _ ≤ Real.sqrt ((S.card : ℝ) * ∑ i ∈ S, x i ^ 2) := Real.sqrt_le_sqrt hcs
  exact ⟨hcs, hrt⟩

/-- **RIP of order `m` with `δ < 1` is injective on `m`-sparse vectors.** -/
theorem rip_injective (A : Matrix κ ι ℝ) (m : ℕ) (δ : ℝ) (hδ : δ < 1) (hR : RIP A m δ)
    (z : ι → ℝ) (hz : (supp z).card ≤ m) (hne : z ≠ 0) : A.mulVec z ≠ 0 := by
  intro h0
  have hlo := (hR z hz).1
  have hpos : 0 < ∑ i, z i ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (funext hcon)
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  have hzero : ∑ k, (A.mulVec z k) ^ 2 = 0 := by simp [h0]
  have : (1 - δ) * ∑ i, z i ^ 2 > 0 := mul_pos (by linarith) hpos
  linarith

/-- `ℓ₀` uniqueness at sparsity `s` ⇔ no nonzero `2s`-sparse vector lies in `ker A`
(i.e. `spark A > 2s`). -/
theorem l0_unique_iff_no_sparse_kernel (A : Matrix κ ι ℝ) (s : ℕ) :
    L0Unique A s ↔ ∀ z : ι → ℝ, (supp z).card ≤ 2 * s → z ≠ 0 → A.mulVec z ≠ 0 := by
  constructor
  · intro H z hz hne hker
    -- split the support of `z` into two parts of size ≤ s
    obtain ⟨S1, hS1sub, hS1card⟩ :=
      Finset.exists_subset_card_eq (s := supp z) (n := min s (supp z).card) (min_le_right _ _)
    set u : ι → ℝ := fun i => if i ∈ S1 then z i else 0 with hu
    set v : ι → ℝ := fun i => if i ∈ S1 then 0 else -z i with hv
    have huv : u - v = z := by
      funext i; by_cases hi : i ∈ S1 <;> simp [hu, hv, hi]
    have hsu : (supp u).card ≤ s := by
      refine le_trans (Finset.card_le_card ?_) (hS1card ▸ min_le_left s _ : S1.card ≤ s)
      intro i hi
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, hu] at hi
      by_contra hiS; simp [hiS] at hi
    have hsv : (supp v).card ≤ s := by
      have hsub : supp v ⊆ supp z \ S1 := by
        intro i hi
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, hv] at hi
        simp only [supp, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hiS : i ∈ S1
        · simp [hiS] at hi
        · refine ⟨?_, hiS⟩
          simp [hiS] at hi
          exact hi
      refine le_trans (Finset.card_le_card hsub) ?_
      rw [Finset.card_sdiff_of_subset hS1sub, hS1card]
      omega
    have hA : A.mulVec u = A.mulVec v := by
      have : A.mulVec (u - v) = 0 := by rw [huv]; exact hker
      rw [Matrix.mulVec_sub, sub_eq_zero] at this
      exact this
    have := H u v hsu hsv hA
    apply hne
    rw [← huv, this, sub_self]
  · intro H x y hx hy hxy
    by_contra hne
    have hz : (supp (x - y)).card ≤ 2 * s := by
      have hsub : supp (x - y) ⊆ supp x ∪ supp y := by
        intro i hi
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Pi.sub_apply] at hi ⊢
        by_contra hcon
        push Not at hcon
        apply hi; rw [hcon.1, hcon.2, sub_self]
      calc (supp (x - y)).card ≤ (supp x ∪ supp y).card := Finset.card_le_card hsub
        _ ≤ (supp x).card + (supp y).card := Finset.card_union_le _ _
        _ ≤ 2 * s := by omega
    exact H (x - y) hz (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, hxy, sub_self])

/-- **RIP ⇒ `ℓ₀` uniqueness**: `RIP A (2s) δ` with `δ < 1` determines every `s`-sparse vector. -/
theorem l0_unique_of_rip (A : Matrix κ ι ℝ) (s : ℕ) (δ : ℝ) (hδ : δ < 1)
    (hR : RIP A (2 * s) δ) : L0Unique A s :=
  (l0_unique_iff_no_sparse_kernel A s).mpr fun z hz hne =>
    rip_injective A (2 * s) δ hδ hR z hz hne

/-- **Measurement lower bound.** If every `s`-sparse vector is determined by `A x`, then
`A` has at least `min (2s) (card ι)` rows. -/
theorem measurements_lower_bound (A : Matrix κ ι ℝ) (s : ℕ) (hU : L0Unique A s) :
    min (2 * s) (Fintype.card ι) ≤ Fintype.card κ := by
  have hker := (l0_unique_iff_no_sparse_kernel A s).mp hU
  obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset ι)) (n := min (2 * s) (Fintype.card ι))
    (by rw [Finset.card_univ]; exact min_le_right _ _)
  let ext : (T → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun w i => if h : i ∈ T then w ⟨i, h⟩ else 0
      map_add' := fun w w' => by
        funext i; by_cases h : i ∈ T <;> simp [h]
      map_smul' := fun c w => by
        funext i; by_cases h : i ∈ T <;> simp [h] }
  let φ : (T → ℝ) →ₗ[ℝ] (κ → ℝ) := (Matrix.mulVecLin A).comp ext
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hw' : A.mulVec (ext w) = 0 := hw
    have hsp : (supp (ext w)).card ≤ 2 * s := by
      refine le_trans (Finset.card_le_card ?_) (hTcard ▸ min_le_left _ _ : T.card ≤ 2 * s)
      intro i hi
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hiT
      simp [ext, hiT] at hi
    by_contra hw0
    have hne : ext w ≠ 0 := by
      intro h0
      apply hw0
      funext i
      have := congrFun h0 i.1
      simpa [ext, i.2] using this
    exact hker (ext w) hsp hne hw'
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hTcard] using this

/-- **Measurement lower bound from RIP**: `RIP A (2s) δ` with `δ < 1` forces
`min (2s) (card ι) ≤ card κ`. -/
theorem measurements_lower_bound_of_rip (A : Matrix κ ι ℝ) (s : ℕ) (δ : ℝ) (hδ : δ < 1)
    (hR : RIP A (2 * s) δ) : min (2 * s) (Fintype.card ι) ≤ Fintype.card κ :=
  measurements_lower_bound A s (l0_unique_of_rip A s δ hδ hR)

end Formal.Geometry.SparseNSP
