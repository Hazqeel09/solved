import Mathlib
import Formal.Stats.NoiseConfounding.LOORiskFull

/-!
# Cauchy-Schwarz stability of the leave-one-out risk (Result L2 (i), formalized)

Companion to `Formal.Stats.NoiseConfounding.LOORisk` / `LOORiskFull`. The bounded-difference
constant `Q` of `loo_bdd_diff` is of order `κ/λ`. Here the sum over the `N` leave-one-out fits is
controlled by a Cauchy-Schwarz argument instead of a term-by-term uniform stability bound,
which gives `Q_cs = 2(M+b)(1 + κ/(Nλ)) · 2(F+b) √(κ/λ)`, of order `√(κ/λ)` (for `λ < κ`).

The proof is inverse-free: all the linear algebra is done in weak form with the bilinear form
`bil s ψ μ x v = ∑_{i ∈ s} (ψ_i ⬝ x)(ψ_i ⬝ v) + μ (x ⬝ v)` (the weak form of `B_j = ∑_{i≠j} ψ_iψ_iᵀ + μ I`).
Sherman-Morrison is replaced by the identity `ψ_j ⬝ e_j = u_j (1 + s_j)` (`resolvent_decomp`),
`u_j = ψ_j ⬝ z`, `A z = p`, `s_j = ψ_j ⬝ f_j`, `B_j f_j = ψ_j`, and `∑_j u_j² ≤ |p|²/(4μ)`
(`sum_sq_le`), which is a factor 4 better than the `∑ u_jk² ≤ u_kk` of the manuscript.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix

set_option linter.unusedSectionVars false

namespace Formal.Stats.NoiseConfounding

namespace LOORisk

section Core

variable {ι : Type*} [DecidableEq ι] {m : ℕ}

/-- The weak form of `∑_{i ∈ s} ψ_i ψ_iᵀ + μ I`. -/
def bil (s : Finset ι) (ψ : ι → Fin m → ℝ) (μ : ℝ) (x v : Fin m → ℝ) : ℝ :=
  ∑ i ∈ s, (ψ i ⬝ᵥ x) * (ψ i ⬝ᵥ v) + μ * (x ⬝ᵥ v)

lemma bil_comm (s : Finset ι) (ψ : ι → Fin m → ℝ) (μ : ℝ) (x v : Fin m → ℝ) :
    bil s ψ μ x v = bil s ψ μ v x := by
  unfold bil
  simp only [mul_comm (ψ _ ⬝ᵥ x), dotProduct_comm x v]

lemma bil_sub (s : Finset ι) (ψ : ι → Fin m → ℝ) (μ : ℝ) (x y v : Fin m → ℝ) :
    bil s ψ μ (x - y) v = bil s ψ μ x v - bil s ψ μ y v := by
  unfold bil
  simp only [dotProduct_sub, sub_dotProduct, sub_mul, Finset.sum_sub_distrib, mul_sub]
  ring

lemma bil_add (s : Finset ι) (ψ : ι → Fin m → ℝ) (μ : ℝ) (x y v : Fin m → ℝ) :
    bil s ψ μ (x + y) v = bil s ψ μ x v + bil s ψ μ y v := by
  unfold bil
  simp only [dotProduct_add, add_dotProduct, add_mul, Finset.sum_add_distrib, mul_add]
  ring

lemma bil_smul (s : Finset ι) (ψ : ι → Fin m → ℝ) (μ c : ℝ) (x v : Fin m → ℝ) :
    bil s ψ μ (c • x) v = c * bil s ψ μ x v := by
  unfold bil
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, Finset.mul_sum, mul_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by ring
  · ring

lemma bil_self (s : Finset ι) (ψ : ι → Fin m → ℝ) (μ : ℝ) (x : Fin m → ℝ) :
    bil s ψ μ x x = ∑ i ∈ s, (ψ i ⬝ᵥ x) ^ 2 + μ * nrm x ^ 2 := by
  unfold bil
  rw [← dot_self_eq_nrm_sq]
  simp only [sq]

lemma bil_self_ge (s : Finset ι) (ψ : ι → Fin m → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (x : Fin m → ℝ) :
    μ * nrm x ^ 2 ≤ bil s ψ μ x x := by
  rw [bil_self]
  have : 0 ≤ ∑ i ∈ s, (ψ i ⬝ᵥ x) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- If `bil x v = 0` for all `v` (`μ > 0`) then `x = 0`. -/
lemma eq_zero_of_bil (s : Finset ι) (ψ : ι → Fin m → ℝ) {μ : ℝ} (hμ : 0 < μ) {x : Fin m → ℝ}
    (h : ∀ v, bil s ψ μ x v = 0) : x = 0 := by
  have h1 := bil_self_ge s ψ hμ.le x
  rw [h x] at h1
  have h2 : nrm x ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hμ hc]
  have h3 : nrm x = 0 := by nlinarith [nrm_nonneg x]
  funext a
  have h4 : x a ^ 2 ≤ nrm x ^ 2 := by
    rw [nrm_sq]
    exact Finset.single_le_sum (f := fun a => x a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)
  rw [h3] at h4
  have h5 : x a ^ 2 = 0 := le_antisymm (by simpa using h4) (sq_nonneg _)
  exact pow_eq_zero_iff two_ne_zero |>.1 h5

/-- Existence of weak solutions: `bil s ψ μ z v = g ⬝ᵥ v` for all `v`, when `μ > 0`. -/
lemma exists_solve (s : Finset ι) (ψ : ι → Fin m → ℝ) {μ : ℝ} (hμ : 0 < μ) (g : Fin m → ℝ) :
    ∃ z, ∀ v, bil s ψ μ z v = g ⬝ᵥ v := by
  set Mx : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun a b => ∑ i ∈ s, ψ i a * ψ i b + if a = b then μ else 0 with hMx
  have hmv : ∀ x : Fin m → ℝ, Mx.mulVec x = fun a => ∑ i ∈ s, ψ i a * (ψ i ⬝ᵥ x) + μ * x a := by
    intro x
    funext a
    simp only [hMx, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have key : ∀ x v : Fin m → ℝ, (Mx.mulVec x) ⬝ᵥ v = bil s ψ μ x v := by
    intro x v
    rw [hmv]
    unfold bil dotProduct
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      exact Finset.sum_congr rfl fun b _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hinj : Function.Injective Mx.mulVec := by
    intro x y hxy
    have hd : ∀ v, bil s ψ μ (x - y) v = 0 := by
      intro v
      rw [← key, Matrix.mulVec_sub, hxy, sub_self, zero_dotProduct]
    exact sub_eq_zero.1 (eq_zero_of_bil s ψ hμ hd)
  have hu : IsUnit Mx := Matrix.mulVec_injective_iff_isUnit.1 hinj
  obtain ⟨z, hz⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 hu) g
  exact ⟨z, fun v => by rw [← key, hz]⟩

lemma bil_erase {C : Finset ι} {j : ι} (hj : j ∈ C) (ψ : ι → Fin m → ℝ) (μ : ℝ)
    (x v : Fin m → ℝ) :
    bil (C.erase j) ψ μ x v = bil C ψ μ x v - (ψ j ⬝ᵥ x) * (ψ j ⬝ᵥ v) := by
  unfold bil
  rw [← Finset.add_sum_erase C (fun i => (ψ i ⬝ᵥ x) * (ψ i ⬝ᵥ v)) hj]
  ring

/-- The "self-influence" `s_j = ψ_j ⬝ f_j`, `B_j f_j = ψ_j`, lies in `[0, κ/μ]`. -/
lemma self_influence {C : Finset ι} {j : ι} (ψ : ι → Fin m → ℝ) {μ κ : ℝ} (hμ : 0 < μ)
    (hψ : nrm (ψ j) ^ 2 ≤ κ) {f : Fin m → ℝ}
    (hf : ∀ v, bil (C.erase j) ψ μ f v = ψ j ⬝ᵥ v) :
    0 ≤ ψ j ⬝ᵥ f ∧ ψ j ⬝ᵥ f ≤ κ / μ := by
  set s := ψ j ⬝ᵥ f with hs
  have h1 := bil_self_ge (C.erase j) ψ hμ.le f
  rw [hf f] at h1
  have hs0 : 0 ≤ s := le_trans (mul_nonneg hμ.le (sq_nonneg _)) h1
  refine ⟨hs0, ?_⟩
  have h2 : s ^ 2 ≤ κ * nrm f ^ 2 := by
    have := abs_dot_le_nrm (ψ j) f
    have h3 : s ^ 2 ≤ (nrm (ψ j) * nrm f) ^ 2 := by
      rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    calc s ^ 2 ≤ (nrm (ψ j) * nrm f) ^ 2 := h3
      _ = nrm (ψ j) ^ 2 * nrm f ^ 2 := by ring
      _ ≤ κ * nrm f ^ 2 := mul_le_mul_of_nonneg_right hψ (sq_nonneg _)
  rw [le_div_iff₀ hμ]
  by_cases h0 : s = 0
  · rw [h0]; have : 0 ≤ κ := le_trans (sq_nonneg _) hψ
    simpa using this
  · have hpos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h0)
    have hk : 0 ≤ κ := le_trans (sq_nonneg _) hψ
    have : s * (s * μ) ≤ s * κ := by nlinarith [mul_le_mul_of_nonneg_left h1 hk]
    exact le_of_mul_le_mul_left this hpos

/-- `∑_j (ψ_j ⬝ z)² ≤ |p|²/(4μ)` when `(∑ ψψᵀ + μ I) z = p`. -/
lemma sum_sq_le {C : Finset ι} (ψ : ι → Fin m → ℝ) {μ κ : ℝ} (hμ : 0 < μ) {p z : Fin m → ℝ}
    (hp : nrm p ^ 2 ≤ κ) (hz : ∀ v, bil C ψ μ z v = p ⬝ᵥ v) :
    ∑ j ∈ C, (ψ j ⬝ᵥ z) ^ 2 ≤ κ / (4 * μ) := by
  have h1 := hz z
  rw [bil_self] at h1
  have h2 : p ⬝ᵥ z ≤ nrm p * nrm z := dot_le_nrm p z
  have h3 : (nrm p) ^ 2 ≤ κ := hp
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * μ * nrm z - nrm p), nrm_nonneg p, nrm_nonneg z]

lemma abs_sum_le_sqrt {C : Finset ι} (u : ι → ℝ) {T : ℝ} (h : ∑ j ∈ C, u j ^ 2 ≤ T) :
    ∑ j ∈ C, |u j| ≤ Real.sqrt (C.card * T) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℝ)) (fun j => |u j|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h1
  have h2 : (∑ j ∈ C, |u j|) ^ 2 ≤ C.card * T :=
    h1.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

/-- Decomposition replacing Sherman-Morrison: `ψ_j ⬝ D_j = (a u_j + a' u'_j)(1 + s_j)`. -/
lemma resolvent_decomp {C : Finset ι} {j : ι} (hj : j ∈ C) (ψ : ι → Fin m → ℝ) {μ : ℝ}
    (hμ : 0 < μ) {p p' z z' f D : Fin m → ℝ} {a a' : ℝ}
    (hz : ∀ v, bil C ψ μ z v = p ⬝ᵥ v) (hz' : ∀ v, bil C ψ μ z' v = p' ⬝ᵥ v)
    (hf : ∀ v, bil (C.erase j) ψ μ f v = ψ j ⬝ᵥ v)
    (hD : ∀ v, bil (C.erase j) ψ μ D v = a * (p ⬝ᵥ v) + a' * (p' ⬝ᵥ v)) :
    ψ j ⬝ᵥ D = (a * (ψ j ⬝ᵥ z) + a' * (ψ j ⬝ᵥ z')) * (1 + ψ j ⬝ᵥ f) := by
  set c := a * (ψ j ⬝ᵥ z) + a' * (ψ j ⬝ᵥ z') with hc
  have hE : ∀ v, bil (C.erase j) ψ μ (D - a • z - a' • z' - c • f) v = 0 := by
    intro v
    rw [bil_sub, bil_sub, bil_sub, bil_smul, bil_smul, bil_smul, hD v, hf v,
      bil_erase hj, bil_erase hj, hz v, hz' v]
    rw [hc]; ring
  have h0 := eq_zero_of_bil _ ψ hμ hE
  have h1 : ψ j ⬝ᵥ (D - a • z - a' • z' - c • f) = 0 := by rw [h0]; simp
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
  rw [hc] at h1 ⊢
  linarith

/-- **Core of the Cauchy-Schwarz stability bound.** For every `j ∈ C`, `D_j` solves the weak
equation of `B_j = ∑_{i ∈ C \ {j}} ψ_iψ_iᵀ + μ I` with right-hand side `a_j p + a'_j p'`
(`|a_j|, |a'_j| ≤ A`, `|p|², |p'|² ≤ κ`). Then
`∑_{j∈C} |ψ_j ⬝ D_j| ≤ (1 + κ/μ) · A · 2 √(|C| κ/(4μ))`. -/
theorem sum_abs_le {C : Finset ι} (ψ : ι → Fin m → ℝ) {μ κ A : ℝ} (hμ : 0 < μ)
    (hψ : ∀ i, nrm (ψ i) ^ 2 ≤ κ) (hA : 0 ≤ A) {p p' : Fin m → ℝ} (hp : nrm p ^ 2 ≤ κ)
    (hp' : nrm p' ^ 2 ≤ κ) (D : ι → Fin m → ℝ) (a a' : ι → ℝ) (ha : ∀ j ∈ C, |a j| ≤ A)
    (ha' : ∀ j ∈ C, |a' j| ≤ A)
    (hD : ∀ j ∈ C, ∀ v, bil (C.erase j) ψ μ (D j) v = a j * (p ⬝ᵥ v) + a' j * (p' ⬝ᵥ v)) :
    ∑ j ∈ C, |ψ j ⬝ᵥ D j| ≤ (1 + κ / μ) * A * (2 * Real.sqrt (C.card * (κ / (4 * μ)))) := by
  have hκ : 0 ≤ κ := le_trans (sq_nonneg _) hp
  obtain ⟨z, hz⟩ := exists_solve C ψ hμ p
  obtain ⟨z', hz'⟩ := exists_solve C ψ hμ p'
  have hu := abs_sum_le_sqrt (C := C) (fun j => ψ j ⬝ᵥ z) (sum_sq_le ψ hμ hp hz)
  have hu' := abs_sum_le_sqrt (C := C) (fun j => ψ j ⬝ᵥ z') (sum_sq_le ψ hμ hp' hz')
  have hterm : ∀ j ∈ C, |ψ j ⬝ᵥ D j| ≤
      (1 + κ / μ) * A * (|ψ j ⬝ᵥ z| + |ψ j ⬝ᵥ z'|) := by
    intro j hj
    obtain ⟨f, hf⟩ := exists_solve (C.erase j) ψ hμ (ψ j)
    obtain ⟨h0, h1⟩ := self_influence (C := C) ψ hμ (hψ j) hf
    rw [resolvent_decomp hj ψ hμ hz hz' hf (hD j hj)]
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + ψ j ⬝ᵥ f)]
    have h2 : |a j * (ψ j ⬝ᵥ z) + a' j * (ψ j ⬝ᵥ z')| ≤ A * (|ψ j ⬝ᵥ z| + |ψ j ⬝ᵥ z'|) := by
      calc _ ≤ |a j * (ψ j ⬝ᵥ z)| + |a' j * (ψ j ⬝ᵥ z')| := abs_add_le _ _
        _ = |a j| * |ψ j ⬝ᵥ z| + |a' j| * |ψ j ⬝ᵥ z'| := by rw [abs_mul, abs_mul]
        _ ≤ A * |ψ j ⬝ᵥ z| + A * |ψ j ⬝ᵥ z'| :=
            add_le_add (mul_le_mul_of_nonneg_right (ha j hj) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (ha' j hj) (abs_nonneg _))
        _ = _ := by ring
    have h3 : 1 + ψ j ⬝ᵥ f ≤ 1 + κ / μ := by linarith
    calc |a j * (ψ j ⬝ᵥ z) + a' j * (ψ j ⬝ᵥ z')| * (1 + ψ j ⬝ᵥ f)
        ≤ (A * (|ψ j ⬝ᵥ z| + |ψ j ⬝ᵥ z'|)) * (1 + κ / μ) :=
          mul_le_mul h2 h3 (by linarith) (mul_nonneg hA (by positivity))
      _ = _ := by ring
  calc ∑ j ∈ C, |ψ j ⬝ᵥ D j| ≤ ∑ j ∈ C, (1 + κ / μ) * A * (|ψ j ⬝ᵥ z| + |ψ j ⬝ᵥ z'|) :=
        Finset.sum_le_sum hterm
    _ = (1 + κ / μ) * A * (∑ j ∈ C, |ψ j ⬝ᵥ z| + ∑ j ∈ C, |ψ j ⬝ᵥ z'|) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (1 + κ / μ) * A * (2 * Real.sqrt (C.card * (κ / (4 * μ)))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hA)
        linarith

end Core

/-! ### Application to the leave-one-out fits -/

section Apply

variable {𝒳 : Type*} {m : ℕ}

/-- Normal equations of the fit on `T` minus point `j`, written as a sum over all `N + 1` points
with the `j`-th term removed. -/
lemma normalEq_expand {φ : 𝒳 → Fin m → ℝ} {lam c₀ : ℝ} {N : ℕ} (T : Fin (N + 1) → 𝒳 × ℝ)
    (j : Fin (N + 1)) {w : Fin m → ℝ}
    (hw : NormalEq φ lam c₀ (fun l : Fin N => T (j.succAbove l)) w) (v : Fin m → ℝ) :
    ∑ i, ((φ (T i).1 ⬝ᵥ w) - ((T i).2 - c₀)) * (φ (T i).1 ⬝ᵥ v) -
      ((φ (T j).1 ⬝ᵥ w) - ((T j).2 - c₀)) * (φ (T j).1 ⬝ᵥ v) + (N : ℝ) * lam * (w ⬝ᵥ v) = 0 := by
  have h := hw v
  have := Fin.sum_univ_succAbove
    (fun i => ((φ (T i).1 ⬝ᵥ w) - ((T i).2 - c₀)) * (φ (T i).1 ⬝ᵥ v)) j
  beta_reduce at this
  linarith

/-- The weak equation of the difference of the two leave-`j`-out fits. -/
lemma diff_weak {φ : 𝒳 → Fin m → ℝ} {lam c₀ : ℝ} {N : ℕ} (s s' : Fin (N + 1) → 𝒳 × ℝ)
    {k j : Fin (N + 1)} (hk : ∀ i, i ≠ k → s i = s' i) (hjk : j ≠ k) {w w' : Fin m → ℝ}
    (hw : NormalEq φ lam c₀ (fun l : Fin N => s (j.succAbove l)) w)
    (hw' : NormalEq φ lam c₀ (fun l : Fin N => s' (j.succAbove l)) w') (v : Fin m → ℝ) :
    bil ((Finset.univ.erase k).erase j) (fun i => φ (s i).1) ((N : ℝ) * lam) (w - w') v =
      (-((φ (s k).1 ⬝ᵥ w) - ((s k).2 - c₀))) * (φ (s k).1 ⬝ᵥ v) +
      ((φ (s' k).1 ⬝ᵥ w') - ((s' k).2 - c₀)) * (φ (s' k).1 ⬝ᵥ v) := by
  have e1 := normalEq_expand s j hw v
  have e2 := normalEq_expand s' j hw' v
  have hj : j ∈ Finset.univ.erase k := Finset.mem_erase.2 ⟨hjk, Finset.mem_univ _⟩
  rw [bil_erase hj]
  unfold bil
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at e1 e2
  have hsum : ∑ i ∈ Finset.univ.erase k,
      (((φ (s i).1 ⬝ᵥ w) - ((s i).2 - c₀)) * (φ (s i).1 ⬝ᵥ v) -
        ((φ (s' i).1 ⬝ᵥ w') - ((s' i).2 - c₀)) * (φ (s' i).1 ⬝ᵥ v)) =
      ∑ i ∈ Finset.univ.erase k, (φ (s i).1 ⬝ᵥ (w - w')) * (φ (s i).1 ⬝ᵥ v) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hk i (Finset.ne_of_mem_erase hi), dotProduct_sub]; ring
  have hsum2 := Finset.sum_sub_distrib (s := Finset.univ.erase k)
    (f := fun i => ((φ (s i).1 ⬝ᵥ w) - ((s i).2 - c₀)) * (φ (s i).1 ⬝ᵥ v))
    (g := fun i => ((φ (s' i).1 ⬝ᵥ w') - ((s' i).2 - c₀)) * (φ (s' i).1 ⬝ᵥ v))
  have hjeq : ((φ (s j).1 ⬝ᵥ w) - ((s j).2 - c₀)) * (φ (s j).1 ⬝ᵥ v) -
      ((φ (s' j).1 ⬝ᵥ w') - ((s' j).2 - c₀)) * (φ (s' j).1 ⬝ᵥ v) =
      (φ (s j).1 ⬝ᵥ (w - w')) * (φ (s j).1 ⬝ᵥ v) := by
    rw [← hk j hjk, dotProduct_sub]; ring
  rw [sub_dotProduct] at *
  simp only [dotProduct_sub] at *
  linarith

/-- **Sum of the leave-one-out prediction changes.** Replacing point `k` of `N + 1` changes the
`N` leave-`j`-out predictions at `x_j` (`j ≠ k`) by a total of at most
`(1 + κ/(Nλ)) (F + b) √(κ/λ)`. -/
theorem sum_fit_diff_le {φ : 𝒳 → Fin m → ℝ} {lam c₀ b κ F : ℝ} {N : ℕ} (hN : 0 < N)
    (hlam : 0 < lam) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hF : 0 ≤ F)
    (hFκ : κ * (b ^ 2 / (4 * lam)) ≤ F ^ 2) (hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ)
    (W : (Fin N → 𝒳 × ℝ) → Fin m → ℝ)
    (hW : ∀ T, (∀ j, |(T j).2 - c₀| ≤ b) → NormalEq φ lam c₀ T (W T))
    {s s' : Fin (N + 1) → 𝒳 × ℝ} (hs : ∀ i, |(s i).2 - c₀| ≤ b) (hs' : ∀ i, |(s' i).2 - c₀| ≤ b)
    {k : Fin (N + 1)} (hk : ∀ i, i ≠ k → s i = s' i) :
    ∑ i ∈ Finset.univ.erase k,
        |φ (s i).1 ⬝ᵥ W (fun l => s (i.succAbove l)) - φ (s i).1 ⬝ᵥ W (fun l => s' (i.succAbove l))| ≤
      (1 + κ / ((N : ℝ) * lam)) * (F + b) * Real.sqrt (κ / lam) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hμ : 0 < (N : ℝ) * lam := by positivity
  set C : Finset (Fin (N + 1)) := Finset.univ.erase k with hC
  have hcard : (C.card : ℝ) = N := by
    rw [hC, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    simp
  set r : Fin (N + 1) → ℝ := fun j =>
    (φ (s k).1 ⬝ᵥ W (fun l => s (j.succAbove l))) - ((s k).2 - c₀) with hr
  set r' : Fin (N + 1) → ℝ := fun j =>
    (φ (s' k).1 ⬝ᵥ W (fun l => s' (j.succAbove l))) - ((s' k).2 - c₀) with hr'
  have hr_le : ∀ j, |r j| ≤ F + b := by
    intro j
    have h1 := ridge_pred_abs_le hN hlam hF hFκ hφ
      (hW (fun l => s (j.succAbove l)) (fun l => hs _)) (fun l => hs _) (s k).1
    calc |r j| ≤ |φ (s k).1 ⬝ᵥ W (fun l => s (j.succAbove l))| + |(s k).2 - c₀| := abs_sub _ _
      _ ≤ F + b := add_le_add h1 (hs k)
  have hr'_le : ∀ j, |r' j| ≤ F + b := by
    intro j
    have h1 := ridge_pred_abs_le hN hlam hF hFκ hφ
      (hW (fun l => s' (j.succAbove l)) (fun l => hs' _)) (fun l => hs' _) (s' k).1
    calc |r' j| ≤ |φ (s' k).1 ⬝ᵥ W (fun l => s' (j.succAbove l))| + |(s' k).2 - c₀| := abs_sub _ _
      _ ≤ F + b := add_le_add h1 (hs' k)
  have hmain := sum_abs_le (C := C) (fun i => φ (s i).1) (μ := (N : ℝ) * lam) (κ := κ)
    (A := F + b) hμ (fun i => hφ _) (by linarith) (p := φ (s k).1) (p' := φ (s' k).1) (hφ _) (hφ _)
    (fun j => W (fun l => s (j.succAbove l)) - W (fun l => s' (j.succAbove l)))
    (fun j => -r j) r' (fun j _ => by simpa using hr_le j) (fun j _ => hr'_le j)
    (fun j hj v => by
      exact diff_weak s s' hk (Finset.ne_of_mem_erase hj)
        (hW _ (fun l => hs _)) (hW _ (fun l => hs' _)) v)
  have hdot : ∀ i, φ (s i).1 ⬝ᵥ (W (fun l => s (i.succAbove l)) - W (fun l => s' (i.succAbove l))) =
      φ (s i).1 ⬝ᵥ W (fun l => s (i.succAbove l)) - φ (s i).1 ⬝ᵥ W (fun l => s' (i.succAbove l)) :=
    fun i => dotProduct_sub _ _ _
  simp only [hdot] at hmain
  refine hmain.trans (le_of_eq ?_)
  have hq : 2 * Real.sqrt ((C.card : ℝ) * (κ / (4 * ((N : ℝ) * lam)))) = Real.sqrt (κ / lam) := by
    have h4 : (C.card : ℝ) * (κ / (4 * ((N : ℝ) * lam))) = (κ / lam) / 4 := by
      rw [hcard]; field_simp
    rw [h4, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  rw [hq]

/-- **Bounded differences of the LOO risk, Cauchy-Schwarz form (Result L2 (i)).** Replacing one of
the `N + 1` points changes the LOO risk of the ridge learner by at most
`((M+b)² + 2(M+b) (1 + κ/(Nλ)) (F+b) √(κ/λ)) / (N+1)`. (This is half of the `Q_cs` of
`PROOF.md`, which carries `2(F+b)`; see `loo_bdd_diff_cs_Qcs`.) -/
theorem loo_bdd_diff_cs {φ : 𝒳 → Fin m → ℝ} {lam c₀ b κ F M : ℝ} {N : ℕ} (hN : 0 < N)
    (hlam : 0 < lam) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hF : 0 ≤ F) (hM0 : 0 ≤ M)
    (hFκ : κ * (b ^ 2 / (4 * lam)) ≤ F ^ 2) (hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ)
    (W : (Fin N → 𝒳 × ℝ) → Fin m → ℝ)
    (hW : ∀ T, (∀ j, |(T j).2 - c₀| ≤ b) → NormalEq φ lam c₀ T (W T))
    {τ : ℝ → ℝ} (hτl : ∀ a a', |τ a - τ a'| ≤ |a - a'|) (hτM : ∀ a, |a| ≤ F → |τ a| ≤ M)
    {s s' : Fin (N + 1) → 𝒳 × ℝ} (hs : ∀ i, |(s i).2 - c₀| ≤ b) (hs' : ∀ i, |(s' i).2 - c₀| ≤ b)
    {k : Fin (N + 1)} (hk : ∀ i, i ≠ k → s i = s' i) :
    |looRisk (fun T => ridgePred φ c₀ τ (W T)) s - looRisk (fun T => ridgePred φ c₀ τ (W T)) s'| ≤
      ((M + b) ^ 2 + 2 * (M + b) * ((1 + κ / ((N : ℝ) * lam)) * (F + b) * Real.sqrt (κ / lam))) /
        ((N : ℝ) + 1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set A : (Fin N → 𝒳 × ℝ) → 𝒳 → ℝ := fun T => ridgePred φ c₀ τ (W T) with hA
  have hpredF : ∀ (T : Fin N → 𝒳 × ℝ), (∀ j, |(T j).2 - c₀| ≤ b) → ∀ x, |φ x ⬝ᵥ W T| ≤ F :=
    fun T hT x => ridge_pred_abs_le hN hlam hF hFκ hφ (hW T hT) hT x
  have hterm_bd : ∀ i, 0 ≤ looTerm A s i ∧ looTerm A s i ≤ (M + b) ^ 2 := by
    intro i
    refine ⟨sq_nonneg _, ?_⟩
    exact loss_bound hb hM0 (hτM _ (hpredF _ (fun j => hs _) _)) (hs i)
  have hterm_bd' : ∀ i, 0 ≤ looTerm A s' i ∧ looTerm A s' i ≤ (M + b) ^ 2 := by
    intro i
    refine ⟨sq_nonneg _, ?_⟩
    exact loss_bound hb hM0 (hτM _ (hpredF _ (fun j => hs' _) _)) (hs' i)
  have hdk : |looTerm A s k - looTerm A s' k| ≤ (M + b) ^ 2 := by
    have h1 := hterm_bd k
    have h2 := hterm_bd' k
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hdi : ∀ i, i ≠ k → |looTerm A s i - looTerm A s' i| ≤ 2 * (M + b) *
      |φ (s i).1 ⬝ᵥ W (fun l => s (i.succAbove l)) - φ (s i).1 ⬝ᵥ W (fun l => s' (i.succAbove l))| := by
    intro i hi
    have hsi : s i = s' i := hk i hi
    have hl := loss_lip (τ := τ) (c₀ := c₀) (b := b) (M := M) (y := (s i).2)
      (a := φ (s i).1 ⬝ᵥ W (fun j => s (i.succAbove j)))
      (a' := φ (s i).1 ⬝ᵥ W (fun j => s' (i.succAbove j))) hb hM0 hτl
      (hτM _ (hpredF (fun j => s (i.succAbove j)) (fun j => hs _) (s i).1))
      (hτM _ (hpredF (fun j => s' (i.succAbove j)) (fun j => hs' _) (s i).1)) (hs i)
    have : looTerm A s i - looTerm A s' i =
        ((s i).2 - (c₀ + τ (φ (s i).1 ⬝ᵥ W (fun j => s (i.succAbove j))))) ^ 2 -
        ((s i).2 - (c₀ + τ (φ (s i).1 ⬝ᵥ W (fun j => s' (i.succAbove j))))) ^ 2 := by
      simp only [looTerm, hA, ridgePred, ← hsi]
    rw [this]; exact hl
  have hS := sum_fit_diff_le hN hlam hκ hb hF hFκ hφ W hW hs hs' hk
  have hsum : |∑ i, looTerm A s i - ∑ i, looTerm A s' i| ≤
      (M + b) ^ 2 + 2 * (M + b) * ((1 + κ / ((N : ℝ) * lam)) * (F + b) * Real.sqrt (κ / lam)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    calc |looTerm A s k - looTerm A s' k +
          ∑ i ∈ Finset.univ.erase k, (looTerm A s i - looTerm A s' i)|
        ≤ |looTerm A s k - looTerm A s' k| +
          |∑ i ∈ Finset.univ.erase k, (looTerm A s i - looTerm A s' i)| := abs_add_le _ _
      _ ≤ (M + b) ^ 2 + ∑ i ∈ Finset.univ.erase k, |looTerm A s i - looTerm A s' i| :=
          add_le_add hdk (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (M + b) ^ 2 + ∑ i ∈ Finset.univ.erase k, 2 * (M + b) *
          |φ (s i).1 ⬝ᵥ W (fun l => s (i.succAbove l)) -
            φ (s i).1 ⬝ᵥ W (fun l => s' (i.succAbove l))| :=
          add_le_add le_rfl (Finset.sum_le_sum fun i hi => hdi i (Finset.ne_of_mem_erase hi))
      _ = (M + b) ^ 2 + 2 * (M + b) * ∑ i ∈ Finset.univ.erase k,
          |φ (s i).1 ⬝ᵥ W (fun l => s (i.succAbove l)) -
            φ (s i).1 ⬝ᵥ W (fun l => s' (i.succAbove l))| := by rw [← Finset.mul_sum]
      _ ≤ _ := by
          have h2M : 0 ≤ 2 * (M + b) := by linarith
          have := mul_le_mul_of_nonneg_left hS h2M
          linarith
  unfold looRisk
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1))]
  calc 1 / ((N : ℝ) + 1) * |∑ i, looTerm A s i - ∑ i, looTerm A s' i|
      ≤ 1 / ((N : ℝ) + 1) * ((M + b) ^ 2 + 2 * (M + b) *
          ((1 + κ / ((N : ℝ) * lam)) * (F + b) * Real.sqrt (κ / lam))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- The `Q_cs` of `PROOF.md` L2 (i), `σ_g (1 + κ/(Nλ)) 2(F+b) √(κ/λ)`, `σ_g = 2(M+b)`, is at least the
constant proved in `loo_bdd_diff_cs` (twice it), so the bound of `PROOF.md` follows. -/
theorem loo_bdd_diff_cs_Qcs {φ : 𝒳 → Fin m → ℝ} {lam c₀ b κ F M : ℝ} {N : ℕ} (hN : 0 < N)
    (hlam : 0 < lam) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hF : 0 ≤ F) (hM0 : 0 ≤ M)
    (hFκ : κ * (b ^ 2 / (4 * lam)) ≤ F ^ 2) (hφ : ∀ x, nrm (φ x) ^ 2 ≤ κ)
    (W : (Fin N → 𝒳 × ℝ) → Fin m → ℝ)
    (hW : ∀ T, (∀ j, |(T j).2 - c₀| ≤ b) → NormalEq φ lam c₀ T (W T))
    {τ : ℝ → ℝ} (hτl : ∀ a a', |τ a - τ a'| ≤ |a - a'|) (hτM : ∀ a, |a| ≤ F → |τ a| ≤ M)
    {s s' : Fin (N + 1) → 𝒳 × ℝ} (hs : ∀ i, |(s i).2 - c₀| ≤ b) (hs' : ∀ i, |(s' i).2 - c₀| ≤ b)
    {k : Fin (N + 1)} (hk : ∀ i, i ≠ k → s i = s' i) :
    |looRisk (fun T => ridgePred φ c₀ τ (W T)) s - looRisk (fun T => ridgePred φ c₀ τ (W T)) s'| ≤
      ((M + b) ^ 2 + 2 * (M + b) * ((1 + κ / ((N : ℝ) * lam)) * (2 * (F + b)) *
        Real.sqrt (κ / lam))) / ((N : ℝ) + 1) := by
  refine (loo_bdd_diff_cs hN hlam hκ hb hF hM0 hFκ hφ W hW hτl hτM hs hs' hk).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h0 : 0 ≤ 2 * (M + b) * ((1 + κ / ((N : ℝ) * lam)) * (F + b) * Real.sqrt (κ / lam)) := by
    have : 0 ≤ κ / ((N : ℝ) * lam) := by positivity
    positivity
  nlinarith [h0]

end Apply

/-! ### The finite-sample interval with the Cauchy-Schwarz stability term -/

namespace RidgeSetup

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m N : ℕ} (R : RidgeSetup 𝒳 m N)

/-- The constant proved here: `2(M+b) (1 + κ/(Nλ)) (F+b) √(κ/λ)`. -/
noncomputable def QcsSharp : ℝ :=
  2 * (R.M + R.b) * ((1 + R.κ / ((N : ℝ) * R.lam)) * (R.F + R.b) * Real.sqrt (R.κ / R.lam))

/-- The `Q_cs` of `PROOF.md` L2 (i): `σ_g (1 + κ/(Nλ)) 2(F+b) √(κ/λ)`, `σ_g = 2(M+b)`. -/
noncomputable def Qcs : ℝ :=
  2 * (R.M + R.b) * ((1 + R.κ / ((N : ℝ) * R.lam)) * (2 * (R.F + R.b)) * Real.sqrt (R.κ / R.lam))

lemma QcsSharp_nonneg : 0 ≤ R.QcsSharp := by
  have := R.hb; have := R.hM; have := R.hF; have := R.hκ; have := R.hlam; have := R.hN
  have : (0 : ℝ) < N := by exact_mod_cast R.hN
  unfold QcsSharp; positivity

lemma Qcs_nonneg : 0 ≤ R.Qcs := by
  have := R.hb; have := R.hM; have := R.hF; have := R.hκ; have := R.hlam
  have : (0 : ℝ) < N := by exact_mod_cast R.hN
  unfold Qcs; positivity

lemma QcsSharp_le_Qcs : R.QcsSharp ≤ R.Qcs := by
  have h0 := R.QcsSharp_nonneg
  have : R.Qcs = 2 * R.QcsSharp := by unfold Qcs QcsSharp; ring
  linarith

lemma looF_bdd_diff_csSharp (S S' : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b))
    (k : Fin (N + 1)) (hk : ∀ i, i ≠ k → S i = S' i) :
    |R.looF S - R.looF S'| ≤ (R.B + R.QcsSharp) / ((N : ℝ) + 1) := by
  have := loo_bdd_diff_cs (φ := R.φ) (lam := R.lam) (c₀ := R.c₀) (b := R.b) (κ := R.κ)
    (F := R.F) (M := R.M) R.hN R.hlam R.hκ R.hb.le R.hF R.hM R.hFκ R.hφ R.W R.hW R.hτl R.hτM
    (s := fun i => toPair (S i)) (s' := fun i => toPair (S' i))
    (fun i => toPair_label_le (S i)) (fun i => toPair_label_le (S' i)) (k := k)
    (fun i hi => by simp only [hk i hi])
  exact this

lemma looF_bdd_diff_cs (S S' : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b))
    (k : Fin (N + 1)) (hk : ∀ i, i ≠ k → S i = S' i) :
    |R.looF S - R.looF S'| ≤ (R.B + R.Qcs) / ((N : ℝ) + 1) :=
  (R.looF_bdd_diff_csSharp S S' k hk).trans
    (div_le_div_of_nonneg_right (by linarith [R.QcsSharp_le_Qcs]) (by positivity))

/-- Generic McDiarmid interval for the LOO risk, for any admissible bounded-difference constant
`Q'` (`|looF S - looF S'| ≤ (B + Q')/(N+1)` when `S, S'` differ in one point). -/
theorem loo_risk_ci_gen (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] {Q' t : ℝ} (hQ : 0 ≤ Q')
    (hbd : ∀ (S S' : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) (k : Fin (N + 1)),
      (∀ i, i ≠ k → S i = S' i) → |R.looF S - R.looF S'| ≤ (R.B + Q') / ((N : ℝ) + 1))
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin (N + 1) => P)
        {S | t ≤ |R.looF S - ∫ T, R.fitRisk P T ∂(Measure.pi fun _ : Fin N => P)|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * ((N : ℝ) + 1) * t ^ 2 / (R.B + Q') ^ 2)) := by
  rw [← R.loo_expectation_eq_risk P]
  have hc : 0 ≤ (R.B + Q') / ((N : ℝ) + 1) :=
    div_nonneg (add_nonneg R.B_pos.le hQ) (by positivity)
  have h := mcdiarmid_two_sided P R.looF R.looF_measurable (fun S => R.looF_bound S) hc
    (fun S S' k hk => hbd S S' k hk) ht
  have e : -2 * t ^ 2 / ((N + 1 : ℕ) * ((R.B + Q') / ((N : ℝ) + 1)) ^ 2) =
      -2 * ((N : ℝ) + 1) * t ^ 2 / (R.B + Q') ^ 2 := by
    push_cast
    have : ((N : ℝ) + 1) ≠ 0 := by positivity
    rw [div_pow, mul_div_assoc', div_div_eq_mul_div]
    field_simp
  rw [e] at h
  exact h

/-- `δ`-form of `loo_risk_ci_gen`. -/
theorem loo_risk_ci_delta_gen (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] {Q' : ℝ} (hQ : 0 ≤ Q')
    (hbd : ∀ (S S' : Fin (N + 1) → 𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)) (k : Fin (N + 1)),
      (∀ i, i ≠ k → S i = S' i) → |R.looF S - R.looF S'| ≤ (R.B + Q') / ((N : ℝ) + 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Measure.pi fun _ : Fin (N + 1) => P)
        {S | (R.B + Q') * Real.sqrt (Real.log (2 / δ) / (2 * ((N : ℝ) + 1))) ≤
          |R.looF S - ∫ T, R.fitRisk P T ∂(Measure.pi fun _ : Fin N => P)|} ≤
      ENNReal.ofReal δ := by
  set t := (R.B + Q') * Real.sqrt (Real.log (2 / δ) / (2 * ((N : ℝ) + 1))) with ht
  have hBQ : 0 < R.B + Q' := add_pos_of_pos_of_nonneg R.B_pos hQ
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have h := R.loo_risk_ci_gen P hQ hbd ht0
  refine h.trans (le_of_eq ?_)
  congr 1
  have hsq : t ^ 2 = (R.B + Q') ^ 2 * (Real.log (2 / δ) / (2 * ((N : ℝ) + 1))) := by
    rw [ht, mul_pow, Real.sq_sqrt (by positivity)]
  have hexp : -2 * ((N : ℝ) + 1) * t ^ 2 / (R.B + Q') ^ 2 = -Real.log (2 / δ) := by
    rw [hsq]
    have : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hexp, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

/-- **Interval with the `Q_cs` of `PROOF.md` L2 (i).** With probability at least `1 - δ`,
`|LOO - E R(fhat_N)| ≤ (B + Q_cs) √(log(2/δ)/(2(N+1)))`. -/
theorem loo_risk_ci_delta_cs (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Measure.pi fun _ : Fin (N + 1) => P)
        {S | (R.B + R.Qcs) * Real.sqrt (Real.log (2 / δ) / (2 * ((N : ℝ) + 1))) ≤
          |R.looF S - ∫ T, R.fitRisk P T ∂(Measure.pi fun _ : Fin N => P)|} ≤
      ENNReal.ofReal δ :=
  R.loo_risk_ci_delta_gen P R.Qcs_nonneg (fun S S' k hk => R.looF_bdd_diff_cs S S' k hk) hδ0 hδ1

/-- Same with the constant actually proved (`Q_cs / 2`). -/
theorem loo_risk_ci_delta_csSharp (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Measure.pi fun _ : Fin (N + 1) => P)
        {S | (R.B + R.QcsSharp) * Real.sqrt (Real.log (2 / δ) / (2 * ((N : ℝ) + 1))) ≤
          |R.looF S - ∫ T, R.fitRisk P T ∂(Measure.pi fun _ : Fin N => P)|} ≤
      ENNReal.ofReal δ :=
  R.loo_risk_ci_delta_gen P R.QcsSharp_nonneg
    (fun S S' k hk => R.looF_bdd_diff_csSharp S S' k hk) hδ0 hδ1

/-- With the smaller of the two stability terms `Q` (L1) and `Q_cs` (`min (Q) (Q_cs)`). -/
theorem loo_risk_ci_delta_min (P : Measure (𝒳 × Set.Icc (R.c₀ - R.b) (R.c₀ + R.b)))
    [IsProbabilityMeasure P] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Measure.pi fun _ : Fin (N + 1) => P)
        {S | (R.B + min R.Q R.Qcs) * Real.sqrt (Real.log (2 / δ) / (2 * ((N : ℝ) + 1))) ≤
          |R.looF S - ∫ T, R.fitRisk P T ∂(Measure.pi fun _ : Fin N => P)|} ≤
      ENNReal.ofReal δ :=
  R.loo_risk_ci_delta_gen P (le_min R.Q_nonneg R.Qcs_nonneg)
    (fun S S' k hk => by
      rcases min_choice R.Q R.Qcs with h | h
      · rw [h]; exact R.looF_bdd_diff S S' k hk
      · rw [h]; exact R.looF_bdd_diff_cs S S' k hk) hδ0 hδ1

end RidgeSetup

end LOORisk

end Formal.Stats.NoiseConfounding
