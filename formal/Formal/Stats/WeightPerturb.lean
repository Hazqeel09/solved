import Mathlib

/-!
# Compositional Weight-Perturbation Propagation, Schur Spectral Bounds, and Quantization

Formalizes perturbation certificates for layered affine-nonlinear maps and
weight-space transformations:
1. Schur / Hölder spectral-norm upper certificate `‖A x‖₂² ≤ ‖A‖₁ ‖A‖_∞ ‖x‖₂²`;
2. Single-layer affine + ReLU perturbation decomposition;
3. Depth-L compositional perturbation propagation and residual-block exponential ceiling;
4. Per-entry uniform quantization Frobenius/Schur error ceiling, and function-preserving
   Net2WiderNet widening by a surjective replication map;
5. Discrete argmax margin stability and a witness that the threshold `2 δ` cannot be lowered.
-/

open scoped BigOperators
open Finset

namespace Formal.Stats.WeightPerturb

/-- Euclidean squared norm of a finite-dimensional real vector `x : Fin n → ℝ`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, (x i) ^ 2

/-- Euclidean norm `‖x‖₂ = √(∑ i, (x i)²)` on `Fin n → ℝ`. -/
noncomputable def l2Norm {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (sqNorm x)

/-- Matrix-vector product `(A x)_i = ∑ j, A i j * x j`. -/
def matVec {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

/-- Induced `ℓ_∞` (maximum absolute row-sum) norm of `A`. -/
def matLInf {m n : ℕ} (A : Fin m → Fin n → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun i : Fin m => ∑ j : Fin n, |A i j|)

/-- Induced `ℓ₁` (maximum absolute column-sum) norm of `A`. -/
def matL1 {m n : ℕ} (A : Fin m → Fin n → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun j : Fin n => ∑ i : Fin m, |A i j|)

/-- Helper: every row sum is bounded by `matLInf A`, and `0 ≤ matLInf A`. -/
lemma row_sum_le_matLInf {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    0 ≤ matLInf A ∧ ∀ i : Fin m, ∑ j : Fin n, |A i j| ≤ matLInf A := by
  have hgen : ∀ (s : Finset (Fin m)) (f : Fin m → ℝ),
      0 ≤ s.fold max 0 f ∧ ∀ i ∈ s, f i ≤ s.fold max 0 f := by
    intro s f
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.fold_insert ha]
        refine ⟨le_trans ih.1 (le_max_right _ _), fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact le_max_left _ _
        · exact le_trans (ih.2 i his) (le_max_right _ _)
  unfold matLInf
  have h := hgen Finset.univ (fun i => ∑ j : Fin n, |A i j|)
  exact ⟨h.1, fun i => h.2 i (Finset.mem_univ i)⟩

/-- Helper: every column sum is bounded by `matL1 A`, and `0 ≤ matL1 A`. -/
lemma col_sum_le_matL1 {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    0 ≤ matL1 A ∧ ∀ j : Fin n, ∑ i : Fin m, |A i j| ≤ matL1 A := by
  have hgen : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ),
      0 ≤ s.fold max 0 f ∧ ∀ j ∈ s, f j ≤ s.fold max 0 f := by
    intro s f
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.fold_insert ha]
        refine ⟨le_trans ih.1 (le_max_right _ _), fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact le_max_left _ _
        · exact le_trans (ih.2 j hjs) (le_max_right _ _)
  unfold matL1
  have h := hgen Finset.univ (fun j => ∑ i : Fin m, |A i j|)
  exact ⟨h.1, fun j => h.2 j (Finset.mem_univ j)⟩

/-- **Theorem 1 (Schur-test spectral-norm certificate).**
For every real `m × n` matrix `A` and vector `x : Fin n → ℝ`,
`‖A x‖₂² ≤ ‖A‖₁ * ‖A‖_∞ * ‖x‖₂²`.
This gives a spectral-norm upper bound `‖A‖₂ ≤ √(‖A‖₁ ‖A‖_∞)` computable in exact rational
arithmetic over stored weights. -/
theorem schur_spectral_bound {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    sqNorm (matVec A x) ≤ matL1 A * matLInf A * sqNorm x := by
  have hR := row_sum_le_matLInf A
  have hC := col_sum_le_matL1 A
  have hrow : ∀ i : Fin m, (matVec A x i) ^ 2 ≤
      (∑ j : Fin n, |A i j|) * (∑ j : Fin n, |A i j| * (x j) ^ 2) := by
    intro i
    have habs : |matVec A x i| ≤ ∑ j : Fin n, |A i j| * |x j| := by
      unfold matVec
      calc
        |∑ j : Fin n, A i j * x j| ≤ ∑ j : Fin n, |A i j * x j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |A i j| * |x j| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
    have hsq1 : (matVec A x i) ^ 2 ≤ (∑ j : Fin n, |A i j| * |x j|) ^ 2 := by
      rw [← sq_abs (matVec A x i)]
      exact sq_le_sq' (by linarith [abs_nonneg (matVec A x i)]) habs
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun j => Real.sqrt |A i j|) (fun j => Real.sqrt |A i j| * |x j|)
    have hL : ∑ j : Fin n, Real.sqrt |A i j| * (Real.sqrt |A i j| * |x j|) =
        ∑ j : Fin n, |A i j| * |x j| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hR1 : ∑ j : Fin n, (Real.sqrt |A i j|) ^ 2 = ∑ j : Fin n, |A i j| :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (abs_nonneg _)
    have hR2 : ∑ j : Fin n, (Real.sqrt |A i j| * |x j|) ^ 2 =
        ∑ j : Fin n, |A i j| * (x j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [hL, hR1, hR2] at hcs
    exact le_trans hsq1 hcs
  calc
    sqNorm (matVec A x)
        = ∑ i : Fin m, (matVec A x i) ^ 2 := rfl
    _ ≤ ∑ i : Fin m, (∑ j : Fin n, |A i j|) * (∑ j : Fin n, |A i j| * (x j) ^ 2) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ ≤ ∑ i : Fin m, matLInf A * (∑ j : Fin n, |A i j| * (x j) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hR.2 i) ?_
        exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    _ = matLInf A * ∑ j : Fin n, (∑ i : Fin m, |A i j|) * (x j) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ ≤ matLInf A * ∑ j : Fin n, matL1 A * (x j) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hR.1
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hC.2 j) (sq_nonneg _)
    _ = matL1 A * matLInf A * sqNorm x := by
        rw [← Finset.mul_sum]; unfold sqNorm; ring

/-- Coordinatewise ReLU activation `max 0 z`. -/
def reluVec {m : ℕ} (z : Fin m → ℝ) : Fin m → ℝ := fun i => max 0 (z i)

/-- Helper: Euclidean triangle inequality on `Fin m → ℝ`. -/
lemma l2Norm_add_le {m : ℕ} (u v : Fin m → ℝ) :
    l2Norm (fun i => u i + v i) ≤ l2Norm u + l2Norm v := by
  unfold l2Norm sqNorm
  have hu : 0 ≤ ∑ i : Fin m, (u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hv : 0 ≤ ∑ i : Fin m, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) u v
  have hdot : ∑ i : Fin m, u i * v i ≤ Real.sqrt (∑ i : Fin m, (u i) ^ 2) *
      Real.sqrt (∑ i : Fin m, (v i) ^ 2) := by
    have hsq : (∑ i : Fin m, u i * v i) ^ 2 ≤
        (Real.sqrt (∑ i : Fin m, (u i) ^ 2) * Real.sqrt (∑ i : Fin m, (v i) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
      exact hcs
    have hnn : 0 ≤ Real.sqrt (∑ i : Fin m, (u i) ^ 2) * Real.sqrt (∑ i : Fin m, (v i) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hexp : ∑ i : Fin m, (u i + v i) ^ 2 =
      (∑ i : Fin m, (u i) ^ 2) + 2 * (∑ i : Fin m, u i * v i) + (∑ i : Fin m, (v i) ^ 2) := by
    have h1 : ∀ i : Fin m, (u i + v i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 :=
      fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq_le : ∑ i : Fin m, (u i + v i) ^ 2 ≤
      (Real.sqrt (∑ i : Fin m, (u i) ^ 2) + Real.sqrt (∑ i : Fin m, (v i) ^ 2)) ^ 2 := by
    have h1 : (Real.sqrt (∑ i : Fin m, (u i) ^ 2) + Real.sqrt (∑ i : Fin m, (v i) ^ 2)) ^ 2 =
        (∑ i : Fin m, (u i) ^ 2) +
        2 * (Real.sqrt (∑ i : Fin m, (u i) ^ 2) * Real.sqrt (∑ i : Fin m, (v i) ^ 2)) +
        (∑ i : Fin m, (v i) ^ 2) := by
      nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith
  have hsum_nn : 0 ≤ Real.sqrt (∑ i : Fin m, (u i) ^ 2) + Real.sqrt (∑ i : Fin m, (v i) ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hgoal := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq hsum_nn] at hgoal

/-- **Theorem 2 (Single-Layer Affine + ReLU Weight/Input Perturbation Bound).**
For any perturbed weights `(W', b')`, baseline weights `(W, b)`, and inputs `x', x`,
with spectral-norm upper bounds `‖W' v‖₂ ≤ L_W' ‖v‖₂` and `‖(W' - W) v‖₂ ≤ L_Δ ‖v‖₂`,
the ReLU layer output drift satisfies
`‖ReLU(W' x' + b') - ReLU(W x + b)‖₂ ≤ L_W' ‖x' - x‖₂ + L_Δ ‖x‖₂ + ‖b' - b‖₂`. -/
theorem relu_layer_error_bound {m n : ℕ}
    (W W' : Fin m → Fin n → ℝ) (b b' : Fin m → ℝ) (x x' : Fin n → ℝ)
    {L_W' L_Δ : ℝ} (hL1 : ∀ v, l2Norm (matVec W' v) ≤ L_W' * l2Norm v)
    (hL2 : ∀ v, l2Norm (matVec (fun i j => W' i j - W i j) v) ≤ L_Δ * l2Norm v) :
    l2Norm (fun i => reluVec (fun k => matVec W' x' k + b' k) i -
      reluVec (fun k => matVec W x k + b k) i) ≤
      L_W' * l2Norm (fun j => x' j - x j) + L_Δ * l2Norm x + l2Norm (fun i => b' i - b i) := by
  -- Step 1: ReLU is 1-Lipschitz coordinatewise, hence 1-Lipschitz in ℓ₂
  have hrelu_lip : ∀ a c : Fin m → ℝ,
      l2Norm (fun i => reluVec a i - reluVec c i) ≤ l2Norm (fun i => a i - c i) := by
    intro a c
    unfold l2Norm sqNorm reluVec
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have h1 : |max (0 : ℝ) (a i) - max 0 (c i)| ≤ |a i - c i| := by
      have hstep : ∀ u v : ℝ, max (0 : ℝ) u - max 0 v ≤ |u - v| := fun u v => by
        have huv : u ≤ v + |u - v| := by linarith [le_abs_self (u - v)]
        have hm : max (0 : ℝ) u ≤ max 0 v + |u - v| :=
          max_le (by linarith [le_max_left (0 : ℝ) v, abs_nonneg (u - v)])
            (by linarith [le_max_right (0 : ℝ) v])
        linarith
      rw [abs_le]
      refine ⟨?_, hstep (a i) (c i)⟩
      have := hstep (c i) (a i)
      rw [abs_sub_comm] at this
      linarith
    exact sq_le_sq.mpr h1
  -- Step 2: Algebraic split (W' x' + b') - (W x + b) = W'(x' - x) + (W' - W) x + (b' - b)
  let u1 : Fin m → ℝ := matVec W' (fun j => x' j - x j)
  let u2 : Fin m → ℝ := matVec (fun i j => W' i j - W i j) x
  let u3 : Fin m → ℝ := fun i => b' i - b i
  have hdecomp : (fun i => (matVec W' x' i + b' i) - (matVec W x i + b i)) =
      fun i => (u1 i + u2 i) + u3 i := by
    ext i
    dsimp [u1, u2, u3, matVec]
    have hsum : ∑ j : Fin n, W' i j * (x' j - x j) + ∑ j : Fin n, (W' i j - W i j) * x j =
        ∑ j : Fin n, W' i j * x' j - ∑ j : Fin n, W i j * x j := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have h1 := hrelu_lip (fun k => matVec W' x' k + b' k) (fun k => matVec W x k + b k)
  rw [hdecomp] at h1
  have htri1 := l2Norm_add_le (fun i => u1 i + u2 i) u3
  have htri2 := l2Norm_add_le u1 u2
  have hW1 := hL1 (fun j => x' j - x j)
  have hW2 := hL2 x
  linarith

/-- **Theorem 3 (Depth-L Compositional Perturbation Propagation & Residual Exponential Ceiling).**
Given a sequence of trajectory errors `e : ℕ → ℝ` (`e 0 = 0`, `e (k + 1) ≤ L k * e k + ε k`
with `L k ≥ 0`, `ε k ≥ 0`), the depth-`N` accumulated drift satisfies the telescoping sum
`e N ≤ ∑ l ∈ range N, ε l * ∏ j ∈ Ico (l + 1) N, L j`.
Moreover, for residual blocks `L j = 1 + α j` (`α j ≥ 0`), the amplification product obeys
`∏ j ∈ range N, (1 + α j) ≤ exp (∑ j ∈ range N, α j)`. -/
theorem deep_composition_error (N : ℕ) (L ε e α : ℕ → ℝ)
    (hL : ∀ k, 0 ≤ L k) (hα : ∀ k, 0 ≤ α k)
    (he0 : e 0 = 0) (hstep : ∀ k, e (k + 1) ≤ L k * e k + ε k) :
    (e N ≤ ∑ l ∈ Finset.range N, ε l * ∏ j ∈ Finset.Ico (l + 1) N, L j) ∧
      (∏ j ∈ Finset.range N, (1 + α j) ≤ Real.exp (∑ j ∈ Finset.range N, α j)) := by
  constructor
  · induction N with
    | zero => simp [he0]
    | succ m ih =>
        have h1 : e (m + 1) ≤
            L m * (∑ l ∈ Finset.range m, ε l * ∏ j ∈ Finset.Ico (l + 1) m, L j) + ε m := by
          have hm := mul_le_mul_of_nonneg_left ih (hL m)
          linarith [hstep m]
        have h2 : ∑ l ∈ Finset.range (m + 1), ε l * ∏ j ∈ Finset.Ico (l + 1) (m + 1), L j =
            L m * (∑ l ∈ Finset.range m, ε l * ∏ j ∈ Finset.Ico (l + 1) m, L j) + ε m := by
          rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlm : l + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hl)
          rw [Finset.prod_Ico_succ_top hlm]
          ring
        linarith
  · induction N with
    | zero => simp
    | succ m ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
        have h1 : 1 + α m ≤ Real.exp (α m) := by linarith [Real.add_one_le_exp (α m)]
        have hprod_nn : 0 ≤ ∏ j ∈ Finset.range m, (1 + α j) :=
          Finset.prod_nonneg fun j _ => by linarith [hα j]
        have h1_nn : 0 ≤ 1 + α m := by linarith [hα m]
        exact mul_le_mul ih h1 h1_nn (le_of_lt (Real.exp_pos _))

/-- **Theorem 4a (Uniform quantization error ceiling).**
If every entry of a perturbation matrix `ΔW : Fin m → Fin n → ℝ` obeys `|ΔW i j| ≤ Δ / 2`
(`Δ ≥ 0`; round-to-nearest on a uniform grid of step `Δ`), then its squared Frobenius norm
satisfies `∑ i, ∑ j, (ΔW i j)² ≤ m * n * Δ² / 4` and its Schur product satisfies
`matL1 ΔW * matLInf ΔW ≤ m * n * Δ² / 4`.  (Elementary: entrywise bound summed.) -/
theorem quantization_error_ceiling {m n : ℕ}
    (ΔW : Fin m → Fin n → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hquant : ∀ i j, |ΔW i j| ≤ Δ / 2) :
    (∑ i : Fin m, ∑ j : Fin n, (ΔW i j) ^ 2 ≤ (m : ℝ) * (n : ℝ) * Δ ^ 2 / 4) ∧
      (matL1 ΔW * matLInf ΔW ≤ (m : ℝ) * (n : ℝ) * Δ ^ 2 / 4) := by
  have h1 : ∑ i : Fin m, ∑ j : Fin n, (ΔW i j) ^ 2 ≤ (m : ℝ) * (n : ℝ) * Δ ^ 2 / 4 := by
    calc
      ∑ i : Fin m, ∑ j : Fin n, (ΔW i j) ^ 2
          ≤ ∑ _i : Fin m, ∑ _j : Fin n, (Δ / 2) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [← sq_abs (ΔW i j)]
              exact sq_le_sq' (by linarith [abs_nonneg (ΔW i j)]) (hquant i j)
      _ = (m : ℝ) * (n : ℝ) * Δ ^ 2 / 4 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
  have hLinf : matLInf ΔW ≤ (n : ℝ) * (Δ / 2) := by
    unfold matLInf
    rw [Finset.fold_max_le]
    refine ⟨by positivity, fun i _ => ?_⟩
    calc
      ∑ j : Fin n, |ΔW i j| ≤ ∑ _j : Fin n, (Δ / 2) :=
        Finset.sum_le_sum fun j _ => hquant i j
      _ = (n : ℝ) * (Δ / 2) := by simp
  have hL1 : matL1 ΔW ≤ (m : ℝ) * (Δ / 2) := by
    unfold matL1
    rw [Finset.fold_max_le]
    refine ⟨by positivity, fun j _ => ?_⟩
    calc
      ∑ i : Fin m, |ΔW i j| ≤ ∑ _i : Fin m, (Δ / 2) :=
        Finset.sum_le_sum fun i _ => hquant i j
      _ = (m : ℝ) * (Δ / 2) := by simp
  have h2 : matL1 ΔW * matLInf ΔW ≤ (m : ℝ) * (n : ℝ) * Δ ^ 2 / 4 := by
    have hmul := mul_le_mul hL1 hLinf (row_sum_le_matLInf ΔW).1 (by positivity)
    linarith [show ((m : ℝ) * (Δ / 2)) * ((n : ℝ) * (Δ / 2)) = (m : ℝ) * (n : ℝ) * Δ ^ 2 / 4 by ring]
  exact ⟨h1, h2⟩

/-- **Theorem 4b (Function-preserving widening, Net2WiderNet; Chen–Goodfellow–Shlens 2016).**
Let a one-hidden-layer network have hidden units `j : Fin n` with incoming weights `W j`, biases
`b j`, arbitrary activation `σ`, and outgoing weights `U a j` (output `a : Fin o`).  Widen it to
`n'` hidden units via a surjective replication map `g : Fin n' → Fin n`: new unit `i` copies the
incoming weights and bias of unit `g i`, and its outgoing weight is `U a (g i) / cnt (g i)`,
where `cnt j = #{i | g i = j}`.  Then the widened network computes the same function, for every
input `x` and every `σ`. -/
theorem net2wider_function_preserving {d n n' o : ℕ} (g : Fin n' → Fin n)
    (hg : Function.Surjective g) (W : Fin n → Fin d → ℝ) (b : Fin n → ℝ)
    (U : Fin o → Fin n → ℝ) (σ : ℝ → ℝ) (x : Fin d → ℝ) (a : Fin o) :
    let cnt : Fin n → ℝ := fun j => ((Finset.univ.filter fun i => g i = j).card : ℝ)
    ∑ i : Fin n', (U a (g i) / cnt (g i)) *
        σ ((∑ k : Fin d, W (g i) k * x k) + b (g i)) =
      ∑ j : Fin n, U a j * σ ((∑ k : Fin d, W j k * x k) + b j) := by
  classical
  intro cnt
  have hcnt : ∀ j, 0 < cnt j := fun j => by
    obtain ⟨i, hi⟩ := hg j
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, by simp [hi]⟩)
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : ∀ i ∈ Finset.univ.filter (fun i => g i = j),
      (U a (g i) / cnt (g i)) * σ ((∑ k : Fin d, W (g i) k * x k) + b (g i)) =
        (U a j / cnt j) * σ ((∑ k : Fin d, W j k * x k) + b j) := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have := (hcnt j).ne'
  field_simp
  simp only [cnt]
  ring

/-- **Theorem 5 (Discrete Argmax Margin Stability Certificate and Sharpness).**
(a) If the logit margin satisfies `2 * δ < z yStar - z j` for every `j ≠ yStar` and the
    perturbed logits obey `|z' k - z k| ≤ δ` for every `k`, then `yStar` remains the strict
    unique argmax: `z' j < z' yStar` for all `j ≠ yStar`.
(b) Sharpness: for any `δ ≥ 0`, logits `(2δ, 0)` have margin `2δ`, yet an `ℓ_∞`-perturbation
    of size `δ` produces `(δ, δ)`, destroying the strict argmax. -/
theorem argmax_margin_stability {C : ℕ} (z z' : Fin C → ℝ) (yStar : Fin C) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hmargin : ∀ j : Fin C, j ≠ yStar → 2 * δ < z yStar - z j)
    (hpert : ∀ k : Fin C, |z' k - z k| ≤ δ) :
    (∀ j : Fin C, j ≠ yStar → z' j < z' yStar) ∧
      (∃ a a' : Fin 2 → ℝ,
        a 0 - a 1 = 2 * δ ∧ (∀ k, |a' k - a k| ≤ δ) ∧ a' 0 = a' 1) := by
  constructor
  · intro j hj
    have hm := hmargin j hj
    have hp1 := (abs_le.mp (hpert yStar)).1
    have hp2 := (abs_le.mp (hpert j)).2
    linarith
  · refine ⟨![2 * δ, 0], ![δ, δ], ?_, ?_, ?_⟩
    · simp
    · intro k
      fin_cases k
      · show |δ - 2 * δ| ≤ δ
        rw [show δ - 2 * δ = -δ by ring, abs_neg, abs_of_nonneg hδ]
      · show |δ - 0| ≤ δ
        rw [sub_zero, abs_of_nonneg hδ]
    · simp

end Formal.Stats.WeightPerturb
