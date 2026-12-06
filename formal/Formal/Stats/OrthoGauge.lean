import Mathlib

/-!
# Orthogonal Gauge Invariance, Optimal Scalar Rescaling, and CKA Decoupling

Formalizes exact algebraic foundations for weight-space rotations, architecture morphisms,
and cross-model representation transfer:
1. RMSNorm exact `O(d)` orthogonal equivariance and residual-stream SliceGPT/QuaRot invariance;
2. Least-squares optimal scalar rescaling (a one-parameter least-squares problem, not orthogonal Procrustes) `s* = ⟨u, y⟩ / ‖u‖²` with Pythagorean excess;
3. Chained cross-model transfer `A → B → C` error triangle and N-model universe cycle consistency;
4. Exact FFN-to-GLU architecture morphism equivalence and residual block-drop error bound;
5. Linear CKA (Kornblith et al. 2019): orthogonal/isotropic-scale invariance, and CKA `= 1` with
   arbitrarily large direct-transfer error.
-/

open scoped BigOperators
open Finset

namespace Formal.Stats.OrthoGauge

/-- Euclidean squared norm `∑ i, (x i)²` on `Fin d → ℝ`. -/
def sqNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, (x i) ^ 2

/-- RMSNorm `x / √(ε + (1/d) ∑_i x_i²)` on `Fin d → ℝ`. -/
noncomputable def rmsNorm {d : ℕ} (ε : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  (1 / Real.sqrt (ε + sqNorm x / (d : ℝ))) • x

/-- **Theorem 1 (RMSNorm Orthogonal Equivariance & Residual-Stream Gauge Invariance).**
For any matrix `Q` with `Qᵀ Q = 1` (square, hence also `Q Qᵀ = 1`), any real `ε` (no sign assumption is used; RMSNorm has no learnable gain here), and any residual-stream
block `y = W_out (f (W_in (RMSNorm(x))))`:
(a) `sqNorm (Q *ᵥ x) = sqNorm x` and `RMSNorm(Q *ᵥ x) = Q *ᵥ RMSNorm(x)`;
(b) rotating the residual coordinates via `W_in' = W_in * Qᵀ` and `W_out' = Q * W_out`
    leaves the mapped block output `Qᵀ *ᵥ (W_out' (f (W_in' (RMSNorm (Q *ᵥ x)))))` identically
    equal to `W_out (f (W_in (RMSNorm x)))` for EVERY nonlinearity `f`. -/
theorem rmsnorm_orthogonal_equivar {d h : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQL : Q.transpose * Q = 1)
    (W_in : Matrix (Fin h) (Fin d) ℝ) (W_out : Matrix (Fin d) (Fin h) ℝ)
    (f : (Fin h → ℝ) → (Fin h → ℝ)) (ε : ℝ) (x : Fin d → ℝ) :
    sqNorm (Q.mulVec x) = sqNorm x ∧
      rmsNorm ε (Q.mulVec x) = Q.mulVec (rmsNorm ε x) ∧
      Q.transpose.mulVec ((Q * W_out).mulVec (f ((W_in * Q.transpose).mulVec
        (rmsNorm ε (Q.mulVec x))))) = W_out.mulVec (f (W_in.mulVec (rmsNorm ε x))) := by
  have hnorm : sqNorm (Q.mulVec x) = sqNorm x := by
    unfold sqNorm
    have hsq : ∀ u : Fin d → ℝ, ∑ i : Fin d, (u i) ^ 2 = u ⬝ᵥ u := fun u => by
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun i _ => sq (u i)
    rw [hsq, hsq]
    calc
      Q.mulVec x ⬝ᵥ Q.mulVec x = x ⬝ᵥ Q.transpose.mulVec (Q.mulVec x) := by
        rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
      _ = x ⬝ᵥ (Q.transpose * Q).mulVec x := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hQL, Matrix.one_mulVec]
  have hrms : rmsNorm ε (Q.mulVec x) = Q.mulVec (rmsNorm ε x) := by
    unfold rmsNorm
    rw [hnorm, Matrix.mulVec_smul]
  refine ⟨hnorm, hrms, ?_⟩
  have hinner : (W_in * Q.transpose).mulVec (Q.mulVec (rmsNorm ε x)) =
      W_in.mulVec (rmsNorm ε x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hQL, Matrix.mul_one]
  have houter : ∀ z : Fin h → ℝ, Q.transpose.mulVec ((Q * W_out).mulVec z) = W_out.mulVec z := by
    intro z
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQL, Matrix.one_mul]
  rw [hrms, hinner, houter]

/-- **Theorem 2 (Optimal scalar rescaling by least squares, with Pythagorean excess).**
For any nonzero source representation `u` (`‖u‖² > 0`) and target representation `y` in any
real inner-product space `E`, minimizing `‖s • u - y‖²` over scalar `s ∈ ℝ` has the unique
global minimizer `sStar = ⟪u, y⟫ / ‖u‖²`, with exact Pythagorean decomposition
`‖s • u - y‖² = ‖sStar • u - y‖² + (s - sStar)² * ‖u‖² ≥ ‖sStar • u - y‖²`. -/
theorem optimal_scalar_scale_pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u y : E) (hu : 0 < ‖u‖ ^ 2) (s : ℝ) :
    let sStar : ℝ := @inner ℝ E _ u y / ‖u‖ ^ 2
    ‖s • u - y‖ ^ 2 = ‖sStar • u - y‖ ^ 2 + (s - sStar) ^ 2 * ‖u‖ ^ 2 ∧
      ‖sStar • u - y‖ ^ 2 ≤ ‖s • u - y‖ ^ 2 := by
  intro sStar
  have hexp : ∀ t : ℝ, ‖t • u - y‖ ^ 2 =
      t ^ 2 * ‖u‖ ^ 2 - 2 * t * @inner ℝ E _ u y + ‖y‖ ^ 2 := by
    intro t
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_comm u y, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    ring
  have hpyth : ‖s • u - y‖ ^ 2 = ‖sStar • u - y‖ ^ 2 + (s - sStar) ^ 2 * ‖u‖ ^ 2 := by
    rw [hexp s, hexp sStar]
    dsimp [sStar]
    have hu0 : ‖u‖ ≠ 0 := by
      intro h; rw [h] at hu; norm_num at hu
    field_simp [hu0]
    ring
  exact ⟨hpyth, by nlinarith [sq_nonneg (s - sStar)]⟩

/-- **Theorem 3 (Chained Transfer Triangle Bound & N-Model Universe Cycle Consistency).**
(a) Given `N` models aligned to a shared universe via orthogonal maps `Ω : Fin N → Matrix (Fin d) (Fin d) ℝ`
    (`Ω mᵀ * Ω m = 1`, `Ω m * Ω mᵀ = 1`), the induced pairwise transport `T m n = Ω n * (Ω m)ᵀ`
    satisfies exact self-consistency `T m m = 1` and cycle consistency `T b c * T a b = T a c`.
(b) For any `L`-Lipschitz map `T_BC` (`‖T_BC u - T_BC v‖ ≤ L ‖u - v‖`), chained transfer
    `A → B → C` obeys `‖T_BC (T_AB x) - z‖ ≤ L * ‖T_AB x - y‖ + ‖T_BC y - z‖`. -/
theorem chained_transfer_triangle {d N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (hΩL : ∀ m, (Ω m).transpose * Ω m = 1) (hΩR : ∀ m, Ω m * (Ω m).transpose = 1)
    (T_AB T_BC : E → E) {L : ℝ} (hLip : ∀ u v, ‖T_BC u - T_BC v‖ ≤ L * ‖u - v‖)
    (x y z : E) :
    let pairMap : Fin N → Fin N → Matrix (Fin d) (Fin d) ℝ := fun m n => Ω n * (Ω m).transpose
    (∀ m, pairMap m m = 1) ∧
      (∀ a b c, pairMap b c * pairMap a b = pairMap a c) ∧
      ‖T_BC (T_AB x) - z‖ ≤ L * ‖T_AB x - y‖ + ‖T_BC y - z‖ := by
  intro pairMap
  refine ⟨fun m => hΩR m, fun a b c => ?_, ?_⟩
  · dsimp [pairMap]
    calc
      (Ω c * (Ω b).transpose) * (Ω b * (Ω a).transpose)
          = Ω c * ((Ω b).transpose * Ω b) * (Ω a).transpose := by
              simp only [Matrix.mul_assoc]
      _ = Ω c * (Ω a).transpose := by rw [hΩL b, Matrix.mul_one]
  · have htri : ‖T_BC (T_AB x) - z‖ ≤ ‖T_BC (T_AB x) - T_BC y‖ + ‖T_BC y - z‖ := by
      have hsplit : T_BC (T_AB x) - z = (T_BC (T_AB x) - T_BC y) + (T_BC y - z) := by abel
      rw [hsplit]
      exact norm_add_le _ _
    linarith [hLip (T_AB x) y]

/-- **Theorem 4 (Exact FFN-to-GLU Morphism Equivalence & Residual Block-Drop Error).**
(a) In a gated linear unit `GLU(x) = σ(W_gate x + b_gate) ⊙ (W_val x + b_val)`, setting
    `W_gate = 0`, `b_gate = c · 1` with `σ(c) ≠ 0`, and rescaling value weights by `1 / σ(c)`
    recovers the exact affine/FFN map `W_val x + b_val` identically for every input `x`.
(b) Dropping a residual block `x' = x + f x` incurs exact perturbation `‖x' - x‖ = ‖f x‖`,
    and if the block cosine alignment satisfies `‖x‖ = ‖x'‖ = r > 0` and
    `⟪x, x'⟫ = r² * cos θ`, then `‖f x‖² = 2 r² (1 - cos θ)`. -/
theorem glu_morph_exact_equivalence {m n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (W_val : Fin m → Fin n → ℝ) (b_val : Fin m → ℝ) (x : Fin n → ℝ)
    (σ : ℝ → ℝ) (c : ℝ) (hσ : σ c ≠ 0)
    (u f : E) {r cosθ : ℝ}
    (hu : ‖u‖ = r) (huf : ‖u + f‖ = r) (hdot : @inner ℝ E _ u (u + f) = r ^ 2 * cosθ) :
    (∀ i : Fin m,
      σ ((∑ j : Fin n, (0 : ℝ) * x j) + c) *
        ((∑ j : Fin n, (W_val i j / σ c) * x j) + b_val i / σ c) =
      (∑ j : Fin n, W_val i j * x j) + b_val i) ∧
    ‖f‖ ^ 2 = 2 * r ^ 2 * (1 - cosθ) := by
  constructor
  · intro i
    simp only [zero_mul, Finset.sum_const_zero, zero_add]
    have hsum : ∑ j : Fin n, (W_val i j / σ c) * x j =
        (∑ j : Fin n, W_val i j * x j) / σ c := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    field_simp [hσ]
  · have h1 : ‖u + f‖ ^ 2 = ‖u‖ ^ 2 + 2 * @inner ℝ E _ u f + ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm f u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have h2 : @inner ℝ E _ u (u + f) = ‖u‖ ^ 2 + @inner ℝ E _ u f := by
      rw [inner_add_right, real_inner_self_eq_norm_sq]
    rw [hu, huf] at h1
    rw [hu] at h2
    linarith

/-! ### Linear CKA: definition, invariance, and decoupling from direct transfer -/

/-- Squared Frobenius norm `∑ᵢⱼ (M i j)²` of a real matrix. -/
def frobSq {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : ℝ := ∑ i : Fin a, ∑ j : Fin b, (M i j) ^ 2

theorem frobSq_eq_trace {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    frobSq M = (M.transpose * M).trace := by
  unfold frobSq Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

theorem frobSq_smul {a b : ℕ} (c : ℝ) (M : Matrix (Fin a) (Fin b) ℝ) :
    frobSq (c • M) = c ^ 2 * frobSq M := by
  unfold frobSq
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem frobSq_orth_mul_left {a b : ℕ} (Q : Matrix (Fin a) (Fin a) ℝ)
    (hQ : Q.transpose * Q = 1) (M : Matrix (Fin a) (Fin b) ℝ) : frobSq (Q * M) = frobSq M := by
  rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.transpose_mul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q.transpose Q M, hQ, Matrix.one_mul]

theorem frobSq_orth_mul_right {a b : ℕ} (R : Matrix (Fin b) (Fin b) ℝ)
    (hR : R.transpose * R = 1) (M : Matrix (Fin a) (Fin b) ℝ) : frobSq (M * R) = frobSq M := by
  have hR' : R * R.transpose = 1 := mul_eq_one_comm.mp hR
  rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.transpose_mul]
  calc (R.transpose * M.transpose * (M * R)).trace
      = ((R.transpose * M.transpose * M) * R).trace := by simp only [Matrix.mul_assoc]
    _ = (R * (R.transpose * M.transpose * M)).trace := Matrix.trace_mul_comm _ _
    _ = ((R * R.transpose) * (M.transpose * M)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (M.transpose * M).trace := by rw [hR', Matrix.one_mul]

/-- **Linear CKA** (Kornblith–Norouzi–Lee–Hinton 2019, eq. 4) of column-centred data matrices
`X : n × p`, `Y : n × q` (rows = the same `n` examples):
`‖Xᵀ Y‖_F² / (‖Xᵀ X‖_F ‖Yᵀ Y‖_F)`.  Centring (each column of `X`, `Y` sums to zero) is a
precondition of the intended use; the formula itself is defined for every pair. -/
noncomputable def cka {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ) :
    ℝ :=
  frobSq (X.transpose * Y) /
    (Real.sqrt (frobSq (X.transpose * X)) * Real.sqrt (frobSq (Y.transpose * Y)))

theorem gram_transform {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ) (c c' : ℝ) :
    (c • (X * Q)).transpose * (c' • (Y * R)) =
      (c * c') • (Q.transpose * (X.transpose * Y) * R) := by
  simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.mul_assoc]
  rw [mul_comm c' c]

theorem frobSq_gram_transform {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Matrix (Fin n) (Fin q) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.transpose * Q = 1)
    (R : Matrix (Fin q) (Fin q) ℝ) (hR : R.transpose * R = 1) (c c' : ℝ) :
    frobSq ((c • (X * Q)).transpose * (c' • (Y * R))) = (c * c') ^ 2 * frobSq (X.transpose * Y) := by
  rw [gram_transform, frobSq_smul]
  have hQ' : (Q.transpose).transpose * Q.transpose = 1 := by
    rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hQ
  rw [frobSq_orth_mul_right R hR, frobSq_orth_mul_left Q.transpose hQ']

/-- **Theorem 5a (CKA invariance).**  Linear CKA is invariant under orthogonal transformations
of the feature axes and isotropic rescaling of each representation:
for `QᵀQ = 1`, `RᵀR = 1`, `c ≠ 0`, `c' ≠ 0`,
`cka (c • (X Q)) (c' • (Y R)) = cka X Y`. (Kornblith et al. 2019, §3.) -/
theorem cka_orthogonal_scale_invariant {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Matrix (Fin n) (Fin q) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.transpose * Q = 1)
    (R : Matrix (Fin q) (Fin q) ℝ) (hR : R.transpose * R = 1)
    {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0) :
    cka (c • (X * Q)) (c' • (Y * R)) = cka X Y := by
  unfold cka
  rw [frobSq_gram_transform X Y Q hQ R hR c c', frobSq_gram_transform X X Q hQ Q hQ c c,
    frobSq_gram_transform Y Y R hR R hR c' c']
  have e1 : Real.sqrt ((c * c) ^ 2 * frobSq (X.transpose * X)) =
      c ^ 2 * Real.sqrt (frobSq (X.transpose * X)) := by
    rw [show (c * c) ^ 2 = (c ^ 2) ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have e2 : Real.sqrt ((c' * c') ^ 2 * frobSq (Y.transpose * Y)) =
      c' ^ 2 * Real.sqrt (frobSq (Y.transpose * Y)) := by
    rw [show (c' * c') ^ 2 = (c' ^ 2) ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [e1, e2]
  by_cases hX : Real.sqrt (frobSq (X.transpose * X)) = 0
  · simp [hX]
  by_cases hY : Real.sqrt (frobSq (Y.transpose * Y)) = 0
  · simp [hY]
  field_simp

theorem frobSq_nonneg {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A nonzero data matrix has a nonzero Gram matrix. -/
theorem frobSq_gram_pos {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (hX : 0 < frobSq X) :
    0 < frobSq (X.transpose * X) := by
  rcases (frobSq_nonneg (X.transpose * X)).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz : ∀ k l, (X.transpose * X) k l = 0 := by
      intro k l
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg ((X.transpose * X) i j))).mp h.symm k
          (Finset.mem_univ _)
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((X.transpose * X) k j))).mp
        (this) l (Finset.mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have htr : (X.transpose * X).trace = 0 := by
      simp [Matrix.trace, Matrix.diag, hz]
    rw [← frobSq_eq_trace] at htr
    linarith

theorem cka_self_eq_one {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (hX : 0 < frobSq X) :
    cka X X = 1 := by
  unfold cka
  have hpos := frobSq_gram_pos X hX
  rw [Real.mul_self_sqrt hpos.le, div_self hpos.ne']

/-- **Theorem 5b (CKA is blind to the direct-transfer error).**  The conjuncts: (i) for all `c ≠ 0`, `cka X (c • X) = 1` and `‖X - cX‖² = (1-c)² ‖X‖²`; (ii) the case `c = -1`; (iii) unbounded error.
For every nonzero data matrix `X` there are representations `Y = c • X` (an isotropic rescaling,
`c ≠ 0`) with `cka X Y = 1`, while the direct-transfer squared error `‖X - Y‖_F²` equals
`(1 - c)² ‖X‖_F²`: it is `4 ‖X‖_F²` for the sign flip `c = -1`, and exceeds any prescribed bound
for suitable `c`.  The same holds with `Y = c • (X Q)` for any orthogonal `Q`. -/
theorem cka_direct_transfer_decoupling {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : 0 < frobSq X) :
    (∀ c : ℝ, c ≠ 0 → cka X (c • X) = 1 ∧ frobSq (X - c • X) = (1 - c) ^ 2 * frobSq X) ∧
    (cka X ((-1 : ℝ) • X) = 1 ∧ frobSq (X - (-1 : ℝ) • X) = 4 * frobSq X) ∧
    (∀ B : ℝ, ∃ c : ℝ, c ≠ 0 ∧ cka X (c • X) = 1 ∧ B < frobSq (X - c • X)) := by
  have hone : ∀ c : ℝ, c ≠ 0 → cka X (c • X) = 1 := by
    intro c hc
    have h := cka_orthogonal_scale_invariant X X (1 : Matrix (Fin p) (Fin p) ℝ) (by simp)
      (1 : Matrix (Fin p) (Fin p) ℝ) (by simp) (c := 1) (c' := c) one_ne_zero hc
    simp only [Matrix.mul_one, one_smul] at h
    rw [h]; exact cka_self_eq_one X hX
  have hdiff : ∀ c : ℝ, frobSq (X - c • X) = (1 - c) ^ 2 * frobSq X := by
    intro c
    rw [show X - c • X = (1 - c) • X by rw [sub_smul, one_smul], frobSq_smul]
  refine ⟨fun c hc => ⟨hone c hc, hdiff c⟩, ⟨hone (-1) (by norm_num), by rw [hdiff]; ring⟩, fun B => ?_⟩
  -- choose c = 1 - t with t² * ‖X‖² > B, t > 0
  set s := frobSq X with hs
  set t : ℝ := |B| / s + 1 with ht
  have htpos : 0 < t := by positivity
  have ht1 : 1 ≤ t := by
    have : 0 ≤ |B| / s := by positivity
    linarith
  refine ⟨1 + t, by linarith, hone _ (by linarith), ?_⟩
  rw [hdiff, show (1 - (1 + t)) ^ 2 = t ^ 2 by ring]
  have h1 : |B| / s * s = |B| := div_mul_cancel₀ _ hX.ne'
  have h2 : t * s ≥ |B| + s := by
    have : t * s = |B| + s := by rw [ht]; field_simp
    linarith
  have h3 : t ^ 2 * s ≥ t * s := by nlinarith [mul_pos htpos hX]
  linarith [le_abs_self B]

/-- Concrete instance: `n = 2` examples, one feature, `X = (1, -1)ᵀ` is column-centred with
`‖X‖_F² = 2`; `Y = -X` has CKA `1` and `‖X - Y‖_F² = 8 = 4 ‖X‖_F²`. -/
theorem cka_decoupling_instance :
    let X : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
    (∀ k, ∑ i, X i k = 0) ∧ frobSq X = 2 ∧
      cka X ((-1 : ℝ) • X) = 1 ∧ frobSq (X - (-1 : ℝ) • X) = 8 := by
  intro X
  have hX : frobSq X = 2 := by
    simp [X, frobSq, Fin.sum_univ_two]; norm_num
  refine ⟨fun k => ?_, hX, ?_, ?_⟩
  · simp [X, Fin.sum_univ_two]
  · exact (cka_direct_transfer_decoupling X (by rw [hX]; norm_num)).2.1.1
  · rw [(cka_direct_transfer_decoupling X (by rw [hX]; norm_num)).2.1.2, hX]; norm_num

end Formal.Stats.OrthoGauge
