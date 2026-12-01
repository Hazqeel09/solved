import Mathlib

/-!
# Orthogonal Gauge Computational Invariance, Procrustes Scale, and Transfer Decoupling

Formalizes exact algebraic foundations for weight-space rotations, architecture morphisms,
and cross-model representation transfer:
1. RMSNorm exact `O(d)` orthogonal equivariance and residual-stream SliceGPT/QuaRot invariance;
2. Scaled Procrustes exact optimal global scale `s* = ⟨u, y⟩ / ‖u‖²` with Pythagorean excess;
3. Chained cross-model transfer `A → B → C` error triangle and N-model universe cycle consistency;
4. Exact FFN-to-GLU architecture morphism equivalence and residual block-drop error bound;
5. Representation-similarity vs. functional-transfer decoupling witness in `ℝ^{d+1}`.
-/

open scoped BigOperators
open Finset

namespace Formal.Stats.OrthoGauge

/-- Euclidean squared norm `∑ i, (x i)²` on `Fin d → ℝ`. -/
def sqNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, (x i) ^ 2

/-- RMSNorm `x / √(ε + (1/d) ∑_i x_i²)` on `Fin d → ℝ`. -/
noncomputable def rmsNorm {d : ℕ} (ε : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  (1 / Real.sqrt (ε + sqNorm x / (d : ℝ))) • x

/-- **Theorem 1 (Exact RMSNorm Orthogonal Equivariance & Residual-Stream Gauge Invariance).**
For any orthogonal matrix `Q` (`Qᵀ Q = 1`, `Q Qᵀ = 1`), any `ε > 0`, and any residual-stream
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

/-- **Theorem 2 (Exact Scaled Procrustes Global Optimal Scale & Pythagorean Excess).**
For any nonzero source representation `u` (`‖u‖² > 0`) and target representation `y` in any
real inner-product space `E`, minimizing `‖s • u - y‖²` over scalar `s ∈ ℝ` has the unique
global minimizer `sStar = ⟪u, y⟫ / ‖u‖²`, with exact Pythagorean decomposition
`‖s • u - y‖² = ‖sStar • u - y‖² + (s - sStar)² * ‖u‖² ≥ ‖sStar • u - y‖²`. -/
theorem scaled_procrustes_opt_scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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

/-- **Theorem 5 (Representation Similarity vs. Functional Transfer Decoupling Witness).**
For every ambient shared dimension `d ≥ 1`, there exist unit-normalized representations
`X, Y ∈ ℝ^{d + 1}` (modeling `d` shared nuisance coordinates plus `1` task-relevant readout
coordinate) whose geometric cosine similarity is arbitrarily close to `1`,
`⟪X, Y⟫ / (‖X‖ ‖Y‖) = (d - 1) / (d + 1)`, while their projections onto the task-relevant
coordinate `e_0` are strictly opposite (`X 0 = 1`, `Y 0 = -1`, giving negative transfer `-1`). -/
theorem cka_transfer_decoupling (d : ℕ) (_hd : 1 ≤ d) :
    ∃ (X Y : Fin (d + 1) → ℝ),
      sqNorm X = (d : ℝ) + 1 ∧
      sqNorm Y = (d : ℝ) + 1 ∧
      (∑ i : Fin (d + 1), X i * Y i) / ((d : ℝ) + 1) = ((d : ℝ) - 1) / ((d : ℝ) + 1) ∧
      X 0 = 1 ∧ Y 0 = -1 := by
  let X : Fin (d + 1) → ℝ := fun _ => 1
  let Y : Fin (d + 1) → ℝ := fun i => if i = 0 then -1 else 1
  refine ⟨X, Y, ?_, ?_, ?_, rfl, by simp [Y]⟩
  · unfold sqNorm
    simp [X]
  · unfold sqNorm
    have hsq : ∀ i : Fin (d + 1), (Y i) ^ 2 = 1 := fun i => by
      dsimp [Y]; split_ifs <;> norm_num
    simp_rw [hsq]
    simp
  · have hdot : ∑ i : Fin (d + 1), X i * Y i = (d : ℝ) - 1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => X i * Y i) (Finset.mem_univ 0)]
      have h0 : X 0 * Y 0 = -1 := by simp [X, Y]
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), X i * Y i = (d : ℝ) := by
        have hcon : ∀ i ∈ Finset.univ.erase (0 : Fin (d + 1)), X i * Y i = 1 := by
          intro i hi
          have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
          simp [X, Y, hne]
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (d + 1))), Finset.card_univ,
          Fintype.card_fin]
        simp
      linarith
    rw [hdot]

end Formal.Stats.OrthoGauge
