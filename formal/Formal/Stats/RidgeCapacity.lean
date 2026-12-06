import Mathlib

/-!
# Ridge Optimality, Sherman–Morrison Inversion, OBS Pruning, and Rank-Capacity Floors

Formalizes closed-form linear/second-order weight-fitting and capacity-diagnosis
identities:
1. Ridge regression normal-equation global optimality and exact quadratic excess;
2. Exact Sherman–Morrison rank-one matrix inverse update `(A + s u vᵀ)⁻¹`;
3. Monotonicity of the (defined) spectral effective degrees of freedom and ridge shrinkage monotonicity;
4. Optimal Brain Surgeon (Hassibi–Stork 1993) exact closed-form single-weight pruning loss
   `ΔL* = w_q² / (2 (H⁻¹)_{qq})`;
5. Rank-`r` residual floor `∑_{j ≥ r} σ_j² ≤ ∑_j ‖σ_j u_j - ŷ_j‖²` for SVD-form targets (the
   Bessel and rearrangement lemma behind Eckart–Young–Mirsky; the theorem itself is in
   `Formal.Stats.EckartYoung`).
-/

open scoped BigOperators
open Finset

namespace Formal.Stats.RidgeCapacity

/-- Quadratic ridge objective `J(w) = ∑_i ((Xw)_i - y_i)² + λ ∑_j w_j²`. -/
def ridgeObj {n p : ℕ} (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (w : Fin p → ℝ) : ℝ :=
  (∑ i : Fin n, ((∑ j : Fin p, X i j * w j) - y i) ^ 2) + lam * ∑ j : Fin p, (w j) ^ 2

/-- **Theorem 1 (Ridge Normal-Equation Global Optimality & Exact Quadratic Excess).**
If `wHat : Fin p → ℝ` satisfies the ridge normal equations
`∑_i X i k * ((∑_j X i j * wHat j) - y i) + lam * wHat k = 0` for all `k : Fin p`
with `lam ≥ 0`, then every `w : Fin p → ℝ` obeys the exact quadratic excess identity
`J(w) - J(wHat) = ‖X(w - wHat)‖₂² + lam * ‖w - wHat‖₂² ≥ 0`. -/
theorem ridge_normal_global_opt {n p : ℕ}
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (wHat w : Fin p → ℝ)
    (hnorm : ∀ k : Fin p,
      (∑ i : Fin n, X i k * ((∑ j : Fin p, X i j * wHat j) - y i)) + lam * wHat k = 0) :
    ridgeObj X y lam w = ridgeObj X y lam wHat +
      (∑ i : Fin n, (∑ j : Fin p, X i j * (w j - wHat j)) ^ 2) +
      lam * ∑ j : Fin p, (w j - wHat j) ^ 2 ∧
      ridgeObj X y lam wHat ≤ ridgeObj X y lam w := by
  let δ : Fin p → ℝ := fun j => w j - wHat j
  have hcross_data : ∑ i : Fin n,
      (∑ j : Fin p, X i j * δ j) * ((∑ j : Fin p, X i j * wHat j) - y i) =
      ∑ k : Fin p, δ k * ∑ i : Fin n, X i k * ((∑ j : Fin p, X i j * wHat j) - y i) := by
    calc
      ∑ i : Fin n, (∑ j : Fin p, X i j * δ j) * ((∑ j : Fin p, X i j * wHat j) - y i)
          = ∑ i : Fin n, ∑ k : Fin p,
              X i k * δ k * ((∑ j : Fin p, X i j * wHat j) - y i) := by
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
      _ = ∑ k : Fin p, ∑ i : Fin n,
              X i k * δ k * ((∑ j : Fin p, X i j * wHat j) - y i) := Finset.sum_comm
      _ = ∑ k : Fin p, δ k * ∑ i : Fin n, X i k * ((∑ j : Fin p, X i j * wHat j) - y i) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
  have hcross_zero :
      (∑ i : Fin n, (∑ j : Fin p, X i j * δ j) * ((∑ j : Fin p, X i j * wHat j) - y i)) +
      lam * ∑ k : Fin p, δ k * wHat k = 0 := by
    rw [hcross_data, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := hnorm k
    have hfac : δ k * (∑ i : Fin n, X i k * ((∑ j : Fin p, X i j * wHat j) - y i)) +
        lam * (δ k * wHat k) =
        δ k * ((∑ i : Fin n, X i k * ((∑ j : Fin p, X i j * wHat j) - y i)) + lam * wHat k) := by
      ring
    rw [hfac, hk, mul_zero]
  have hsplit_data : ∑ i : Fin n, ((∑ j : Fin p, X i j * w j) - y i) ^ 2 =
      (∑ i : Fin n, ((∑ j : Fin p, X i j * wHat j) - y i) ^ 2) +
      2 * (∑ i : Fin n, (∑ j : Fin p, X i j * δ j) * ((∑ j : Fin p, X i j * wHat j) - y i)) +
      (∑ i : Fin n, (∑ j : Fin p, X i j * δ j) ^ 2) := by
    have hterm : ∀ i : Fin n, ((∑ j : Fin p, X i j * w j) - y i) ^ 2 =
        ((∑ j : Fin p, X i j * wHat j) - y i) ^ 2 +
        2 * ((∑ j : Fin p, X i j * δ j) * ((∑ j : Fin p, X i j * wHat j) - y i)) +
        (∑ j : Fin p, X i j * δ j) ^ 2 := by
      intro i
      have hlin : (∑ j : Fin p, X i j * w j) - y i =
          ((∑ j : Fin p, X i j * wHat j) - y i) + ∑ j : Fin p, X i j * δ j := by
        have h1 : ∑ j : Fin p, X i j * wHat j + ∑ j : Fin p, X i j * δ j =
            ∑ j : Fin p, X i j * w j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by dsimp [δ]; ring
        linarith
      rw [hlin]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsplit_reg : ∑ j : Fin p, (w j) ^ 2 =
      (∑ j : Fin p, (wHat j) ^ 2) + 2 * (∑ j : Fin p, δ j * wHat j) +
      (∑ j : Fin p, (δ j) ^ 2) := by
    have hterm : ∀ j : Fin p, (w j) ^ 2 = (wHat j) ^ 2 + 2 * (δ j * wHat j) + (δ j) ^ 2 := by
      intro j; dsimp [δ]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hexact : ridgeObj X y lam w = ridgeObj X y lam wHat +
      (∑ i : Fin n, (∑ j : Fin p, X i j * (w j - wHat j)) ^ 2) +
      lam * ∑ j : Fin p, (w j - wHat j) ^ 2 := by
    unfold ridgeObj
    rw [hsplit_data, hsplit_reg]
    dsimp [δ] at hcross_zero ⊢
    linarith
  have hnn1 : 0 ≤ ∑ i : Fin n, (∑ j : Fin p, X i j * (w j - wHat j)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnn2 : 0 ≤ lam * ∑ j : Fin p, (w j - wHat j) ^ 2 :=
    mul_nonneg hlam (Finset.sum_nonneg fun j _ => sq_nonneg _)
  exact ⟨hexact, by linarith⟩

/-- **Theorem 2 (Exact Sherman–Morrison Rank-One Matrix Inverse Identity).**
For any matrices `A, Ainv : Matrix (Fin p) (Fin p) ℝ` with `A * Ainv = 1` and `Ainv * A = 1`,
vectors `u v : Fin p → ℝ`, scalar `s : ℝ`, and `denom = 1 + s * (v ⬝ᵥ (Ainv *ᵥ u)) ≠ 0`,
the rank-one updated matrix `B = A + s • Matrix.vecMulVec u v` has exact two-sided inverse
`Binv = Ainv - (s / denom) • Matrix.vecMulVec (Ainv *ᵥ u) (v ᵥ* Ainv)`. -/
theorem sherman_morrison_inv_exact {p : ℕ}
    (A Ainv : Matrix (Fin p) (Fin p) ℝ)
    (hR : A * Ainv = 1) (hL : Ainv * A = 1)
    (u v : Fin p → ℝ) (s : ℝ)
    (hden : 1 + s * (v ⬝ᵥ (Ainv.mulVec u)) ≠ 0) :
    let B : Matrix (Fin p) (Fin p) ℝ := A + s • Matrix.vecMulVec u v
    let denom : ℝ := 1 + s * (v ⬝ᵥ (Ainv.mulVec u))
    let Binv : Matrix (Fin p) (Fin p) ℝ :=
      Ainv - (s / denom) • Matrix.vecMulVec (Ainv.mulVec u) (Matrix.vecMul v Ainv)
    B * Binv = 1 ∧ Binv * B = 1 := by
  intro B denom Binv
  set α : ℝ := v ⬝ᵥ (Ainv.mulVec u)
  have hmul1 : A * Matrix.vecMulVec (Ainv.mulVec u) (Matrix.vecMul v Ainv) =
      Matrix.vecMulVec u (Matrix.vecMul v Ainv) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
    have h1 : ∑ k : Fin p, A i k * ((∑ l : Fin p, Ainv k l * u l) * Matrix.vecMul v Ainv j) =
        (∑ l : Fin p, (∑ k : Fin p, A i k * Ainv k l) * u l) * Matrix.vecMul v Ainv j := by
      rw [Finset.sum_mul]
      calc
        ∑ k : Fin p, A i k * ((∑ l : Fin p, Ainv k l * u l) * Matrix.vecMul v Ainv j)
            = ∑ k : Fin p, ∑ l : Fin p, A i k * Ainv k l * u l * Matrix.vecMul v Ainv j := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l : Fin p, ∑ k : Fin p, A i k * Ainv k l * u l * Matrix.vecMul v Ainv j :=
                Finset.sum_comm
        _ = ∑ l : Fin p, (∑ k : Fin p, A i k * Ainv k l) * u l * Matrix.vecMul v Ainv j := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [Finset.sum_mul, Finset.sum_mul]
    rw [h1]
    have h2 : ∑ l : Fin p, (∑ k : Fin p, A i k * Ainv k l) * u l = u i := by
      have hId : ∀ l : Fin p, (∑ k : Fin p, A i k * Ainv k l) = (1 : Matrix (Fin p) (Fin p) ℝ) i l :=
        fun l => by rw [← Matrix.mul_apply, hR]
      simp_rw [hId, Matrix.one_apply]
      simp
    rw [h2]
  have hmul2 : Matrix.vecMulVec u v * Ainv = Matrix.vecMulVec u (Matrix.vecMul v Ainv) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hmul3 : Matrix.vecMulVec u v * Matrix.vecMulVec (Ainv.mulVec u) (Matrix.vecMul v Ainv) =
      α • Matrix.vecMulVec u (Matrix.vecMul v Ainv) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, α,
      dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hmul4 : Matrix.vecMulVec (Ainv.mulVec u) (Matrix.vecMul v Ainv) * A =
      Matrix.vecMulVec (Ainv.mulVec u) v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct]
    have h1 : ∑ k : Fin p, Ainv.mulVec u i * (∑ l : Fin p, v l * Ainv l k) * A k j =
        Ainv.mulVec u i * ∑ l : Fin p, v l * (∑ k : Fin p, Ainv l k * A k j) := by
      rw [Finset.mul_sum]
      calc
        ∑ k : Fin p, Ainv.mulVec u i * (∑ l : Fin p, v l * Ainv l k) * A k j
            = ∑ k : Fin p, ∑ l : Fin p, Ainv.mulVec u i * v l * Ainv l k * A k j := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l : Fin p, ∑ k : Fin p, Ainv.mulVec u i * v l * Ainv l k * A k j := Finset.sum_comm
        _ = ∑ l : Fin p, Ainv.mulVec u i * (v l * ∑ k : Fin p, Ainv l k * A k j) := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    have h2 : ∑ l : Fin p, v l * (∑ k : Fin p, Ainv l k * A k j) = v j := by
      have hId : ∀ l : Fin p, (∑ k : Fin p, Ainv l k * A k j) = (1 : Matrix (Fin p) (Fin p) ℝ) l j :=
        fun l => by rw [← Matrix.mul_apply, hL]
      simp_rw [hId, Matrix.one_apply]
      simp
    rw [h2]
  have hmul5 : Ainv * Matrix.vecMulVec u v = Matrix.vecMulVec (Ainv.mulVec u) v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hmul6 : Matrix.vecMulVec (Ainv.mulVec u) (Matrix.vecMul v Ainv) * Matrix.vecMulVec u v =
      α • Matrix.vecMulVec (Ainv.mulVec u) v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, α,
      dotProduct, Matrix.vecMul, Matrix.mulVec]
    have h1 : ∑ k : Fin p, (∑ l : Fin p, v l * Ainv l k) * u k =
        ∑ l : Fin p, v l * (∑ k : Fin p, Ainv l k * u k) := by
      calc
        ∑ k : Fin p, (∑ l : Fin p, v l * Ainv l k) * u k
            = ∑ k : Fin p, ∑ l : Fin p, v l * Ainv l k * u k :=
                Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
        _ = ∑ l : Fin p, ∑ k : Fin p, v l * Ainv l k * u k := Finset.sum_comm
        _ = ∑ l : Fin p, v l * (∑ k : Fin p, Ainv l k * u k) := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∑ k : Fin p,
        (∑ l : Fin p, Ainv i l * u l) * (∑ l : Fin p, v l * Ainv l k) * (u k * v j) =
        (∑ k : Fin p, (∑ l : Fin p, v l * Ainv l k) * u k) *
          ((∑ l : Fin p, Ainv i l * u l) * v j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2, h1]
  have hcoeff : s - s / denom - s * (s / denom) * α = 0 := by
    have hden' : denom ≠ 0 := hden
    have hden_eq : denom = 1 + s * α := rfl
    rw [hden_eq] at hden' ⊢
    field_simp [hden']
    ring
  constructor
  · dsimp [B, Binv]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, hR, hmul1, hmul2, hmul3, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have := congrArg (fun t => t * (Matrix.vecMulVec u (Matrix.vecMul v Ainv) i j)) hcoeff
    linarith
  · dsimp [B, Binv]
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, hL, hmul4, hmul5, hmul6, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have := congrArg (fun t => t * (Matrix.vecMulVec (Ainv.mulVec u) v i j)) hcoeff
    linarith

/-- Spectral effective degrees of freedom `df(λ) = ∑_j σ_j² / (σ_j² + λ)`. -/
noncomputable def effectiveDf {p : ℕ} (s2 : Fin p → ℝ) (lam : ℝ) : ℝ :=
  ∑ j : Fin p, s2 j / (s2 j + lam)

/-- **Theorem 3 (Spectral Effective Degrees of Freedom & Ridge Shrinkage Monotonicity).**
For non-negative Gram eigenvalues `s2 : Fin p → ℝ` (`s2 j ≥ 0`), projected targets
`c : Fin p → ℝ`, and ridge penalties `0 < lam₁ ≤ lam₂`:
(a) `0 ≤ df(lam₂) ≤ df(lam₁) ≤ p`;
(b) the ridge coefficient squared norm `∑_j (c_j / (s2_j + λ))²` is monotonically
    non-increasing in `λ`: `‖wHat(lam₂)‖₂² ≤ ‖wHat(lam₁)‖₂²`. -/
theorem hat_df_monotone_bounds {p : ℕ} (s2 c : Fin p → ℝ) (hs2 : ∀ j, 0 ≤ s2 j)
    {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (hle : lam₁ ≤ lam₂) :
    0 ≤ effectiveDf s2 lam₂ ∧
      effectiveDf s2 lam₂ ≤ effectiveDf s2 lam₁ ∧
      effectiveDf s2 lam₁ ≤ (p : ℝ) ∧
      ∑ j : Fin p, (c j / (s2 j + lam₂)) ^ 2 ≤ ∑ j : Fin p, (c j / (s2 j + lam₁)) ^ 2 := by
  have h2 : 0 < lam₂ := lt_of_lt_of_le h1 hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold effectiveDf
    exact Finset.sum_nonneg fun j _ => div_nonneg (hs2 j) (by linarith [hs2 j])
  · unfold effectiveDf
    refine Finset.sum_le_sum fun j _ => ?_
    exact div_le_div_of_nonneg_left (hs2 j) (by linarith [hs2 j]) (by linarith)
  · unfold effectiveDf
    calc
      ∑ j : Fin p, s2 j / (s2 j + lam₁) ≤ ∑ _j : Fin p, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [div_le_one (by linarith [hs2 j])]
        linarith
      _ = (p : ℝ) := by simp
  · refine Finset.sum_le_sum fun j _ => ?_
    have hd1 : 0 < s2 j + lam₁ := by linarith [hs2 j]
    have hd2 : 0 < s2 j + lam₂ := by linarith [hs2 j]
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg (c j)) (sq_pos_of_pos hd1)
      (sq_le_sq' (by linarith) (by linarith))

/-- **Theorem 4 (Optimal Brain Surgeon Exact Single-Weight Pruning Formula).**
Let `H, Hinv : Matrix (Fin p) (Fin p) ℝ` be symmetric inverses (`H * Hinv = 1`) with `H`
positive semidefinite (`∀ v, 0 ≤ v ⬝ᵥ H *ᵥ v`), let `q : Fin p` be a pruned coordinate with
`Hinv q q > 0`, and let `w_q : ℝ` be the weight removed (`δ q = -w_q`).
Then the OBS update `δStar = (-w_q / Hinv q q) • (fun i => Hinv i q)` satisfies `δStar q = -w_q`,
has exact quadratic loss `(1 / 2) * (δStar ⬝ᵥ H *ᵥ δStar) = w_q² / (2 * Hinv q q)`, and
globally minimizes `(1 / 2) * (δ ⬝ᵥ H *ᵥ δ)` over every `δ` obeying `δ q = -w_q`. -/
theorem obs_quadratic_pruning {p : ℕ}
    (H Hinv : Matrix (Fin p) (Fin p) ℝ)
    (hHsym : H.transpose = H)
    (hR : H * Hinv = 1)
    (hpsd : ∀ v : Fin p → ℝ, 0 ≤ v ⬝ᵥ H.mulVec v)
    (q : Fin p) (hHqq : 0 < Hinv q q) (w_q : ℝ) :
    let δStar : Fin p → ℝ := fun i => (-w_q / Hinv q q) * Hinv i q
    δStar q = -w_q ∧
      (1 / 2 : ℝ) * (δStar ⬝ᵥ H.mulVec δStar) = w_q ^ 2 / (2 * Hinv q q) ∧
      ∀ δ : Fin p → ℝ, δ q = -w_q →
        w_q ^ 2 / (2 * Hinv q q) ≤ (1 / 2 : ℝ) * (δ ⬝ᵥ H.mulVec δ) := by
  intro δStar
  have hcol : H.mulVec (fun i => Hinv i q) = fun i => if i = q then 1 else 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct]
    have h := congrFun (congrFun hR i) q
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  have hHδStar : H.mulVec δStar = fun i => if i = q then -w_q / Hinv q q else 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, δStar]
    have h1 : ∑ j : Fin p, H i j * ((-w_q / Hinv q q) * Hinv j q) =
        (-w_q / Hinv q q) * ∑ j : Fin p, H i j * Hinv j q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have h := congrFun (congrFun hR i) q
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [h]
    split_ifs <;> ring
  have hq_val : δStar q = -w_q := by
    dsimp [δStar]; field_simp [ne_of_gt hHqq]
  have hloss : (1 / 2 : ℝ) * (δStar ⬝ᵥ H.mulVec δStar) = w_q ^ 2 / (2 * Hinv q q) := by
    rw [hHδStar]
    simp only [dotProduct]
    have hsum : ∑ i : Fin p, δStar i * (if i = q then -w_q / Hinv q q else 0) =
        δStar q * (-w_q / Hinv q q) := by
      have hcon : ∀ i : Fin p, δStar i * (if i = q then -w_q / Hinv q q else 0) =
          if i = q then δStar i * (-w_q / Hinv q q) else 0 := fun i => by split_ifs <;> ring
      simp_rw [hcon]
      simp
    rw [hsum, hq_val]
    field_simp [ne_of_gt hHqq]
  refine ⟨hq_val, hloss, fun δ hδq => ?_⟩
  let η : Fin p → ℝ := fun i => δ i - δStar i
  have hηq : η q = 0 := by dsimp [η]; linarith
  have hcross : η ⬝ᵥ H.mulVec δStar = 0 := by
    rw [hHδStar]
    simp only [dotProduct]
    have hcon : ∀ i : Fin p, η i * (if i = q then -w_q / Hinv q q else 0) =
        if i = q then η i * (-w_q / Hinv q q) else 0 := fun i => by split_ifs <;> ring
    simp_rw [hcon]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hηq, zero_mul]
  have hsym_cross : δStar ⬝ᵥ H.mulVec η = η ⬝ᵥ H.mulVec δStar := by
    simp only [dotProduct, Matrix.mulVec]
    calc
      ∑ i : Fin p, δStar i * ∑ j : Fin p, H i j * η j
          = ∑ i : Fin p, ∑ j : Fin p, δStar i * H i j * η j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin p, ∑ i : Fin p, δStar i * H i j * η j := Finset.sum_comm
      _ = ∑ j : Fin p, η j * ∑ i : Fin p, H j i * δStar i := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hij : H j i = H i j := by
                have := congrFun (congrFun hHsym i) j
                simpa [Matrix.transpose_apply] using this
              rw [hij]; ring
  have hquad : δ ⬝ᵥ H.mulVec δ =
      δStar ⬝ᵥ H.mulVec δStar + 2 * (η ⬝ᵥ H.mulVec δStar) + η ⬝ᵥ H.mulVec η := by
    have hδeq : δ = fun i => δStar i + η i := by ext i; dsimp [η]; ring
    have hlin : H.mulVec δ = fun i => H.mulVec δStar i + H.mulVec η i := by
      ext i
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hδeq]; ring
    rw [hlin]
    have hexp : δ ⬝ᵥ (fun i => H.mulVec δStar i + H.mulVec η i) =
        δStar ⬝ᵥ H.mulVec δStar + δStar ⬝ᵥ H.mulVec η + η ⬝ᵥ H.mulVec δStar + η ⬝ᵥ H.mulVec η := by
      simp only [dotProduct]
      have h1 : ∀ i : Fin p, δ i * (H.mulVec δStar i + H.mulVec η i) =
          δStar i * H.mulVec δStar i + δStar i * H.mulVec η i +
          η i * H.mulVec δStar i + η i * H.mulVec η i := fun i => by
        rw [hδeq]; ring
      simp_rw [h1, Finset.sum_add_distrib]
    linarith [hsym_cross]
  have hη_nn : 0 ≤ η ⬝ᵥ H.mulVec η := hpsd η
  linarith

/-- **Lemma 5 (Rank-`r` residual floor for targets with orthonormal left singular directions).**
This is the Bessel-plus-rearrangement step used in the proof of Eckart–Young–Mirsky; it is NOT the
Eckart–Young–Mirsky theorem itself (that theorem, for an arbitrary matrix, is
`Formal.Stats.EckartYoung.eym_lower_bound`, which reduces to this lemma via the SVD).
Here the target is already given in SVD form `σ j • u j` with orthonormal `u`.
Let `u : Fin m → E` be orthonormal singular directions in a real inner-product space `E`
with non-increasing singular values `σ : Fin m → ℝ` (`σ j ≥ 0`, `j₁ ≤ j₂ → σ j₂ ≤ σ j₁`),
and let `e : Fin r → E` be ANY orthonormal basis of a rank-`r` bottleneck subspace `U`
(`r ≤ m`). Then for ANY approximations `yHat : Fin m → E` lying in `span(e)` (with
coordinates `yHat j = ∑ l, c j l • e l`), the total Frobenius squared error obeys
`∑_{j ≥ r} (σ j)² ≤ ∑_j ‖σ j • u j - yHat j‖²`. -/
theorem rank_floor_orthonormal_targets {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m r : ℕ} (hrm : r ≤ m)
    (u : Fin m → E) (hu_norm : ∀ j, ‖u j‖ = 1)
    (hu_orth : ∀ i j, i ≠ j → @inner ℝ E _ (u i) (u j) = 0)
    (σ : Fin m → ℝ) (hσ_nn : ∀ j, 0 ≤ σ j)
    (hσ_anti : ∀ i j : Fin m, i.val ≤ j.val → σ j ≤ σ i)
    (e : Fin r → E) (he_norm : ∀ l, ‖e l‖ = 1)
    (he_orth : ∀ l₁ l₂, l₁ ≠ l₂ → @inner ℝ E _ (e l₁) (e l₂) = 0)
    (c : Fin m → Fin r → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => r ≤ j.val), (σ j) ^ 2 ≤
      ∑ j : Fin m, ‖σ j • u j - ∑ l : Fin r, c j l • e l‖ ^ 2 := by
  classical
  -- Step 1: Bessel's inequality for any orthonormal family
  have hbessel : ∀ {k : ℕ} (v : Fin k → E), (∀ a, ‖v a‖ = 1) →
      (∀ a b, a ≠ b → @inner ℝ E _ (v a) (v b) = 0) →
      ∀ x : E, ∑ a : Fin k, (@inner ℝ E _ x (v a)) ^ 2 ≤ ‖x‖ ^ 2 := by
    intro k v hv_n hv_o x
    let proj : E := ∑ a : Fin k, (@inner ℝ E _ x (v a)) • v a
    have hnn : 0 ≤ ‖x - proj‖ ^ 2 := sq_nonneg _
    have hpp : @inner ℝ E _ proj proj = ∑ a : Fin k, (@inner ℝ E _ x (v a)) ^ 2 := by
      dsimp [proj]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_smul_left, inner_sum]
      simp only [conj_trivial]
      have hinner : ∑ b : Fin k, @inner ℝ E _ (v a) ((@inner ℝ E _ x (v b)) • v b) =
          @inner ℝ E _ x (v a) := by
        have hterm : ∀ b : Fin k, @inner ℝ E _ (v a) ((@inner ℝ E _ x (v b)) • v b) =
            if b = a then @inner ℝ E _ x (v a) else 0 := by
          intro b
          rw [inner_smul_right]
          by_cases hba : b = a
          · subst hba
            simp [hv_n]
          · simp [hba, hv_o a b (Ne.symm hba)]
        simp_rw [hterm]
        simp
      rw [hinner]; ring
    have hxp : @inner ℝ E _ x proj = ∑ a : Fin k, (@inner ℝ E _ x (v a)) ^ 2 := by
      dsimp [proj]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_smul_right]; ring
    have hexp : ‖x - proj‖ ^ 2 = ‖x‖ ^ 2 - ∑ a : Fin k, (@inner ℝ E _ x (v a)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_comm x proj, hxp, hpp]
      ring
    linarith
  -- Step 2: For each j, ‖σ j • u j - ∑ c j l • e l‖² ≥ (σ j)² * (1 - ∑_l ⟪u j, e l⟫²)
  let pU : Fin m → ℝ := fun j => ∑ l : Fin r, (@inner ℝ E _ (u j) (e l)) ^ 2
  have hcol : ∀ j : Fin m, (σ j) ^ 2 * (1 - pU j) ≤
      ‖σ j • u j - ∑ l : Fin r, c j l • e l‖ ^ 2 := by
    intro j
    let x := σ j • u j
    let y := ∑ l : Fin r, c j l • e l
    let proj := ∑ l : Fin r, (@inner ℝ E _ x (e l)) • e l
    have hy_orth : @inner ℝ E _ (x - proj) (proj - y) = 0 := by
      have hcoeff : ∀ l : Fin r, @inner ℝ E _ (x - proj) (e l) = 0 := by
        intro l
        rw [inner_sub_left]
        dsimp [proj]
        rw [sum_inner]
        have hterm : ∀ b : Fin r, @inner ℝ E _ ((@inner ℝ E _ x (e b)) • e b) (e l) =
            if b = l then @inner ℝ E _ x (e l) else 0 := by
          intro b
          rw [inner_smul_left]
          simp only [conj_trivial]
          by_cases hbl : b = l
          · subst hbl; simp [he_norm]
          · simp [hbl, he_orth b l hbl]
        simp_rw [hterm]
        simp
      have hdiff : proj - y = ∑ l : Fin r, (@inner ℝ E _ x (e l) - c j l) • e l := by
        dsimp [proj, y]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => (sub_smul _ _ _).symm
      rw [hdiff, inner_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [inner_smul_right, hcoeff l, mul_zero]
    have hpyth : ‖x - y‖ ^ 2 = ‖x - proj‖ ^ 2 + ‖proj - y‖ ^ 2 := by
      have hxy : x - y = (x - proj) + (proj - y) := by abel
      rw [hxy, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm (x - proj) (proj - y), hy_orth, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      ring
    have hproj_norm : ‖x - proj‖ ^ 2 = (σ j) ^ 2 * (1 - pU j) := by
      have hpp : @inner ℝ E _ proj proj = ∑ l : Fin r, (@inner ℝ E _ x (e l)) ^ 2 := by
        dsimp [proj]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [inner_smul_left, inner_sum]
        simp only [conj_trivial]
        have hterm : ∀ b : Fin r, @inner ℝ E _ (e l) ((@inner ℝ E _ x (e b)) • e b) =
            if b = l then @inner ℝ E _ x (e l) else 0 := by
          intro b
          rw [inner_smul_right]
          by_cases hbl : b = l
          · subst hbl; simp [he_norm]
          · simp [hbl, he_orth l b (Ne.symm hbl)]
        simp_rw [hterm]
        simp; ring
      have hxp : @inner ℝ E _ x proj = ∑ l : Fin r, (@inner ℝ E _ x (e l)) ^ 2 := by
        dsimp [proj]
        rw [inner_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [inner_smul_right]; ring
      have hx2 : ‖x‖ ^ 2 = (σ j) ^ 2 := by
        dsimp [x]; rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
      have hsum_eq : ∑ l : Fin r, (@inner ℝ E _ x (e l)) ^ 2 = (σ j) ^ 2 * pU j := by
        dsimp [x, pU]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [inner_smul_left]; simp only [conj_trivial]; ring
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_comm x proj, hxp, hpp, hx2, hsum_eq]
      ring
    linarith [sq_nonneg ‖proj - y‖]
  -- Step 3: Let a j = 1 - pU j ∈ [0, 1], with ∑ a j ≥ m - r by Bessel on u
  let a : Fin m → ℝ := fun j => 1 - pU j
  have ha_le1 : ∀ j, a j ≤ 1 := fun j => by
    have : 0 ≤ pU j := Finset.sum_nonneg fun l _ => sq_nonneg _
    dsimp [a]; linarith
  have ha_nn : ∀ j, 0 ≤ a j := fun j => by
    have hb := hbessel e he_norm he_orth (u j)
    rw [hu_norm j, one_pow] at hb
    dsimp [a, pU]; linarith
  have hsum_pU : ∑ j : Fin m, pU j ≤ (r : ℝ) := by
    calc
      ∑ j : Fin m, pU j = ∑ l : Fin r, ∑ j : Fin m, (@inner ℝ E _ (e l) (u j)) ^ 2 := by
        dsimp [pU]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_comm]
      _ ≤ ∑ l : Fin r, ‖e l‖ ^ 2 := Finset.sum_le_sum fun l _ => hbessel u hu_norm hu_orth (e l)
      _ = (r : ℝ) := by simp [he_norm]
  -- Step 4: Rearrangement / bathtub inequality: ∑_{j ≥ r} σ_j² ≤ ∑_j σ_j² a_j
  let S_hi := Finset.univ.filter (fun j : Fin m => j.val < r)
  let S_lo := Finset.univ.filter (fun j : Fin m => r ≤ j.val)
  by_cases hrm_eq : r = m
  · subst hrm_eq
    have hSlo_empty : S_lo = ∅ := by
      ext j; simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; exact j.isLt
    rw [show Finset.univ.filter (fun j : Fin r => r ≤ j.val) = S_lo from rfl, hSlo_empty,
      Finset.sum_empty]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  · have hr_lt : r < m := lt_of_le_of_ne hrm hrm_eq
    let thresh : ℝ := (σ ⟨r, hr_lt⟩) ^ 2
    have hpart : ∀ f : Fin m → ℝ, ∑ j : Fin m, f j = (∑ j ∈ S_hi, f j) + (∑ j ∈ S_lo, f j) := by
      intro f
      have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => j.val < r) f
      have heq : Finset.univ.filter (fun j : Fin m => ¬ j.val < r) = S_lo := by
        ext j; simp [S_lo]
      rw [heq] at h
      exact h.symm
    have hhi : thresh * ∑ j ∈ S_hi, a j ≤ ∑ j ∈ S_hi, (σ j) ^ 2 * a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjr : j.val ≤ r := le_of_lt (Finset.mem_filter.mp hj).2
      have hσ_ge : σ ⟨r, hr_lt⟩ ≤ σ j := hσ_anti j ⟨r, hr_lt⟩ hjr
      have hsq : thresh ≤ (σ j) ^ 2 :=
        sq_le_sq' (by linarith [hσ_nn ⟨r, hr_lt⟩, hσ_nn j]) hσ_ge
      exact mul_le_mul_of_nonneg_right hsq (ha_nn j)
    have hlo : ∑ j ∈ S_lo, (σ j) ^ 2 * (1 - a j) ≤ thresh * ∑ j ∈ S_lo, (1 - a j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjr : r ≤ j.val := (Finset.mem_filter.mp hj).2
      have hσ_le : σ j ≤ σ ⟨r, hr_lt⟩ := hσ_anti ⟨r, hr_lt⟩ j hjr
      have hsq : (σ j) ^ 2 ≤ thresh :=
        sq_le_sq' (by linarith [hσ_nn ⟨r, hr_lt⟩, hσ_nn j]) hσ_le
      exact mul_le_mul_of_nonneg_right hsq (by linarith [ha_le1 j])
    have hcard_lo : (S_lo.card : ℝ) = (m : ℝ) - (r : ℝ) := by
      have hcard_hi : S_hi.card = r := by
        have hbij : S_hi = Finset.univ.image (fun l : Fin r => (⟨l.val, lt_trans l.isLt hr_lt⟩ : Fin m)) := by
          ext j
          simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hlt; exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
          · rintro ⟨l, rfl⟩; exact l.isLt
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro x₁ x₂ hab
          exact Fin.ext (by simpa using congrArg Fin.val hab)
      have htot := hpart (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        hcard_hi] at htot
      linarith
    have hsum_a : (S_lo.card : ℝ) ≤ ∑ j : Fin m, a j := by
      have ha_sum : ∑ j : Fin m, a j = (m : ℝ) - ∑ j : Fin m, pU j := by
        dsimp [a]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      linarith
    have hdiff_nn : 0 ≤ (∑ j ∈ S_hi, a j) - (∑ j ∈ S_lo, (1 - a j)) := by
      have h1 : ∑ j ∈ S_lo, (1 - a j) = (S_lo.card : ℝ) - ∑ j ∈ S_lo, a j := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 := hpart a
      linarith
    have hkey : ∑ j ∈ S_lo, (σ j) ^ 2 ≤ ∑ j : Fin m, (σ j) ^ 2 * a j := by
      have h1 := hpart (fun j => (σ j) ^ 2 * a j)
      have h2 : ∑ j ∈ S_lo, (σ j) ^ 2 - ∑ j ∈ S_lo, (σ j) ^ 2 * a j =
          ∑ j ∈ S_lo, (σ j) ^ 2 * (1 - a j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hthresh_nn : 0 ≤ thresh := sq_nonneg _
      have hprod_nn : 0 ≤ thresh * ((∑ j ∈ S_hi, a j) - (∑ j ∈ S_lo, (1 - a j))) :=
        mul_nonneg hthresh_nn hdiff_nn
      linarith
    exact le_trans hkey (Finset.sum_le_sum fun j _ => hcol j)

end Formal.Stats.RidgeCapacity
