import Mathlib
import Formal.Stats.RidgeCapacity

/-!
# Eckart–Young–Mirsky Theorem in the Frobenius (Hilbert–Schmidt) Norm

Let `E`, `F` be finite-dimensional real inner-product spaces and `T : E →ₗ[ℝ] F`.  The
Hilbert–Schmidt squared norm of `M : E →ₗ[ℝ] F` is `∑ᵢ ‖M (b i)‖²` for an orthonormal basis `b`
of `E` (it does not depend on `b`; for `E = ℝⁿ`, `F = ℝᵐ` and the standard basis it is the
squared Frobenius norm of the matrix of `M`).  With `σ_j = T.singularValues j` (Mathlib's
`LinearMap.singularValues`: square roots of the eigenvalues of `T† T`, descending) we prove:

* `eym_lower_bound`: every `S` with `rank S ≤ r` has `‖T - S‖²_HS ≥ ∑_{j ≥ r} σ_j²`;
* `eym_attained`: some `S` with `rank S ≤ r` (a truncated SVD) attains equality;
* `eym_min_value`: hence the minimum of `‖T - S‖²_HS` over `rank S ≤ r` is `∑_{j ≥ r} σ_j²`;
* `eym_matrix`: the same statement for real matrices with `∑ᵢⱼ (A i j - B i j)²`.

References: Eckart–Young 1936 (Psychometrika 1, 211–218); Mirsky 1960 (Quart. J. Math. 11, 50–59);
Horn–Johnson, *Matrix Analysis*, 2nd ed., Thm 7.4.9.1 (Frobenius case).  The reduction below to
the existing `RidgeCapacity.rank_floor_orthonormal_targets` (Bessel + rearrangement) uses the SVD from Mathlib.
-/

open scoped BigOperators InnerProductSpace
open Finset Module

namespace Formal.Stats.EckartYoung

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Hilbert–Schmidt squared norm of `M` computed in the orthonormal basis `b` of `E`. -/
noncomputable def hsSq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (M : E →ₗ[ℝ] F) : ℝ :=
  ∑ i, ‖M (b i)‖ ^ 2

/-- The Hilbert–Schmidt squared norm does not depend on the orthonormal basis:
it equals `∑ₖ ‖M† (f k)‖²` for any orthonormal basis `f` of `F`. -/
theorem hsSq_eq_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F) (M : E →ₗ[ℝ] F) :
    hsSq b M = ∑ k, ‖LinearMap.adjoint M (f k)‖ ^ 2 := by
  unfold hsSq
  have h1 : ∀ i, ‖M (b i)‖ ^ 2 = ∑ k, (⟪f k, M (b i)⟫_ℝ) ^ 2 := by
    intro i
    rw [← f.sum_sq_norm_inner_right (M (b i))]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  have h2 : ∀ k, ‖LinearMap.adjoint M (f k)‖ ^ 2 = ∑ i, (⟪b i, LinearMap.adjoint M (f k)⟫_ℝ) ^ 2 := by
    intro k
    rw [← b.sum_sq_norm_inner_right (LinearMap.adjoint M (f k))]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.adjoint_inner_right, real_inner_comm]

theorem hsSq_basis_indep {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : OrthonormalBasis ι ℝ E) (b' : OrthonormalBasis ι' ℝ E) (M : E →ₗ[ℝ] F) :
    hsSq b M = hsSq b' M := by
  rw [hsSq_eq_adjoint b (stdOrthonormalBasis ℝ F), hsSq_eq_adjoint b' (stdOrthonormalBasis ℝ F)]


section SVD

variable (T : E →ₗ[ℝ] F)

/-- The orthonormal eigenbasis of `T† T` (right singular vectors of `T`), ordered by descending
eigenvalue. -/
noncomputable def svdBasis : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

theorem svd_inner (i j : Fin (finrank ℝ E)) :
    ⟪T (svdBasis T i), T (svdBasis T j)⟫_ℝ =
      if i = j then T.singularValues i ^ 2 else 0 := by
  have hev : LinearMap.adjoint T (T (svdBasis T i)) =
      (T.isSymmetric_adjoint_comp_self.eigenvalues rfl i : ℝ) • svdBasis T i :=
    T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i
  rw [← LinearMap.adjoint_inner_left, hev, inner_smul_left]
  have horth := orthonormal_iff_ite.mp (svdBasis T).orthonormal i j
  simp only [conj_trivial]
  rw [show (⟪svdBasis T i, svdBasis T j⟫_ℝ) = if i = j then 1 else 0 from by
    simpa using horth, ← T.sq_singularValues_fin rfl i]
  split_ifs <;> simp

theorem svd_norm_sq (i : Fin (finrank ℝ E)) :
    ‖T (svdBasis T i)‖ ^ 2 = T.singularValues i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, svd_inner]; simp

end SVD


section LowerBound

/-- Tail sum `∑_{j = r}^{n-1} σ_j²` of squared singular values of `T`, `n = dim E`. -/
noncomputable def tailSq (T : E →ₗ[ℝ] F) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico r (finrank ℝ E), T.singularValues j ^ 2

/-- **Eckart–Young–Mirsky, lower bound (Hilbert–Schmidt/Frobenius norm).**
For every linear `S : E →ₗ F` of rank `≤ r` and every orthonormal basis `b` of `E`,
`∑_{j ≥ r} σ_j(T)² ≤ ‖T - S‖²_HS`. -/
theorem eym_lower_bound {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T S : E →ₗ[ℝ] F) (r : ℕ) (hS : finrank ℝ S.range ≤ r) :
    tailSq T r ≤ hsSq b (T - S) := by
  classical
  rw [hsSq_basis_indep b (svdBasis T)]
  unfold hsSq tailSq
  have hnn : ∀ i : Fin (finrank ℝ E), 0 ≤ ‖((T - S) (svdBasis T i))‖ ^ 2 := fun i => sq_nonneg _
  have hKn : finrank ℝ T.range ≤ finrank ℝ E := LinearMap.finrank_range_le T
  have hzero : ∀ j, finrank ℝ T.range ≤ j → T.singularValues j = 0 := fun j hj =>
    T.singularValues_eq_zero_iff_le_finrank_range.mpr hj
  -- orthonormal basis of the range of S
  let e0 := stdOrthonormalBasis ℝ S.range
  set d := finrank ℝ S.range with hd
  by_cases hdK : finrank ℝ T.range ≤ d
  · have : ∑ j ∈ Finset.Ico r (finrank ℝ E), T.singularValues j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [hzero j (le_trans hdK (le_trans hS (Finset.mem_Ico.mp hj).1))]; ring
    rw [this]; exact Finset.sum_nonneg fun i _ => hnn i
  · push Not at hdK
    set K := finrank ℝ T.range with hK
    have hσpos : ∀ j : Fin K, 0 < T.singularValues j :=
      fun j => T.singularValues_pos_iff_lt_finrank_range.mpr j.isLt
    have hσnorm : ∀ i : Fin (finrank ℝ E), ‖T (svdBasis T i)‖ = T.singularValues i := by
      intro i
      have h := svd_norm_sq T i
      exact (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp h
    let v := svdBasis T
    let u : Fin K → F := fun j => (T.singularValues j)⁻¹ • T (v (Fin.castLE hKn j))
    have hsu : ∀ j : Fin K, T.singularValues j • u j = T (v (Fin.castLE hKn j)) := by
      intro j
      simp only [u]
      rw [smul_inv_smul₀ (hσpos j).ne']
    have hu_norm : ∀ j, ‖u j‖ = 1 := by
      intro j
      simp only [u]
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hσpos j)]
      have := hσnorm (Fin.castLE hKn j)
      simp only [Fin.val_castLE] at this
      rw [this]; exact inv_mul_cancel₀ (hσpos j).ne'
    have hu_orth : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = 0 := by
      intro i j hij
      simp only [u]
      rw [inner_smul_left, inner_smul_right, svd_inner]
      have : Fin.castLE hKn i ≠ Fin.castLE hKn j := fun h => hij (Fin.castLE_injective hKn h)
      simp [this]
    let e : Fin d → F := fun l => (e0 l : F)
    have he_norm : ∀ l, ‖e l‖ = 1 := fun l => by
      exact (Submodule.norm_coe (e0 l)).trans (e0.orthonormal.1 l)
    have he_orth : ∀ l₁ l₂, l₁ ≠ l₂ → ⟪e l₁, e l₂⟫_ℝ = 0 := fun l₁ l₂ h => by
      have := e0.orthonormal.2 h
      simpa [e] using this
    let c : Fin K → Fin d → ℝ := fun j l => ⟪e l, S (v (Fin.castLE hKn j))⟫_ℝ
    have hyhat : ∀ j : Fin K, ∑ l : Fin d, c j l • e l = S (v (Fin.castLE hKn j)) := by
      intro j
      have h := e0.sum_repr' (⟨S (v (Fin.castLE hKn j)), LinearMap.mem_range_self _ _⟩ : S.range)
      have := congrArg (fun x : S.range => (x : F)) h
      simpa [c, e] using this
    have hfloor := Formal.Stats.RidgeCapacity.rank_floor_orthonormal_targets (E := F) (m := K) (r := d)
      hdK.le u hu_norm hu_orth (fun j => T.singularValues j) (fun j => T.singularValues_nonneg j)
      (fun i j h => T.singularValues_antitone h) e he_norm he_orth c
    -- left side
    have hL : ∑ j ∈ Finset.Ico r (finrank ℝ E), T.singularValues j ^ 2 ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin K => d ≤ j.val), T.singularValues j ^ 2 := by
      have h1 : ∑ j ∈ Finset.Ico r (finrank ℝ E), T.singularValues j ^ 2 =
          ∑ j ∈ Finset.Ico r K, T.singularValues j ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.Ico_subset_Ico_right hKn) fun j hj hjn => ?_
        have : K ≤ j := by
          by_contra hlt
          push Not at hlt
          exact hjn (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hlt⟩)
        rw [hzero j this]; ring
      have h2 : ∑ j ∈ Finset.Ico r K, T.singularValues j ^ 2 ≤
          ∑ j ∈ Finset.Ico d K, T.singularValues j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hS)
          fun j _ _ => sq_nonneg _
      have h3 : ∑ j ∈ Finset.univ.filter (fun j : Fin K => d ≤ j.val), T.singularValues j ^ 2 =
          ∑ j ∈ Finset.Ico d K, T.singularValues j ^ 2 := by
        rw [Finset.sum_filter]
        have := Fin.sum_univ_eq_sum_range
          (fun j : ℕ => if d ≤ j then T.singularValues j ^ 2 else 0) K
        rw [this, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp [and_comm]
      linarith
    -- right side
    have hR : ∑ j : Fin K, ‖T.singularValues j • u j - ∑ l : Fin d, c j l • e l‖ ^ 2 ≤
        ∑ i : Fin (finrank ℝ E), ‖((T - S) (v i))‖ ^ 2 := by
      have h1 : ∑ j : Fin K, ‖T.singularValues j • u j - ∑ l : Fin d, c j l • e l‖ ^ 2 =
          ∑ j : Fin K, ‖((T - S) (v (Fin.castLE hKn j)))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsu, hyhat, LinearMap.sub_apply]
      rw [h1]
      have h2 := Finset.sum_map Finset.univ ⟨Fin.castLE hKn, Fin.castLE_injective hKn⟩
        (fun i : Fin (finrank ℝ E) => ‖((T - S) (v i))‖ ^ 2)
      simp only [Function.Embedding.coeFn_mk] at h2
      rw [← h2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hnn i
    exact le_trans hL (le_trans hfloor hR)

end LowerBound


section Attained

/-- **Eckart–Young–Mirsky, attainment (existential).** Some `S` (constructed in the proof as the truncated SVD `∑_{j < r} ⟪v_j, ·⟫ T v_j`)
has rank `≤ r` and `‖T - S‖²_HS = ∑_{j ≥ r} σ_j²`. -/
theorem eym_attained {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : E →ₗ[ℝ] F) (r : ℕ) :
    ∃ S : E →ₗ[ℝ] F, finrank ℝ S.range ≤ r ∧ hsSq b (T - S) = tailSq T r := by
  classical
  let v := svdBasis T
  let J : Finset (Fin (finrank ℝ E)) := Finset.univ.filter fun j => j.val < r
  let S : E →ₗ[ℝ] F := ∑ j ∈ J, (innerₛₗ ℝ (v j)).smulRight (T (v j))
  have hSv : ∀ i, S (v i) = if i.val < r then T (v i) else 0 := by
    intro i
    simp only [S, LinearMap.sum_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply]
    have h : ∀ j, ⟪v j, v i⟫_ℝ = if j = i then 1 else 0 := fun j =>
      orthonormal_iff_ite.mp v.orthonormal j i
    simp_rw [h, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq']
    simp [J]
  refine ⟨S, ?_, ?_⟩
  · have hcard : J.card ≤ r := by
      have hinj : Set.InjOn (fun j : Fin (finrank ℝ E) => j.val) (J : Set (Fin (finrank ℝ E))) :=
        fun a _ b _ h => Fin.ext h
      calc J.card = (J.image fun j : Fin (finrank ℝ E) => j.val).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range r).card := Finset.card_le_card (by
            intro x hx
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        _ = r := Finset.card_range r
    have hrange : S.range ≤ Submodule.span ℝ (↑(J.image fun j => T (v j)) : Set F) := by
      rintro _ ⟨x, rfl⟩
      simp only [S, LinearMap.sum_apply, LinearMap.smulRight_apply]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj)
    calc finrank ℝ S.range ≤ finrank ℝ (Submodule.span ℝ (↑(J.image fun j => T (v j)) : Set F)) :=
          Submodule.finrank_mono hrange
      _ ≤ (J.image fun j => T (v j)).card := finrank_span_finset_le_card _
      _ ≤ J.card := Finset.card_image_le
      _ ≤ r := hcard
  · rw [hsSq_basis_indep b v]
    unfold hsSq tailSq
    have h1 : ∀ i : Fin (finrank ℝ E), ‖((T - S) (v i))‖ ^ 2 =
        if i.val < r then 0 else T.singularValues i ^ 2 := by
      intro i
      rw [LinearMap.sub_apply, hSv]
      by_cases hi : i.val < r
      · simp [hi]
      · simp [hi]; exact svd_norm_sq T i
    simp_rw [h1]
    have := Fin.sum_univ_eq_sum_range
      (fun j : ℕ => if j < r then 0 else T.singularValues j ^ 2) (finrank ℝ E)
    rw [this]
    have h2 : ∀ j : ℕ, (if j < r then (0 : ℝ) else T.singularValues j ^ 2) =
        if r ≤ j then T.singularValues j ^ 2 else 0 := by
      intro j
      by_cases h : j < r
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    simp_rw [h2]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp [and_comm]

/-- **Eckart–Young–Mirsky.**  `min { ‖T - S‖²_HS : rank S ≤ r } = ∑_{j ≥ r} σ_j(T)²`:
the bound holds for every competitor and is attained. -/
theorem eym_min_value {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : E →ₗ[ℝ] F) (r : ℕ) :
    (∀ S : E →ₗ[ℝ] F, finrank ℝ S.range ≤ r → tailSq T r ≤ hsSq b (T - S)) ∧
      ∃ S : E →ₗ[ℝ] F, finrank ℝ S.range ≤ r ∧ hsSq b (T - S) = tailSq T r :=
  ⟨fun S hS => eym_lower_bound b T S r hS, eym_attained b T r⟩

/-- The Hilbert–Schmidt (Frobenius) squared norm is the sum of all squared singular values. -/
theorem hsSq_eq_sum_singularValues {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : E →ₗ[ℝ] F) : hsSq b T = tailSq T 0 := by
  obtain ⟨S, hS, hEq⟩ := eym_attained b T 0
  have hS0 : S = 0 := by
    have : finrank ℝ S.range = 0 := Nat.le_zero.mp hS
    have hbot : S.range = ⊥ := Submodule.finrank_eq_zero.mp this
    exact LinearMap.range_eq_bot.mp hbot
  subst hS0
  simpa using hEq

end Attained


section MatrixForm

open Matrix

/-- For real matrices, `hsSq` in the standard basis is the squared Frobenius norm
`∑ᵢ ∑ⱼ (M i j)²`. -/
theorem hsSq_matrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    hsSq (EuclideanSpace.basisFun (Fin n) ℝ) (Matrix.toEuclideanLin M) =
      ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 := by
  unfold hsSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply, Pi.single_apply]

theorem rank_eq_finrank_range_euclidean {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    B.rank = finrank ℝ (Matrix.toEuclideanLin B).range := by
  rw [Matrix.rank_eq_finrank_range_toLin B (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  rfl

/-- **Eckart–Young–Mirsky for real matrices (Frobenius norm).**  Let `A` be an `m × n` real
matrix with singular values `σ_j = singularValues (toEuclideanLin A) j` (descending).  Then every
`B` of rank `≤ r` satisfies `∑_{j ≥ r} σ_j² ≤ ∑ᵢⱼ (A i j - B i j)²`, and some `B` of rank `≤ r`
(the truncated SVD of `A`) attains equality. -/
theorem eym_matrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    (∀ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ r →
      tailSq (Matrix.toEuclideanLin A) r ≤ ∑ i : Fin m, ∑ j : Fin n, (A i j - B i j) ^ 2) ∧
    ∃ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ r ∧
      ∑ i : Fin m, ∑ j : Fin n, (A i j - B i j) ^ 2 = tailSq (Matrix.toEuclideanLin A) r := by
  have hfro : ∀ B : Matrix (Fin m) (Fin n) ℝ,
      ∑ i : Fin m, ∑ j : Fin n, (A i j - B i j) ^ 2 =
        hsSq (EuclideanSpace.basisFun (Fin n) ℝ)
          (Matrix.toEuclideanLin A - Matrix.toEuclideanLin B) := by
    intro B
    rw [← map_sub, hsSq_matrix]
    simp
  refine ⟨fun B hB => ?_, ?_⟩
  · rw [hfro]
    exact eym_lower_bound _ _ _ r (by rw [← rank_eq_finrank_range_euclidean]; exact hB)
  · obtain ⟨S, hS, hEq⟩ := eym_attained (EuclideanSpace.basisFun (Fin n) ℝ)
      (Matrix.toEuclideanLin A) r
    refine ⟨Matrix.toEuclideanLin.symm S, ?_, ?_⟩
    · rw [rank_eq_finrank_range_euclidean, LinearEquiv.apply_symm_apply]; exact hS
    · rw [hfro, LinearEquiv.apply_symm_apply]; exact hEq

end MatrixForm

end Formal.Stats.EckartYoung
