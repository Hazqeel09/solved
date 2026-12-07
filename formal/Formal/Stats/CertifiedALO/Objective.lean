import Mathlib
import Formal.Stats.CertifiedALO.Softmax

/-!
# Certified ALO, part 2: the multinomial objective, its derivatives, and the Hessian sandwich

For a sample set `s`, `objS s φ = ∑_{j∈s} (lse(A_j φ) - (A_j φ)_{y_j}) + ½ φ' Λ φ`
(`Λ = diag lam`), with gradient `gradS` and Hessian `hessS`.  The first and second derivatives
along lines are *derived* with `HasDerivAt` from Lemma 1; Lemma 2 (Gronwall sandwich) follows.
-/

namespace Formal.Stats.CertifiedALO

open Finset Matrix

variable {n m K : ℕ} [NeZero K]

/-- Objective `∑_{j∈s} l_j(A_j φ) + ½ φ' diag(lam) φ`, `l_j(z) = lse z - z_{y_j}`. -/
noncomputable def objS (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (y : Fin n → Fin K)
    (lam : Fin m → ℝ) (s : Finset (Fin n)) (φ : Fin m → ℝ) : ℝ :=
  ∑ j ∈ s, (lse (A j *ᵥ φ) - (A j *ᵥ φ) (y j)) + (1 / 2 : ℝ) * ∑ a, lam a * φ a ^ 2

/-- Gradient `∑_{j∈s} A_j' (softmax(A_j φ) - e_{y_j}) + Λ φ`. -/
noncomputable def gradS (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (y : Fin n → Fin K)
    (lam : Fin m → ℝ) (s : Finset (Fin n)) (φ : Fin m → ℝ) : Fin m → ℝ :=
  ∑ j ∈ s, (A j)ᵀ *ᵥ (sm (A j *ᵥ φ) - Pi.single (y j) 1) + fun a => lam a * φ a

/-- Hessian `∑_{j∈s} A_j' S_j(φ) A_j + Λ`. -/
noncomputable def hessS (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (lam : Fin m → ℝ)
    (s : Finset (Fin n)) (φ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ j ∈ s, (A j)ᵀ * covMat (A j *ᵥ φ) * A j + Matrix.diagonal lam

variable (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (y : Fin n → Fin K) (lam : Fin m → ℝ)
  (s : Finset (Fin n))

lemma mulVec_line (j : Fin n) (φ w : Fin m → ℝ) (t : ℝ) :
    A j *ᵥ (φ + t • w) = line (A j *ᵥ φ) (A j *ᵥ w) t := by
  funext c
  simp [line, Matrix.mulVec_add, Matrix.mulVec_smul]

lemma dot_single_one (x : Fin K → ℝ) (c : Fin K) : Pi.single c (1 : ℝ) ⬝ᵥ x = x c := by
  simp [dotProduct, Pi.single_apply]

lemma gradS_dot (φ v : Fin m → ℝ) :
    gradS A y lam s φ ⬝ᵥ v =
      ∑ j ∈ s, (expect (sm (A j *ᵥ φ)) (A j *ᵥ v) - (A j *ᵥ v) (y j)) +
        ∑ a, lam a * φ a * v a := by
  unfold gradS
  rw [add_dotProduct, sum_dotProduct]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
      sub_dotProduct, dot_single_one]
    rfl

lemma hessS_quad (φ v w : Fin m → ℝ) :
    v ⬝ᵥ hessS A lam s φ *ᵥ w =
      ∑ j ∈ s, (A j *ᵥ v) ⬝ᵥ covMat (A j *ᵥ φ) *ᵥ (A j *ᵥ w) + ∑ a, lam a * v a * w a := by
  unfold hessS
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  · simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun a _ => by ring


lemma add_smul_apply' (φ w : Fin m → ℝ) (t : ℝ) (a : Fin m) :
    (φ + t • w) a = φ a + t * w a := by simp

/-- The derivative of the objective along a line is `⟨∇, w⟩`. -/
lemma hasDerivAt_objS_line (φ w : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun t => objS A y lam s (φ + t • w))
      (gradS A y lam s (φ + t • w) ⬝ᵥ w) t := by
  have hA : ∀ j ∈ s, HasDerivAt
      (fun t : ℝ => lse (line (A j *ᵥ φ) (A j *ᵥ w) t) - (A j *ᵥ (φ + t • w)) (y j))
      (expect (sm (line (A j *ᵥ φ) (A j *ᵥ w) t)) (A j *ᵥ w) - (A j *ᵥ w) (y j)) t := by
    intro j _
    have h1 := hasDerivAt_lse_line (A j *ᵥ φ) (A j *ᵥ w) t
    have h2 : HasDerivAt (fun t : ℝ => (A j *ᵥ φ) (y j) + t * (A j *ᵥ w) (y j))
        ((A j *ᵥ w) (y j)) t := by
      simpa using ((hasDerivAt_id t).mul_const ((A j *ᵥ w) (y j))).const_add ((A j *ᵥ φ) (y j))
    have h3 := h1.sub h2
    convert h3 using 1
    funext t
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hP : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ∑ a, lam a * (φ a + t * w a) ^ 2)
      (∑ a, lam a * (φ a + t * w a) * w a) t := by
    have : ∀ a ∈ (Finset.univ : Finset (Fin m)), HasDerivAt
        (fun t : ℝ => lam a * (φ a + t * w a) ^ 2)
        (lam a * (2 * (φ a + t * w a) * w a)) t := by
      intro a _
      have h : HasDerivAt (fun t : ℝ => φ a + t * w a) (w a) t := by
        simpa using ((hasDerivAt_id t).mul_const (w a)).const_add (φ a)
      simpa using (h.pow 2).const_mul (lam a)
    have h2 := (HasDerivAt.fun_sum this).const_mul (1 / 2 : ℝ)
    convert h2 using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hS := HasDerivAt.add (HasDerivAt.fun_sum hA) hP
  have hfun : (fun t => objS A y lam s (φ + t • w)) = fun t =>
      ∑ j ∈ s, (lse (line (A j *ᵥ φ) (A j *ᵥ w) t) - (A j *ᵥ (φ + t • w)) (y j)) +
        (1 / 2 : ℝ) * ∑ a, lam a * (φ a + t * w a) ^ 2 := by
    funext t
    simp only [objS, mulVec_line, add_smul_apply']
  rw [hfun]
  convert hS using 1
  rw [gradS_dot]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_line]

/-- The derivative of `⟨∇ G(φ + t w), v⟩` is `v' D²G(φ + t w) w`. -/
lemma hasDerivAt_gradS_line_dot (φ w v : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun t => gradS A y lam s (φ + t • w) ⬝ᵥ v)
      (v ⬝ᵥ hessS A lam s (φ + t • w) *ᵥ w) t := by
  have hA : ∀ j ∈ s, HasDerivAt
      (fun t : ℝ => expect (sm (line (A j *ᵥ φ) (A j *ᵥ w) t)) (A j *ᵥ v) - (A j *ᵥ v) (y j))
      ((A j *ᵥ v) ⬝ᵥ covMat (line (A j *ᵥ φ) (A j *ᵥ w) t) *ᵥ (A j *ᵥ w)) t := by
    intro j _
    have h1 := hasDerivAt_expect_line (A j *ᵥ φ) (A j *ᵥ w) (A j *ᵥ v) t
    rw [cov_eq_quad _ _ _ (sum_sm _)] at h1
    simpa using h1.sub_const ((A j *ᵥ v) (y j))
  have hP : HasDerivAt (fun t : ℝ => ∑ a, lam a * (φ a + t * w a) * v a)
      (∑ a, lam a * v a * w a) t := by
    have : ∀ a ∈ (Finset.univ : Finset (Fin m)), HasDerivAt
        (fun t : ℝ => lam a * (φ a + t * w a) * v a) (lam a * v a * w a) t := by
      intro a _
      have h : HasDerivAt (fun t : ℝ => φ a + t * w a) (w a) t := by
        simpa using ((hasDerivAt_id t).mul_const (w a)).const_add (φ a)
      have := (h.const_mul (lam a)).mul_const (v a)
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    exact HasDerivAt.fun_sum this
  have hS := HasDerivAt.add (HasDerivAt.fun_sum hA) hP
  have hfun : (fun t => gradS A y lam s (φ + t • w) ⬝ᵥ v) = fun t =>
      ∑ j ∈ s, (expect (sm (line (A j *ᵥ φ) (A j *ᵥ w) t)) (A j *ᵥ v) - (A j *ᵥ v) (y j)) +
        ∑ a, lam a * (φ a + t * w a) * v a := by
    funext t
    rw [gradS_dot]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_line]
  rw [hfun]
  convert hS using 1
  rw [hessS_quad]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_line]



/-- Gronwall sandwich on `[0,1]`: if `|f'| ≤ r f` then `e^{-s r} f(0) ≤ f(s) ≤ e^{s r} f(0)`.
Ported from `hessian_sandwich_gronwall` in `arah/lean/Arah/CertifiedAlo.lean`. -/
theorem hessian_sandwich_gronwall_aux (f f' : ℝ → ℝ) (r : ℝ)
    (hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hf_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f' s| ≤ r * f s) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (-s * r) * f 0 ≤ f s ∧ f s ≤ Real.exp (s * r) * f 0 := by
  intro s hs
  have hanti : AntitoneOn (fun t => Real.exp (-r * t) * f t) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · intro t ht
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
        (hf_deriv t ht).continuousAt).continuousWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      have h1 : HasDerivAt (fun x => Real.exp (-r * x)) (Real.exp (-r * t) * (-r)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r)).exp
      exact (h1.fun_mul (hf_deriv t ht')).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      have h1 : HasDerivAt (fun x => Real.exp (-r * x)) (Real.exp (-r * t) * (-r)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r)).exp
      rw [(h1.fun_mul (hf_deriv t ht')).deriv]
      have hle : f' t ≤ r * f t := (abs_le.mp (hf_lip t ht')).2
      have hexp : 0 ≤ Real.exp (-r * t) := (Real.exp_pos _).le
      nlinarith
  have hmono : MonotoneOn (fun t => Real.exp (r * t) * f t) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · intro t ht
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
        (hf_deriv t ht).continuousAt).continuousWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      have h1 : HasDerivAt (fun x => Real.exp (r * x)) (Real.exp (r * t) * r) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
      exact (h1.fun_mul (hf_deriv t ht')).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      have h1 : HasDerivAt (fun x => Real.exp (r * x)) (Real.exp (r * t) * r) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
      rw [(h1.fun_mul (hf_deriv t ht')).deriv]
      have hge : -(r * f t) ≤ f' t := (abs_le.mp (hf_lip t ht')).1
      have hexp : 0 ≤ Real.exp (r * t) := (Real.exp_pos _).le
      nlinarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, by norm_num⟩
  have hup_raw := hanti h0 hs hs.1
  have hlo_raw := hmono h0 hs hs.1
  simp only [mul_zero, Real.exp_zero, one_mul] at hup_raw hlo_raw
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlo_raw (Real.exp_pos (-s * r)).le
    have hcancel : Real.exp (-s * r) * (Real.exp (r * s) * f s) = f s := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -s * r + r * s = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hup_raw (Real.exp_pos (s * r)).le
    have hcancel : Real.exp (s * r) * (Real.exp (-r * s) * f s) = f s := by
      rw [← mul_assoc, ← Real.exp_add]
      have : s * r + -r * s = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith

/-- `D²G(φ)[w,w]` for the leave-`i`-out objective (sample set `univ.erase i`). -/
noncomputable def hessQ (i : Fin n) (φ w : Fin m → ℝ) : ℝ :=
  w ⬝ᵥ hessS A lam (Finset.univ.erase i) φ *ᵥ w

/-- `r = max_{j ≠ i} range(A_j u)`. -/
noncomputable def maxRng (i : Fin n) (u : Fin m → ℝ) : ℝ :=
  ⨆ j : {j : Fin n // j ≠ i}, rng (A j *ᵥ u)

lemma maxRng_nonneg (i : Fin n) (u : Fin m → ℝ) : 0 ≤ maxRng A i u :=
  Real.iSup_nonneg fun j => rng_nonneg _

lemma rng_le_maxRng (i j : Fin n) (hj : j ≠ i) (u : Fin m → ℝ) :
    rng (A j *ᵥ u) ≤ maxRng A i u :=
  le_ciSup (f := fun j : {j : Fin n // j ≠ i} => rng (A j *ᵥ u))
    (Set.finite_range _).bddAbove ⟨j, hj⟩

lemma maxRng_le (i : Fin n) (u : Fin m → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ j, j ≠ i → rng (A j *ᵥ u) ≤ B) : maxRng A i u ≤ B := by
  unfold maxRng
  rcases isEmpty_or_nonempty {j : Fin n // j ≠ i} with hE | hE
  · simpa using hB
  · exact ciSup_le fun j => h j j.2

lemma hessQ_eq (i : Fin n) (φ w : Fin m → ℝ) :
    hessQ A lam i φ w =
      ∑ j ∈ Finset.univ.erase i, pvar (sm (A j *ᵥ φ)) (A j *ᵥ w) + ∑ a, lam a * w a ^ 2 := by
  unfold hessQ
  rw [hessS_quad]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pvar_eq_quad]
  · exact Finset.sum_congr rfl fun a _ => by ring

lemma hessQ_nonneg (hlam : ∀ a, 0 ≤ lam a) (i : Fin n) (φ w : Fin m → ℝ) :
    0 ≤ hessQ A lam i φ w := by
  rw [hessQ_eq]
  exact add_nonneg (Finset.sum_nonneg fun j _ => pvar_nonneg _ _ fun c => (sm_pos _ c).le)
    (Finset.sum_nonneg fun a _ => mul_nonneg (hlam a) (sq_nonneg _))

/-- **Lemma 2 (Hessian sandwich; range-form self-concordance).** For `φ₀, u, w` and `s ∈ [0,1]`,
`e^{-s r} D²G(φ₀)[w,w] ≤ D²G(φ₀ + s u)[w,w] ≤ e^{s r} D²G(φ₀)[w,w]`, with `r = max_{j≠i} range(A_j u)`.
The Gronwall step is ported from `arah/lean/Arah/CertifiedAlo.lean` (`hessian_sandwich_gronwall`);
the differential inequality `|f'| ≤ r f` is derived from the actual softmax. -/
theorem lemma2_hessian_sandwich (hlam : ∀ a, 0 ≤ lam a) (i : Fin n) (φ₀ u w : Fin m → ℝ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (-t * maxRng A i u) * hessQ A lam i φ₀ w ≤ hessQ A lam i (φ₀ + t • u) w ∧
      hessQ A lam i (φ₀ + t • u) w ≤ Real.exp (t * maxRng A i u) * hessQ A lam i φ₀ w := by
  set r := maxRng A i u with hr
  set S := Finset.univ.erase i with hS
  let f : ℝ → ℝ := fun t =>
    ∑ j ∈ S, pvar (sm (line (A j *ᵥ φ₀) (A j *ᵥ u) t)) (A j *ᵥ w) + ∑ a, lam a * w a ^ 2
  let f' : ℝ → ℝ := fun t =>
    ∑ j ∈ S, pthird (sm (line (A j *ᵥ φ₀) (A j *ᵥ u) t)) (A j *ᵥ w) (A j *ᵥ u)
  have hf : ∀ t, hessQ A lam i (φ₀ + t • u) w = f t := by
    intro t
    rw [hessQ_eq]
    simp only [f, mulVec_line]
    rfl
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t _
    exact (HasDerivAt.fun_sum (u := S) fun j _ =>
      hasDerivAt_pvar_line (A j *ᵥ φ₀) (A j *ᵥ u) (A j *ᵥ w) t).add_const (∑ a, lam a * w a ^ 2)
  have hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f' t| ≤ r * f t := by
    intro t _
    have hnn : ∀ j ∈ S, 0 ≤ pvar (sm (line (A j *ᵥ φ₀) (A j *ᵥ u) t)) (A j *ᵥ w) :=
      fun j _ => pvar_nonneg _ _ fun c => (sm_pos _ c).le
    have hP : 0 ≤ ∑ a, lam a * w a ^ 2 :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hlam a) (sq_nonneg _)
    have hr0 : 0 ≤ r := maxRng_nonneg A i u
    calc |f' t| ≤ ∑ j ∈ S, |pthird (sm (line (A j *ᵥ φ₀) (A j *ᵥ u) t)) (A j *ᵥ w) (A j *ᵥ u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ S, r * pvar (sm (line (A j *ᵥ φ₀) (A j *ᵥ u) t)) (A j *ᵥ w) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have h1 : |pthird (sm (line (A j *ᵥ φ₀) (A j *ᵥ u) t)) (A j *ᵥ w) (A j *ᵥ u)| ≤
              rng (A j *ᵥ u) * pvar (sm (line (A j *ᵥ φ₀) (A j *ᵥ u) t)) (A j *ᵥ w) :=
            third_moment_le_range_mul_var _ _ _ _ _ (fun c => (sm_pos _ c).le) (sum_sm _)
              (ciInf_le_fin _) (le_ciSup_fin _)
          exact h1.trans (mul_le_mul_of_nonneg_right (rng_le_maxRng A i j hji u) (hnn j hj))
      _ = r * ∑ j ∈ S, pvar (sm (line (A j *ᵥ φ₀) (A j *ᵥ u) t)) (A j *ᵥ w) := by
          rw [Finset.mul_sum]
      _ ≤ r * f t := by
          apply mul_le_mul_of_nonneg_left _ hr0
          simp only [f]; linarith
  intro t ht
  have := hessian_sandwich_gronwall_aux f f' r hderiv hlip t ht
  rw [hf t]
  have h0 : hessQ A lam i φ₀ w = f 0 := by
    have := hf 0
    simpa using this
  rw [h0]
  exact this


/-- Along every line the objective has second derivative `w' D²G w`. -/
lemma deriv2_objS_line (x w : Fin m → ℝ) (t : ℝ) :
    deriv^[2] (fun t => objS A y lam s (x + t • w)) t = w ⬝ᵥ hessS A lam s (x + t • w) *ᵥ w := by
  have h1 : deriv (fun t : ℝ => objS A y lam s (x + t • w)) =
      fun t => gradS A y lam s (x + t • w) ⬝ᵥ w := by
    funext t; exact (hasDerivAt_objS_line A y lam s x w t).deriv
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
  rw [h1]
  exact (hasDerivAt_gradS_line_dot A y lam s x w w t).deriv

/-- A uniformly positive-definite Hessian makes the objective strictly convex. -/
theorem strictConvexOn_objS
    (hpos : ∀ φ w : Fin m → ℝ, w ≠ 0 → 0 < w ⬝ᵥ hessS A lam s φ *ᵥ w) :
    StrictConvexOn ℝ Set.univ (objS A y lam s) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ z _ hxz a b ha hb hab
  set w := z - x with hw
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hxz.symm
  have hψ : StrictConvexOn ℝ Set.univ (fun t : ℝ => objS A y lam s (x + t • w)) := by
    refine strictConvexOn_of_deriv2_pos' convex_univ ?_ fun t _ => ?_
    · exact (continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_objS_line A y lam s x w t).continuousAt).continuousOn
    · rw [deriv2_objS_line]; exact hpos _ _ hw0
  have h := hψ.2 (Set.mem_univ 0) (Set.mem_univ 1) (by norm_num : (0 : ℝ) ≠ 1) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_smul, add_zero, one_smul] at h
  have e : x + b • (z - x) = a • x + b • z := by
    have : a = 1 - b := by linarith
    subst this
    simp only [smul_sub, sub_smul, one_smul]; abel
  have h' : objS A y lam s (x + b • (z - x)) < a * objS A y lam s x + b * objS A y lam s z := by
    simpa [hw] using h
  rwa [e] at h'

end Formal.Stats.CertifiedALO
