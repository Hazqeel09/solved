import Mathlib

/-!
# Certified ALO, part 1: softmax calculus (Lemma 1 of `results/certified-alo-multinomial/PROOF.md`)

Along a line `s ↦ z + s a` in logit space we prove the derivative formulas
`d/ds lse = E_π[a]`, `d/ds E_π[b] = b' S a`, `d/ds Var_π(u) = E_π[(u-ū)²(a-ā)]` and the
range-form third-cumulant bound, `S ≤ diag π ≤ (max π) I`, `S ≤ I/2`.

Credit: the pure inequalities `softmax_third_cumulant_bound`, `softmax_hessian_upper_bounds`
(here `third_moment_le_range_mul_var`, `var_upper_bounds`) are ported from
`arah/lean/Arah/CertifiedAlo.lean` (same author, same repository family); everything involving
`HasDerivAt` of the actual softmax is new.
-/

namespace Formal.Stats.CertifiedALO

open Finset Matrix

variable {K : ℕ}

/-- `lse z = log ∑_c exp z_c`. -/
noncomputable def lse (z : Fin K → ℝ) : ℝ := Real.log (∑ c, Real.exp (z c))

/-- `softmax z c = exp z_c / ∑ exp z`. -/
noncomputable def sm (z : Fin K → ℝ) (c : Fin K) : ℝ := Real.exp (z c) / ∑ c', Real.exp (z c')

/-- Mean `E_p[u]`. -/
def expect (p u : Fin K → ℝ) : ℝ := ∑ c, p c * u c

/-- Variance `Var_p(u)`. -/
def pvar (p u : Fin K → ℝ) : ℝ := ∑ c, p c * (u c - expect p u) ^ 2

/-- Third central cross-moment `E_p[(u-ū)²(w-w̄)]`. -/
def pthird (p u w : Fin K → ℝ) : ℝ := ∑ c, p c * (u c - expect p u) ^ 2 * (w c - expect p w)

/-- The line `s ↦ z + s a`. -/
def line (z a : Fin K → ℝ) (s : ℝ) : Fin K → ℝ := fun c => z c + s * a c

/-- The softmax covariance matrix `S = diag π - π π'`. -/
noncomputable def covMat (z : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal (sm z) - Matrix.vecMulVec (sm z) (sm z)

/-- `range(w) = max_c w_c - min_c w_c`. -/
noncomputable def rng (w : Fin K → ℝ) : ℝ := (⨆ c, w c) - ⨅ c, w c

section basic

lemma sm_pos [NeZero K] (z : Fin K → ℝ) (c : Fin K) : 0 < sm z c := by
  unfold sm
  have : 0 < ∑ c', Real.exp (z c') :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨c, Finset.mem_univ c⟩
  positivity

lemma sum_sm [NeZero K] (z : Fin K → ℝ) : ∑ c, sm z c = 1 := by
  unfold sm
  rw [← Finset.sum_div]
  have : 0 < ∑ c', Real.exp (z c') :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨0, Finset.mem_univ _⟩
  exact div_self this.ne'

lemma sm_le_one [NeZero K] (z : Fin K → ℝ) (c : Fin K) : sm z c ≤ 1 := by
  have h := sum_sm z
  have := Finset.single_le_sum (f := sm z) (fun j _ => (sm_pos z j).le) (Finset.mem_univ c)
  linarith

lemma expect_sm_eq [NeZero K] (z u : Fin K → ℝ) :
    expect (sm z) u = (∑ c, Real.exp (z c) * u c) / ∑ c, Real.exp (z c) := by
  unfold expect sm
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => by ring

lemma pvar_eq (p u : Fin K → ℝ) (hp : ∑ c, p c = 1) :
    pvar p u = (∑ c, p c * u c ^ 2) - expect p u ^ 2 := by
  have hexp : pvar p u = (∑ c, p c * (u c) ^ 2) - 2 * expect p u * (∑ c, p c * u c) +
      expect p u ^ 2 * (∑ c, p c) := by
    simp only [pvar, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hexp, hp]
  change _ - 2 * expect p u * expect p u + expect p u ^ 2 * 1 = _
  ring

lemma sum_centered (p u : Fin K → ℝ) (hp : ∑ c, p c = 1) :
    ∑ c, p c * (u c - expect p u) = 0 := by
  have h2 : ∑ c, p c * (u c - expect p u) =
      (∑ c, p c * u c) - expect p u * (∑ c, p c) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [h2, hp]
  change expect p u - expect p u * 1 = 0
  ring

lemma pvar_nonneg (p u : Fin K → ℝ) (hp : ∀ c, 0 ≤ p c) : 0 ≤ pvar p u :=
  Finset.sum_nonneg fun c _ => mul_nonneg (hp c) (sq_nonneg _)

lemma covMat_quad (z a b : Fin K → ℝ) :
    b ⬝ᵥ (covMat z) *ᵥ a = ∑ c, sm z c * b c * a c - expect (sm z) b * expect (sm z) a := by
  unfold covMat expect
  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  have h1 : ∀ c, b c * ∑ c', (if c = c' then sm z c else 0) * a c' = sm z c * b c * a c := by
    intro c
    simp [mul_ite, Finset.sum_ite_eq]
    ring
  have h2 : ∑ c, b c * ∑ c', sm z c * sm z c' * a c' =
      (∑ c, sm z c * b c) * ∑ c', sm z c' * a c' := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  simp only [h1, h2]

/-- `Var_π(u) = u' S u`. -/
lemma pvar_eq_quad [NeZero K] (z u : Fin K → ℝ) :
    pvar (sm z) u = u ⬝ᵥ (covMat z) *ᵥ u := by
  rw [pvar_eq _ _ (sum_sm z), covMat_quad]
  simp only [sq, mul_assoc]

end basic

/-! ### Ported pure inequalities (credit: `arah/lean/Arah/CertifiedAlo.lean`) -/

/-- Lemma 1(a) (range form): `|E_π[(u-ū)²(w-w̄)]| ≤ (wMax - wMin) Var_π(u)`. -/
theorem third_moment_le_range_mul_var (pi u w : Fin K → ℝ) (wMin wMax : ℝ)
    (hpi_nn : ∀ c, 0 ≤ pi c) (hpi_sum : ∑ c, pi c = 1)
    (hw_lo : ∀ c, wMin ≤ w c) (hw_hi : ∀ c, w c ≤ wMax) :
    |pthird pi u w| ≤ (wMax - wMin) * pvar pi u := by
  have hwbar_lo : wMin ≤ expect pi w := by
    calc
      wMin = wMin * ∑ c, pi c := by rw [hpi_sum, mul_one]
      _ = ∑ c, pi c * wMin := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => mul_comm wMin (pi c)
      _ ≤ ∑ c, pi c * w c := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hw_lo c) (hpi_nn c)
  have hwbar_hi : expect pi w ≤ wMax := by
    calc
      expect pi w = ∑ c, pi c * w c := rfl
      _ ≤ ∑ c, pi c * wMax := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hw_hi c) (hpi_nn c)
      _ = wMax * ∑ c, pi c := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => mul_comm (pi c) wMax
      _ = wMax := by rw [hpi_sum, mul_one]
  have habs_w : ∀ c, |w c - expect pi w| ≤ wMax - wMin := by
    intro c
    rw [abs_le]
    constructor <;> linarith [hw_lo c, hw_hi c]
  calc
    |pthird pi u w|
        ≤ ∑ c, |pi c * (u c - expect pi u) ^ 2 * (w c - expect pi w)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c, pi c * (u c - expect pi u) ^ 2 * |w c - expect pi w| := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hpi_nn c) (sq_nonneg _))]
    _ ≤ ∑ c, pi c * (u c - expect pi u) ^ 2 * (wMax - wMin) := by
          refine Finset.sum_le_sum fun c _ => ?_
          exact mul_le_mul_of_nonneg_left (habs_w c) (mul_nonneg (hpi_nn c) (sq_nonneg _))
    _ = (wMax - wMin) * pvar pi u := by
          rw [pvar, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- Lemma 1(b): `Var_π(u) ≤ E_π[u²] ≤ pMax ‖u‖²` and `Var_π(u) ≤ ‖u‖²/2`. -/
theorem var_upper_bounds (pi u : Fin K → ℝ) (pMax : ℝ)
    (hpi_nn : ∀ c, 0 ≤ pi c) (hpi_sum : ∑ c, pi c = 1)
    (hpMax : ∀ c, pi c ≤ pMax) :
    pvar pi u ≤ ∑ c, pi c * (u c) ^ 2 ∧
      pvar pi u ≤ pMax * ∑ c, (u c) ^ 2 ∧
      pvar pi u ≤ (1 / 2 : ℝ) * ∑ c, (u c) ^ 2 := by
  have hvar_eq := pvar_eq pi u hpi_sum
  have hle_diag : pvar pi u ≤ ∑ c, pi c * (u c) ^ 2 := by
    have hsq : 0 ≤ expect pi u ^ 2 := sq_nonneg _
    linarith
  have hle_pmax : pvar pi u ≤ pMax * ∑ c, (u c) ^ 2 := by
    calc
      pvar pi u ≤ ∑ c, pi c * (u c) ^ 2 := hle_diag
      _ ≤ ∑ c, pMax * (u c) ^ 2 := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_right (hpMax c) (sq_nonneg _)
      _ = pMax * ∑ c, (u c) ^ 2 := by rw [← Finset.mul_sum]
  have hle_half : pvar pi u ≤ (1 / 2 : ℝ) * ∑ c, (u c) ^ 2 := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [pvar]
    · have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
        ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      obtain ⟨cMax, _, hMax⟩ := Finset.exists_max_image Finset.univ u hne
      obtain ⟨cMin, _, hMin⟩ := Finset.exists_min_image Finset.univ u hne
      set mid := (u cMax + u cMin) / 2
      have hshift :
          ∑ c, pi c * (u c - mid) ^ 2 = pvar pi u + (expect pi u - mid) ^ 2 := by
        have h1 :
            ∑ c, pi c * (u c - mid) ^ 2 =
              pvar pi u + 2 * (expect pi u - mid) * (∑ c, pi c * (u c - expect pi u)) +
                (expect pi u - mid) ^ 2 * (∑ c, pi c) := by
          simp only [pvar, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [h1, sum_centered pi u hpi_sum, hpi_sum]
        ring
      have hvar_mid : pvar pi u ≤ ∑ c, pi c * (u c - mid) ^ 2 := by
        have hsq : 0 ≤ (expect pi u - mid) ^ 2 := sq_nonneg _
        linarith
      have hpop : ∑ c, pi c * (u c - mid) ^ 2 ≤ (u cMax - u cMin) ^ 2 / 4 := by
        have hterm : ∀ c, (u c - mid) ^ 2 ≤ (u cMax - u cMin) ^ 2 / 4 := by
          intro c
          have h1 : u cMin ≤ u c := hMin c (Finset.mem_univ c)
          have h2 : u c ≤ u cMax := hMax c (Finset.mem_univ c)
          have hid : (u cMax - u cMin) ^ 2 / 4 - (u c - mid) ^ 2 =
              (u cMax - u c) * (u c - u cMin) := by
            simp only [mid]; ring
          nlinarith
        calc
          ∑ c, pi c * (u c - mid) ^ 2
              ≤ ∑ c, pi c * ((u cMax - u cMin) ^ 2 / 4) :=
                Finset.sum_le_sum fun c _ =>
                  mul_le_mul_of_nonneg_left (hterm c) (hpi_nn c)
          _ = ((u cMax - u cMin) ^ 2 / 4) * ∑ c, pi c := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun c _ => mul_comm _ _
          _ = (u cMax - u cMin) ^ 2 / 4 := by rw [hpi_sum, mul_one]
      have hrange_sq : (u cMax - u cMin) ^ 2 ≤ 2 * ∑ c, (u c) ^ 2 := by
        by_cases heq : cMax = cMin
        · rw [heq, sub_self]
          have hnn : 0 ≤ ∑ c, (u c) ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
          nlinarith
        · have hpair : (u cMax) ^ 2 + (u cMin) ^ 2 ≤ ∑ c, (u c) ^ 2 := by
            have hsub : ({cMax, cMin} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun c _ _ => sq_nonneg (u c))
            simpa [Finset.sum_pair heq] using hle
          nlinarith [sq_nonneg (u cMax + u cMin)]
      linarith
  exact ⟨hle_diag, hle_pmax, hle_half⟩


section rangeLemmas

lemma le_ciSup_fin (w : Fin K → ℝ) (c : Fin K) : w c ≤ ⨆ c, w c :=
  le_ciSup (Set.finite_range w).bddAbove c

lemma ciInf_le_fin (w : Fin K → ℝ) (c : Fin K) : ⨅ c, w c ≤ w c :=
  ciInf_le (Set.finite_range w).bddBelow c

lemma sub_le_rng (w : Fin K → ℝ) (c c' : Fin K) : w c - w c' ≤ rng w := by
  unfold rng
  linarith [le_ciSup_fin w c, ciInf_le_fin w c']

lemma rng_nonneg (w : Fin K → ℝ) : 0 ≤ rng w := by
  rcases isEmpty_or_nonempty (Fin K) with h | ⟨⟨c⟩⟩
  · simp [rng]
  · simpa using sub_le_rng w c c

lemma rng_le (w : Fin K → ℝ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ c c', w c - w c' ≤ B) :
    rng w ≤ B := by
  rcases isEmpty_or_nonempty (Fin K) with hK | hK
  · simpa [rng] using hB
  · unfold rng
    have h1 : ⨆ c, w c ≤ B + ⨅ c', w c' := by
      refine ciSup_le fun c => ?_
      have : w c - B ≤ ⨅ c', w c' := le_ciInf fun c' => by linarith [h c c']
      linarith
    linarith

lemma rng_add_smul_le (a b : Fin K → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    rng (fun c => a c + t * b c) ≤ rng a + t * rng b := by
  refine rng_le _ _ (add_nonneg (rng_nonneg a) (mul_nonneg ht (rng_nonneg b))) fun c c' => ?_
  have h1 := sub_le_rng a c c'
  have h2 := sub_le_rng b c c'
  nlinarith

lemma abs_sub_expect_le_rng [NeZero K] (p w : Fin K → ℝ) (hp : ∀ c, 0 ≤ p c)
    (hs : ∑ c, p c = 1) (c : Fin K) : |w c - expect p w| ≤ rng w := by
  have hlo : ⨅ c, w c ≤ expect p w := by
    calc ⨅ c, w c = (⨅ c, w c) * ∑ c, p c := by rw [hs, mul_one]
      _ = ∑ c, p c * ⨅ c, w c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      _ ≤ expect p w := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (ciInf_le_fin w c) (hp c)
  have hhi : expect p w ≤ ⨆ c, w c := by
    calc expect p w ≤ ∑ c, p c * ⨆ c, w c := Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (le_ciSup_fin w c) (hp c)
      _ = (⨆ c, w c) * ∑ c, p c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      _ = ⨆ c, w c := by rw [hs, mul_one]
  rw [abs_le]
  unfold rng
  constructor <;> linarith [le_ciSup_fin w c, ciInf_le_fin w c]

end rangeLemmas

/-! ### Derivatives of the softmax along a line -/

section deriv

variable [NeZero K]

lemma hasDerivAt_Z (z a : Fin K → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∑ c, Real.exp (z c + s * a c))
      (∑ c, Real.exp (z c + s * a c) * a c) s := by
  refine HasDerivAt.fun_sum fun c _ => ?_
  have h1 : HasDerivAt (fun s : ℝ => z c + s * a c) (a c) s := by
    simpa using ((hasDerivAt_id s).mul_const (a c)).const_add (z c)
  simpa using h1.exp

lemma Z_pos (z a : Fin K → ℝ) (s : ℝ) : 0 < ∑ c, Real.exp (z c + s * a c) :=
  Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨0, Finset.mem_univ _⟩

lemma sm_line_apply (z a : Fin K → ℝ) (s : ℝ) (c : Fin K) :
    sm (line z a s) c = Real.exp (z c + s * a c) / ∑ c', Real.exp (z c' + s * a c') := rfl

/-- `d/ds π_c(z + s a) = π_c (a_c - E_π a)`. -/
lemma hasDerivAt_sm_line (z a : Fin K → ℝ) (c : Fin K) (s : ℝ) :
    HasDerivAt (fun s => sm (line z a s) c)
      (sm (line z a s) c * (a c - expect (sm (line z a s)) a)) s := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (z c + s * a c))
      (Real.exp (z c + s * a c) * a c) s := by
    have : HasDerivAt (fun s : ℝ => z c + s * a c) (a c) s := by
      simpa using ((hasDerivAt_id s).mul_const (a c)).const_add (z c)
    simpa using this.exp
  have h2 := h1.div (hasDerivAt_Z z a s) (Z_pos z a s).ne'
  have heq : (fun s => sm (line z a s) c) =
      fun s => Real.exp (z c + s * a c) / ∑ c', Real.exp (z c' + s * a c') := by
    funext s; rfl
  rw [heq]
  convert h2 using 1
  rw [sm_line_apply, expect_sm_eq]
  have hZ := (Z_pos z a s).ne'
  have : ∑ c, Real.exp (line z a s c) * a c = ∑ c, Real.exp (z c + s * a c) * a c := rfl
  rw [this]
  have hZ' : ∑ c, Real.exp (line z a s c) = ∑ c, Real.exp (z c + s * a c) := rfl
  rw [hZ']
  field_simp

/-- `d/ds lse(z + s a) = E_π[a]` (Lemma 1, first derivative). -/
lemma hasDerivAt_lse_line (z a : Fin K → ℝ) (s : ℝ) :
    HasDerivAt (fun s => lse (line z a s)) (expect (sm (line z a s)) a) s := by
  have h := (hasDerivAt_Z z a s).log (Z_pos z a s).ne'
  rw [expect_sm_eq]
  exact h

/-- `d/ds E_{π(z+sa)}[b] = b' S(z+sa) a`. -/
lemma hasDerivAt_expect_line (z a b : Fin K → ℝ) (s : ℝ) :
    HasDerivAt (fun s => expect (sm (line z a s)) b)
      (∑ c, sm (line z a s) c * b c * (a c - expect (sm (line z a s)) a)) s := by
  have h : HasDerivAt (fun s => ∑ c, sm (line z a s) c * b c)
      (∑ c, sm (line z a s) c * (a c - expect (sm (line z a s)) a) * b c) s :=
    HasDerivAt.fun_sum fun c _ => (hasDerivAt_sm_line z a c s).mul_const (b c)
  have e : ∀ c, sm (line z a s) c * (a c - expect (sm (line z a s)) a) * b c =
      sm (line z a s) c * b c * (a c - expect (sm (line z a s)) a) := fun c => by ring
  simp only [e] at h
  exact h

lemma cov_eq_quad (z a b : Fin K → ℝ) (hz : ∑ c, sm z c = 1) :
    ∑ c, sm z c * b c * (a c - expect (sm z) a) = b ⬝ᵥ (covMat z) *ᵥ a := by
  rw [covMat_quad]
  have : ∑ c, sm z c * b c * (a c - expect (sm z) a) =
      ∑ c, sm z c * b c * a c - expect (sm z) a * ∑ c, sm z c * b c := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [this]
  unfold expect
  ring


/-- `d/ds Var_{π(z+sa)}(u) = E_π[(u-ū)²(a-ā)]` (Lemma 1: third derivative). -/
lemma hasDerivAt_pvar_line (z a u : Fin K → ℝ) (s : ℝ) :
    HasDerivAt (fun s => pvar (sm (line z a s)) u) (pthird (sm (line z a s)) u a) s := by
  have hsum : ∀ s, ∑ c, sm (line z a s) c = 1 := fun s => sum_sm _
  have hv : (fun s => pvar (sm (line z a s)) u) =
      fun s => (∑ c, sm (line z a s) c * u c ^ 2) - (expect (sm (line z a s)) u) ^ 2 := by
    funext s; exact pvar_eq _ _ (hsum s)
  rw [hv]
  have h1 : HasDerivAt (fun s => ∑ c, sm (line z a s) c * u c ^ 2)
      (∑ c, sm (line z a s) c * (a c - expect (sm (line z a s)) a) * u c ^ 2) s :=
    HasDerivAt.fun_sum fun c _ => (hasDerivAt_sm_line z a c s).mul_const (u c ^ 2)
  have h2 := (hasDerivAt_expect_line z a u s).pow 2
  have h3 := h1.sub h2
  convert h3 using 1
  have hc := sum_centered (sm (line z a s)) a (hsum s)
  unfold pthird
  have : ∀ c, sm (line z a s) c * (u c - expect (sm (line z a s)) u) ^ 2 *
        (a c - expect (sm (line z a s)) a) =
      sm (line z a s) c * (a c - expect (sm (line z a s)) a) * u c ^ 2
        - 2 * expect (sm (line z a s)) u *
          (sm (line z a s) c * u c * (a c - expect (sm (line z a s)) a))
        + expect (sm (line z a s)) u ^ 2 *
          (sm (line z a s) c * (a c - expect (sm (line z a s)) a)) := fun c => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
  simp

/-- **Lemma 1 (softmax derivatives).** For `z, u, w` in logit space, along the line `s ↦ z + s w`:
`D lse = E_π[w]`; `D² lse(z)[u,u] = Var_π(u) = u' S u` (the derivative in `s` of `E_{π(z+su)}[u]`);
`D³ lse(z)[u,u,w] = E_π[(u-ū)²(w-w̄)]` (the derivative in `s` of `Var_{π(z+sw)}(u)`); and the
range bound `|D³ lse[u,u,w]| ≤ range(w) Var_π(u)`, `S ≤ diag π`, `S ≤ (max π) I`, `S ≤ I/2`
in the Loewner order (as quadratic forms). -/
theorem lemma1_softmax_derivatives (z u w : Fin K → ℝ) :
    (∀ s, HasDerivAt (fun s => lse (line z w s)) (expect (sm (line z w s)) w) s) ∧
    (∀ s, HasDerivAt (fun s => expect (sm (line z u s)) u)
        (pvar (sm (line z u s)) u) s) ∧
    pvar (sm z) u = u ⬝ᵥ (covMat z) *ᵥ u ∧
    (∀ s, HasDerivAt (fun s => pvar (sm (line z w s)) u) (pthird (sm (line z w s)) u w) s) ∧
    |pthird (sm z) u w| ≤ rng w * pvar (sm z) u ∧
    u ⬝ᵥ (covMat z) *ᵥ u ≤ ∑ c, sm z c * u c ^ 2 ∧
    (∀ pMax, (∀ c, sm z c ≤ pMax) → u ⬝ᵥ (covMat z) *ᵥ u ≤ pMax * ∑ c, u c ^ 2) ∧
    u ⬝ᵥ (covMat z) *ᵥ u ≤ (1 / 2 : ℝ) * ∑ c, u c ^ 2 := by
  have hnn : ∀ c, 0 ≤ sm z c := fun c => (sm_pos z c).le
  have hq := pvar_eq_quad z u
  refine ⟨fun s => hasDerivAt_lse_line z w s, fun s => ?_, hq,
    fun s => hasDerivAt_pvar_line z w u s, ?_, ?_, ?_, ?_⟩
  · have := hasDerivAt_expect_line z u u s
    rwa [cov_eq_quad _ _ _ (sum_sm _), ← pvar_eq_quad] at this
  · exact third_moment_le_range_mul_var (sm z) u w _ _ hnn (sum_sm z) (ciInf_le_fin w) (le_ciSup_fin w)
  · rw [← hq]; exact (var_upper_bounds (sm z) u 1 hnn (sum_sm z) (sm_le_one z)).1
  · intro pMax hp; rw [← hq]; exact (var_upper_bounds (sm z) u pMax hnn (sum_sm z) hp).2.1
  · rw [← hq]; exact (var_upper_bounds (sm z) u 1 hnn (sum_sm z) (sm_le_one z)).2.2

end deriv

end Formal.Stats.CertifiedALO
