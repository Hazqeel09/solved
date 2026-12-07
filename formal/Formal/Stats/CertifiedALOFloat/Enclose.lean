import Mathlib
import Formal.Stats.CertifiedALO
import Formal.Stats.CertifiedALOFloat.Gershgorin
import Formal.Stats.CertifiedALOFloat.Exp

/-!
# Certified ALO in floating point, part 3: entrywise enclosures of `S_j`, `H`, `η`-form

Enclosures `plo ≤ softmax ≤ phi` of the softmax values give entrywise enclosures
`|S_j - Sc_j| ≤ Sr_j` of `S_j = diag π_j - π_j π_j'` (all outer factors exact), hence of
`H = ∑ A_j' S_j A_j + Λ` and of `η_B H - A_i' S_i A_i`.
-/

namespace Formal.Stats.CertifiedALOFloat

open Finset Matrix Formal.Stats.CertifiedALO

section vec

lemma encl_sum {ι : Type*} (s : Finset ι) (f c r : ι → ℝ) (h : ∀ j ∈ s, |f j - c j| ≤ r j) :
    |∑ j ∈ s, f j - ∑ j ∈ s, c j| ≤ ∑ j ∈ s, r j := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

lemma encl_mulVec {p q : ℕ} (M Mc Mr : Matrix (Fin p) (Fin q) ℝ)
    (h : ∀ a b, |M a b - Mc a b| ≤ Mr a b) (v : Fin q → ℝ) (a : Fin p) :
    |(M *ᵥ v) a - (Mc *ᵥ v) a| ≤ (Mr *ᵥ fun b => |v b|) a := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h a b) (abs_nonneg _)

lemma encl_mulVec' {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) (v vc vr : Fin q → ℝ)
    (h : ∀ b, |v b - vc b| ≤ vr b) (a : Fin p) :
    |(X *ᵥ v) a - (X *ᵥ vc) a| ≤ (X.map abs *ᵥ vr) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h b) (abs_nonneg _)

lemma dot_le_of_abs {p : ℕ} (v w : Fin p → ℝ) (h : ∀ l, |v l| ≤ w l) :
    v ⬝ᵥ v ≤ ∑ l, w l ^ 2 := by
  simp only [dotProduct]
  refine Finset.sum_le_sum fun l _ => ?_
  have := h l
  nlinarith [abs_nonneg (v l), sq_abs (v l)]

lemma abs_sub_mid_le (lo hi x : ℝ) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    |x - (lo + hi) / 2| ≤ (hi - lo) / 2 := by
  rw [abs_le]; constructor <;> linarith

end vec

section softmaxS

variable {K : ℕ}

/-- Entrywise lower/upper enclosures of `S = diag π - π π'` from `plo ≤ π ≤ phi`, `plo ≥ 0`. -/
def Slo (plo phi : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun c d => if c = d then plo c - phi c ^ 2 else -(phi c * phi d)

def Shi (plo phi : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun c d => if c = d then phi c - plo c ^ 2 else -(plo c * plo d)

noncomputable def Sc (plo phi : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun c d => (Slo plo phi c d + Shi plo phi c d) / 2

noncomputable def Sr (plo phi : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun c d => (Shi plo phi c d - Slo plo phi c d) / 2

lemma covMat_encl (z plo phi : Fin K → ℝ) (hz : ∀ c, plo c ≤ sm z c ∧ sm z c ≤ phi c)
    (h0 : ∀ c, 0 ≤ plo c) (c d : Fin K) :
    |covMat z c d - Sc plo phi c d| ≤ Sr plo phi c d := by
  have hcov : covMat z c d = (if c = d then sm z c else 0) - sm z c * sm z d := by
    simp [covMat, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  have hSc : Sc plo phi c d = (Slo plo phi c d + Shi plo phi c d) / 2 := rfl
  have hSr : Sr plo phi c d = (Shi plo phi c d - Slo plo phi c d) / 2 := rfl
  rw [hSc, hSr]
  refine abs_sub_mid_le _ _ _ ?_ ?_ <;> rw [hcov]
  · by_cases hcd : c = d
    · subst hcd
      have := hz c
      have hp : 0 ≤ sm z c := (this.1.trans' (h0 c))
      have h1 : sm z c ^ 2 ≤ phi c ^ 2 := pow_le_pow_left₀ hp this.2 2
      simp [Slo]; nlinarith
    · have := hz c; have := hz d
      have h1 : sm z c * sm z d ≤ phi c * phi d :=
        mul_le_mul (hz c).2 (hz d).2 ((h0 d).trans (hz d).1) ((h0 c).trans ((hz c).1.trans (hz c).2))
      simp [Slo, hcd]; linarith
  · by_cases hcd : c = d
    · subst hcd
      have := hz c
      have h2 : plo c ^ 2 ≤ sm z c ^ 2 := pow_le_pow_left₀ (h0 c) this.1 2
      simp [Shi]; nlinarith
    · have h1 : plo c * plo d ≤ sm z c * sm z d :=
        mul_le_mul (hz c).1 (hz d).1 (h0 d) ((h0 c).trans (hz c).1)
      simp [Shi, hcd]; linarith

end softmaxS

section Hmat

variable {n m K : ℕ} [NeZero K]

/-- Centre and radius of the entrywise enclosure of `H = ∑ A_j' S_j A_j + Λ`. -/
noncomputable def Hc (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (lam : Fin m → ℝ)
    (plo phi : Fin n → Fin K → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ j, (A j)ᵀ * Sc (plo j) (phi j) * A j + Matrix.diagonal lam

noncomputable def Hr (A : Fin n → Matrix (Fin K) (Fin m) ℝ)
    (plo phi : Fin n → Fin K → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ j, ((A j)ᵀ).map abs * Sr (plo j) (phi j) * (A j).map abs

variable {A : Fin n → Matrix (Fin K) (Fin m) ℝ} {lam : Fin m → ℝ} {φh : Fin m → ℝ}
  {plo phi : Fin n → Fin K → ℝ}

lemma Hfull_encl (hπ : ∀ j c, plo j c ≤ sm (A j *ᵥ φh) c ∧ sm (A j *ᵥ φh) c ≤ phi j c)
    (h0 : ∀ j c, 0 ≤ plo j c) (a b : Fin m) :
    |Hfull A lam φh a b - Hc A lam plo phi a b| ≤ Hr A plo phi a b := by
  have key := encl_sum Finset.univ
    (fun j => ((A j)ᵀ * covMat (A j *ᵥ φh) * A j) a b)
    (fun j => ((A j)ᵀ * Sc (plo j) (phi j) * A j) a b)
    (fun j => (((A j)ᵀ).map abs * Sr (plo j) (phi j) * (A j).map abs) a b)
    (fun j _ => encl_triple (A j)ᵀ (A j) _ _ _
      (fun c d => covMat_encl _ _ _ (hπ j) (h0 j) c d) a b)
  unfold Hfull hessS Hc Hr
  simp only [Matrix.add_apply, Matrix.sum_apply]
  have e : ∀ x y z : ℝ, (x + z) - (y + z) = x - y := fun x y z => by ring
  rw [e]
  exact key

variable (A lam i φh) in
/-- `M_b = η_B H - A_i' S_i A_i`. -/
noncomputable def Mb (i : Fin n) (etaB : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  etaB • Hfull A lam φh - (A i)ᵀ * Si A i φh * A i

noncomputable def Mbc (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (lam : Fin m → ℝ)
    (plo phi : Fin n → Fin K → ℝ) (i : Fin n) (etaB : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  etaB • Hc A lam plo phi - (A i)ᵀ * Sc (plo i) (phi i) * A i

noncomputable def Mbr (A : Fin n → Matrix (Fin K) (Fin m) ℝ)
    (plo phi : Fin n → Fin K → ℝ) (i : Fin n) (etaB : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  |etaB| • Hr A plo phi + ((A i)ᵀ).map abs * Sr (plo i) (phi i) * (A i).map abs

lemma Mb_encl (hπ : ∀ j c, plo j c ≤ sm (A j *ᵥ φh) c ∧ sm (A j *ᵥ φh) c ≤ phi j c)
    (h0 : ∀ j c, 0 ≤ plo j c) (i : Fin n) (etaB : ℝ) (a b : Fin m) :
    |Mb A lam φh i etaB a b - Mbc A lam plo phi i etaB a b| ≤ Mbr A plo phi i etaB a b := by
  have h1 := Hfull_encl (lam := lam) hπ h0 a b
  have h2 := encl_triple (A i)ᵀ (A i) _ _ _ (fun c d => covMat_encl _ _ _ (hπ i) (h0 i) c d) a b
  have e : Mb A lam φh i etaB a b - Mbc A lam plo phi i etaB a b =
      etaB * (Hfull A lam φh a b - Hc A lam plo phi a b) -
        (((A i)ᵀ * covMat (A i *ᵥ φh) * A i) a b -
          ((A i)ᵀ * Sc (plo i) (phi i) * A i) a b) := by
    unfold Mb Mbc Si
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [e]
  unfold Mbr
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ h2)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

lemma Mb_symm (i : Fin n) (etaB : ℝ) : (Mb A lam φh i etaB)ᵀ = Mb A lam φh i etaB := by
  unfold Mb
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Hfull_symm, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have : (Si A i φh)ᵀ = Si A i φh := covMat_symm _
  rw [this]

lemma qf_Mb (i : Fin n) (etaB : ℝ) (x : Fin m → ℝ) :
    x ⬝ᵥ Mb A lam φh i etaB *ᵥ x =
      etaB * qf (Hfull A lam φh) x - (A i *ᵥ x) ⬝ᵥ Si A i φh *ᵥ (A i *ᵥ x) := by
  rw [← quadSi_eq]
  unfold Mb qf
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

lemma eta_le_of_Mb (hH : (Hfull A lam φh).PosDef) (i : Fin n) {etaB : ℝ} (h0 : 0 ≤ etaB)
    (hpsd : ∀ x, 0 ≤ x ⬝ᵥ Mb A lam φh i etaB *ᵥ x) : eta A lam i φh ≤ etaB := by
  unfold eta
  refine Real.iSup_le (fun v => ?_) h0
  have hp := posDef_pos hH v.2
  rw [div_le_iff₀ hp]
  have := hpsd v.1
  rw [qf_Mb] at this
  linarith

end Hmat

end Formal.Stats.CertifiedALOFloat
