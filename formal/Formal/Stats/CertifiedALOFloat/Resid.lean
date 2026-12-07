import Mathlib
import Formal.Stats.CertifiedALO
import Formal.Stats.CertifiedALOFloat.Gershgorin
import Formal.Stats.CertifiedALOFloat.Exp
import Formal.Stats.CertifiedALOFloat.Enclose
import Formal.Stats.CertifiedALOFloat.Bounds

/-!
# Certified ALO in floating point, part 5: enclosures of the residual and of `ĝ`

`rcen`/`rrad` enclose `r = N d~ - A_i' g_i` entrywise (the exact residual of the floating-point
Newton direction `d~`); `gcen`/`grad` enclose the exact gradient `ĝ = ∇G(φ~)` at the exact ALO
point, from softmax enclosures at `φ~` and a coordinate box for `φ~`.
-/

namespace Formal.Stats.CertifiedALOFloat

open Finset Matrix Formal.Stats.CertifiedALO

variable {n m K : ℕ} [NeZero K] {A : Fin n → Matrix (Fin K) (Fin m) ℝ} {y : Fin n → Fin K}
  {lam : Fin m → ℝ} {i : Fin n} {φh : Fin m → ℝ}

noncomputable def rcen (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (lam : Fin m → ℝ) (y : Fin n → Fin K)
    (i : Fin n) (plo phi : Fin n → Fin K → ℝ) (dt : Fin m → ℝ) : Fin m → ℝ :=
  Hc A lam plo phi *ᵥ dt - (A i)ᵀ *ᵥ (Sc (plo i) (phi i) *ᵥ (A i *ᵥ dt)) -
    (A i)ᵀ *ᵥ (fun c => (plo i c + phi i c) / 2 - (Pi.single (y i) (1 : ℝ) : Fin K → ℝ) c)

noncomputable def rrad (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (i : Fin n)
    (plo phi : Fin n → Fin K → ℝ) (dt : Fin m → ℝ) : Fin m → ℝ :=
  Hr A plo phi *ᵥ (fun b => |dt b|) +
    ((A i)ᵀ).map abs *ᵥ (Sr (plo i) (phi i) *ᵥ fun d => |(A i *ᵥ dt) d|) +
    ((A i)ᵀ).map abs *ᵥ (fun c => (phi i c - plo i c) / 2)

lemma r_encl {plo phi : Fin n → Fin K → ℝ}
    (hπ : ∀ j c, plo j c ≤ sm (A j *ᵥ φh) c ∧ sm (A j *ᵥ φh) c ≤ phi j c)
    (h0 : ∀ j c, 0 ≤ plo j c) (dt : Fin m → ℝ) (a : Fin m) :
    |(Nmat A lam i φh *ᵥ dt - (A i)ᵀ *ᵥ gi A y i φh) a - rcen A lam y i plo phi dt a| ≤
      rrad A i plo phi dt a := by
  have t1 := encl_mulVec (Hfull A lam φh) (Hc A lam plo phi) (Hr A plo phi)
    (fun a b => Hfull_encl hπ h0 a b) dt a
  have hsc : ∀ b, |(Si A i φh *ᵥ (A i *ᵥ dt)) b - (Sc (plo i) (phi i) *ᵥ (A i *ᵥ dt)) b| ≤
      (Sr (plo i) (phi i) *ᵥ fun d => |(A i *ᵥ dt) d|) b :=
    fun b => encl_mulVec (Si A i φh) (Sc (plo i) (phi i)) (Sr (plo i) (phi i))
      (fun c d => covMat_encl _ _ _ (hπ i) (h0 i) c d) (A i *ᵥ dt) b
  have t2 := encl_mulVec' (A i)ᵀ _ _ _ hsc a
  have hg : ∀ c, |gi A y i φh c - ((plo i c + phi i c) / 2 - (Pi.single (y i) (1 : ℝ) : Fin K → ℝ) c)| ≤
      (phi i c - plo i c) / 2 := by
    intro c
    have := abs_sub_mid_le (plo i c) (phi i c) _ (hπ i c).1 (hπ i c).2
    unfold gi
    simpa [sub_sub_sub_cancel_right] using this
  have t3 := encl_mulVec' (A i)ᵀ _ _ _ hg a
  rw [Nmat_mulVec]
  unfold rcen rrad
  simp only [Pi.sub_apply, Pi.add_apply]
  obtain ⟨a1, a2⟩ := abs_le.mp t1
  obtain ⟨b1, b2⟩ := abs_le.mp t2
  obtain ⟨c1, c2⟩ := abs_le.mp t3
  rw [abs_le]
  constructor <;> linarith

/-- Centre and radius of the enclosure of `ĝ`. -/
noncomputable def gcen (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (lam : Fin m → ℝ) (y : Fin n → Fin K)
    (i : Fin n) (plo1 phi1 : Fin n → Fin K → ℝ) (φc : Fin m → ℝ) : Fin m → ℝ :=
  ∑ j ∈ Finset.univ.erase i, (A j)ᵀ *ᵥ (fun c => (plo1 j c + phi1 j c) / 2 - (Pi.single (y j) (1 : ℝ) : Fin K → ℝ) c) +
    fun a => lam a * φc a

noncomputable def grad (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (lam : Fin m → ℝ) (i : Fin n)
    (plo1 phi1 : Fin n → Fin K → ℝ) (nuC : Fin m → ℝ) (εp : ℝ) : Fin m → ℝ :=
  ∑ j ∈ Finset.univ.erase i, ((A j)ᵀ).map abs *ᵥ (fun c => (phi1 j c - plo1 j c) / 2) +
    fun a => |lam a| * (nuC a * εp)

lemma g_encl {plo1 phi1 : Fin n → Fin K → ℝ} {φc : Fin m → ℝ} {nuC : Fin m → ℝ} {εp : ℝ}
    (hπ : ∀ j, j ≠ i → ∀ c, plo1 j c ≤ sm (A j *ᵥ phiT A y lam i φh) c ∧
      sm (A j *ᵥ phiT A y lam i φh) c ≤ phi1 j c)
    (hbox : ∀ a, |phiT A y lam i φh a - φc a| ≤ nuC a * εp) (a : Fin m) :
    |ghat A y lam i φh a - gcen A lam y i plo1 phi1 φc a| ≤ grad A lam i plo1 phi1 nuC εp a := by
  unfold ghat gradS gcen grad
  simp only [Pi.add_apply, Finset.sum_apply]
  have e : ∀ x y z w : ℝ, (x + y) - (z + w) = (x - z) + (y - w) := fun x y z w => by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine encl_sum _ _ _ _ (fun j hj => ?_)
    have hj' : j ≠ i := (Finset.mem_erase.mp hj).1
    have := encl_mulVec' (A j)ᵀ (sm (A j *ᵥ phiT A y lam i φh) - Pi.single (y j) 1)
      (fun c => (plo1 j c + phi1 j c) / 2 - (Pi.single (y j) (1 : ℝ) : Fin K → ℝ) c)
      (fun c => (phi1 j c - plo1 j c) / 2) (fun c => by
        have := abs_sub_mid_le (plo1 j c) (phi1 j c) _ (hπ j hj' c).1 (hπ j hj' c).2
        simpa [sub_sub_sub_cancel_right] using this) a
    exact this
  · rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hbox a) (abs_nonneg _)

end Formal.Stats.CertifiedALOFloat
