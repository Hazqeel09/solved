import Mathlib
import Formal.Stats.CertifiedALO
import Formal.Stats.CertifiedALOFloat.Gershgorin
import Formal.Stats.CertifiedALOFloat.Exp
import Formal.Stats.CertifiedALOFloat.Enclose
import Formal.Stats.CertifiedALOFloat.Bounds
import Formal.Stats.CertifiedALOFloat.Resid
import Formal.Stats.CertifiedALOFloat.Tau

/-!
# Certified ALO in floating point, part 7: the a-posteriori verification theorem

`FloatCert` collects the *data* an arbitrary floating-point pipeline hands to the verifier
(an approximate inverse Cholesky factor `R`, an approximate ALO direction `dt`, `exp`
enclosures, norm bounds, ...) and the *checks* the verifier performs on it. Every check is an
inequality between explicit real numbers built from the data by `+ - * /`, absolute values and
sums (on IEEE values these are exact rational computations) plus `Real.exp` enclosures; none
mentions how the data were computed.

`certified_alo_float` shows: if all checks hold then the hypotheses of `certified_alo` hold for
the exact data (so the leave-`i`-out minimiser exists and is unique), and the exact leave-one-out
logits `z*_i = A_i φ*` are within `XiB + √LB · TB` of the floating-point ALO logits
`A_i (φ̂ + dt)`.
-/

namespace Formal.Stats.CertifiedALOFloat

open Finset Matrix Formal.Stats.CertifiedALO

variable {n m K : ℕ} [NeZero K]

/-- Diagonal-dominance margin of row `l` of `R Mc R'` after subtracting `|R| Mr |R|'`. -/
def ddChk (R Mc Mr : Matrix (Fin m) (Fin m) ℝ) (l : Fin m) : ℝ :=
  (R * Mc * Rᵀ) l l - (R.map abs * Mr * (R.map abs)ᵀ) l l -
    ∑ k, if k = l then 0 else (|(R * Mc * Rᵀ) l k| + (R.map abs * Mr * (R.map abs)ᵀ) l k)

/-- The data and checks of one verified sample `i`. -/
structure FloatCert (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (y : Fin n → Fin K)
    (lam : Fin m → ℝ) (i : Fin n) (φh : Fin m → ℝ) where
  R : Matrix (Fin m) (Fin m) ℝ
  δ : ℝ
  Rb : Matrix (Fin m) (Fin m) ℝ
  δb : ℝ
  etaB : ℝ
  dt : Fin m → ℝ
  εp : ℝ
  s0 : Fin n → ℝ
  e0lo : Fin n → Fin K → ℝ
  e0hi : Fin n → Fin K → ℝ
  s1 : Fin n → ℝ
  e1lo : Fin n → Fin K → ℝ
  e1hi : Fin n → Fin K → ℝ
  p0lo : Fin n → Fin K → ℝ
  p0hi : Fin n → Fin K → ℝ
  p1lo : Fin n → Fin K → ℝ
  p1hi : Fin n → Fin K → ℝ
  nuR : Fin n → Fin K → ℝ
  nuP : Fin n → Fin K → Fin K → ℝ
  nuC : Fin m → ℝ
  qB : ℝ
  γB : ℝ
  ρB : ℝ
  E : ℝ
  LB : ℝ
  TB : ℝ
  XiB : ℝ
  hδ : 0 < δ
  hδb : 0 < δb
  hηB0 : 0 ≤ etaB
  hηB1 : etaB < 1
  hε : 0 ≤ εp
  /-- `exp` enclosures at `φ̂` (shifted by `s0 j`). -/
  hexp0 : ∀ j c, 0 ≤ e0lo j c ∧ e0lo j c ≤ Real.exp ((A j *ᵥ φh) c - s0 j) ∧
    Real.exp ((A j *ᵥ φh) c - s0 j) ≤ e0hi j c
  hpos0 : ∀ j, 0 < ∑ c, e0lo j c
  /-- Rounded softmax enclosures at `φ̂` (any `plo ≤ smLo`, `smHi ≤ phi`, `plo ≥ 0`). -/
  hp0 : ∀ j c, 0 ≤ p0lo j c ∧ p0lo j c ≤ smLo (e0lo j) (e0hi j) c ∧
    smHi (e0lo j) (e0hi j) c ≤ p0hi j c
  /-- `H ≻ 0`: `R H R' ≥ δ I` by Gershgorin on the enclosure. -/
  hH : ∀ l, δ ≤ ddChk R (Hc A lam p0lo p0hi)
    (Hr A p0lo p0hi) l
  /-- `η_i ≤ η_B`: `Rb (η_B H - A_i' S_i A_i) Rb' ≥ δb I` (a second, independent factor). -/
  hMb : ∀ l, δb ≤ ddChk Rb (Mbc A lam p0lo p0hi i etaB)
    (Mbr A p0lo p0hi i etaB) l
  /-- Residual of the approximate ALO direction: `‖R r‖ ≤ εp δ (1 - η_B)`. -/
  hr : ∑ l, (|(R *ᵥ rcen A lam y i p0lo p0hi dt) l| +
    (R.map abs *ᵥ rrad A i p0lo p0hi dt) l) ^ 2 ≤
      (εp * (δ * (1 - etaB))) ^ 2
  /-- `exp` enclosures on the box around the ALO point. -/
  hexp1 : ∀ j, j ≠ i → ∀ c, 0 ≤ e1lo j c ∧
    e1lo j c ≤ Real.exp ((A j *ᵥ (φh + dt)) c - nuR j c * εp - s1 j) ∧
    Real.exp ((A j *ᵥ (φh + dt)) c + nuR j c * εp - s1 j) ≤ e1hi j c
  hpos1 : ∀ j, j ≠ i → 0 < ∑ c, e1lo j c
  hp1 : ∀ j, j ≠ i → ∀ c, p1lo j c ≤ smLo (e1lo j) (e1hi j) c ∧
    smHi (e1lo j) (e1hi j) c ≤ p1hi j c
  hnuR : ∀ j c, 0 ≤ nuR j c ∧
    (R *ᵥ ((A j)ᵀ *ᵥ Pi.single c (1 : ℝ))) ⬝ᵥ (R *ᵥ ((A j)ᵀ *ᵥ Pi.single c (1 : ℝ))) ≤ nuR j c ^ 2
  hnuP : ∀ j c c', 0 ≤ nuP j c c' ∧
    (R *ᵥ ((A j)ᵀ *ᵥ (Pi.single c (1 : ℝ) - Pi.single c' 1))) ⬝ᵥ
      (R *ᵥ ((A j)ᵀ *ᵥ (Pi.single c (1 : ℝ) - Pi.single c' 1))) ≤ nuP j c c' ^ 2
  hnuC : ∀ a, 0 ≤ nuC a ∧
    (R *ᵥ Pi.single a (1 : ℝ)) ⬝ᵥ (R *ᵥ Pi.single a (1 : ℝ)) ≤ nuC a ^ 2
  hρ : 0 ≤ ρB ∧ ∀ j, j ≠ i → ∀ c c', (A j *ᵥ dt) c - (A j *ᵥ dt) c' + nuP j c c' * εp ≤ ρB
  hq : 0 ≤ qB ∧ ∀ j, j ≠ i → ∀ c c',
    (R *ᵥ ((A j)ᵀ *ᵥ (Pi.single c (1 : ℝ) - Pi.single c' 1))) ⬝ᵥ
      (R *ᵥ ((A j)ᵀ *ᵥ (Pi.single c (1 : ℝ) - Pi.single c' 1))) ≤ δ * (1 - etaB) * qB ^ 2
  hγ : 0 ≤ γB ∧ ∑ l, (|(R *ᵥ gcen A lam y i p1lo p1hi (φh + dt)) l| +
    (R.map abs *ᵥ grad A lam i p1lo p1hi nuC εp) l) ^ 2 ≤
      γB ^ 2 * (δ * (1 - etaB))
  hL : 0 ≤ LB ∧ ∑ l, ∑ c, (R * (A i)ᵀ) l c ^ 2 ≤ δ * (1 - etaB) * LB
  hE : Real.exp ρB ≤ E
  ha : qB * γB * E < 1
  hT : γB * E * (1 + qB * γB * E / 2 + (qB * γB * E) ^ 2 / (1 - qB * γB * E)) ≤ TB
  hXi : 0 ≤ XiB ∧ ∑ c, (nuR i c * εp) ^ 2 ≤ XiB ^ 2

lemma dot_single_one' {p : ℕ} (a : Fin p) (x : Fin p → ℝ) :
    (Pi.single a (1 : ℝ) : Fin p → ℝ) ⬝ᵥ x = x a := by
  simp [dotProduct, Pi.single_apply]

variable {A : Fin n → Matrix (Fin K) (Fin m) ℝ} {y : Fin n → Fin K}
  {lam : Fin m → ℝ} {i : Fin n} {φh : Fin m → ℝ}

/-- **Verified floating-point certificate.** If the checks of `C` hold then `H ≻ 0`,
`η_i ≤ η_B < 1`, the hypotheses of `certified_alo` hold, the exact leave-`i`-out minimiser `φ*`
exists and is unique, and `‖A_i φ* - A_i (φ̂ + dt)‖₂ ≤ XiB + √LB · TB`. -/
theorem certified_alo_float (hlam : ∀ a, 0 ≤ lam a) (C : FloatCert A y lam i φh) :
    (Hfull A lam φh).PosDef ∧ eta A lam i φh ≤ C.etaB ∧ acert A y lam i φh < 1 ∧
    ∃ φs : Fin m → ℝ, (∀ φ, Gobj A y lam i φs ≤ Gobj A y lam i φ) ∧
      (∀ φ', (∀ φ, Gobj A y lam i φ' ≤ Gobj A y lam i φ) → φ' = φs) ∧
      l2 (A i *ᵥ φs - A i *ᵥ (φh + C.dt)) ≤ C.XiB + Real.sqrt C.LB * C.TB := by
  obtain ⟨R, δ, Rb, δb, etaB, dt, εp, s0, e0lo, e0hi, s1, e1lo, e1hi, p0lo, p0hi, p1lo, p1hi, nuR, nuP, nuC, qB, γB, ρB, E, LB, TB,
    XiB, hδ, hδb, hηB0, hηB1, hε, hexp0, hpos0, hp0, hH, hMb, hr, hexp1, hpos1, hp1, hnuR, hnuP, hnuC, hρ, hq, hγ,
    hL, hE, ha, hT, hXi⟩ := C
  simp only
  -- softmax enclosure at φ̂
  have hπ0 : ∀ j c, p0lo j c ≤ sm (A j *ᵥ φh) c ∧ sm (A j *ᵥ φh) c ≤ p0hi j c := fun j c =>
    have hb := sm_box (A j *ᵥ φh) (A j *ᵥ φh) (fun _ => 0) (s0 j) (e0lo j) (e0hi j)
      (fun c => by simp) (fun c => (hexp0 j c).1) (fun c => by simpa using (hexp0 j c).2.1)
      (fun c => by simpa using (hexp0 j c).2.2) (hpos0 j) c
    ⟨(hp0 j c).2.1.trans hb.1, hb.2.trans (hp0 j c).2.2⟩
  have hplo0 : ∀ j c, 0 ≤ p0lo j c := fun j c => (hp0 j c).1
  -- H ≻ 0
  have hpdH : ∀ u, δ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R * Hfull A lam φh * Rᵀ) *ᵥ u := fun u =>
    ipd_psd R (Hfull A lam φh) _ _ Hfull_symm (fun a b => Hfull_encl hπ0 hplo0 a b) hH u
  have hHpd : (Hfull A lam φh).PosDef := posDef_of_cong R _ Hfull_symm hδ hpdH
  have hRunit := isUnit_of_cong R _ hδ hpdH
  -- η ≤ η_B
  have hpdb : ∀ u, δb * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Rb * Mb A lam φh i etaB * Rbᵀ) *ᵥ u := fun u =>
    ipd_psd Rb (Mb A lam φh i etaB) _ _ (Mb_symm i etaB)
      (fun a b => Mb_encl hπ0 hplo0 i etaB a b) hMb u
  have hMbpsd : ∀ x, 0 ≤ x ⬝ᵥ Mb A lam φh i etaB *ᵥ x := by
    refine psd_of_cong Rb _ (isUnit_of_cong Rb _ hδb hpdb) (fun u => ?_)
    have := hpdb u
    have hu : 0 ≤ u ⬝ᵥ u := dot_self_nn u
    nlinarith
  have heta : eta A lam i φh ≤ etaB := eta_le_of_Mb hHpd i hηB0 hMbpsd
  have hη : eta A lam i φh < 1 := lt_of_le_of_lt heta hηB1
  have hN := Nmat_posDef hlam hHpd hη
  -- residual
  have hrR : ∀ l, |(R *ᵥ (Nmat A lam i φh *ᵥ dt - (A i)ᵀ *ᵥ gi A y i φh)) l| ≤
      |(R *ᵥ rcen A lam y i p0lo p0hi dt) l| +
        (R.map abs *ᵥ rrad A i p0lo p0hi dt) l := by
    intro l
    have h1 := encl_mulVec' R (Nmat A lam i φh *ᵥ dt - (A i)ᵀ *ᵥ gi A y i φh)
      (rcen A lam y i p0lo p0hi dt)
      (rrad A i p0lo p0hi dt)
      (fun a => r_encl (y := y) hπ0 hplo0 dt a) l
    have h2 := abs_sub_abs_le_abs_sub
      ((R *ᵥ (Nmat A lam i φh *ᵥ dt - (A i)ᵀ *ᵥ gi A y i φh)) l)
      ((R *ᵥ rcen A lam y i p0lo p0hi dt) l)
    linarith
  have hrdot := (dot_le_of_abs _ _ hrR).trans hr
  -- functional bound on dstep - dt
  have fb : ∀ (u : Fin m → ℝ) (ν : ℝ), 0 ≤ ν → (R *ᵥ u) ⬝ᵥ (R *ᵥ u) ≤ ν ^ 2 →
      |u ⬝ᵥ (dstep A y lam i φh - dt)| ≤ ν * εp := by
    intro u ν hν hu
    rw [dstep_sub hN dt, dotProduct_neg, abs_neg]
    exact func_bound hlam hHpd hη R hδ heta hηB1 hpdH _ hε hrdot u hν hu
  have zbox : ∀ j c, |(A j *ᵥ phiT A y lam i φh) c - (A j *ᵥ (φh + dt)) c| ≤ nuR j c * εp := by
    intro j c
    have e : (A j *ᵥ phiT A y lam i φh) c - (A j *ᵥ (φh + dt)) c =
        ((A j)ᵀ *ᵥ Pi.single c (1 : ℝ)) ⬝ᵥ (dstep A y lam i φh - dt) := by
      rw [← mulVec_apply_eq_dot, Matrix.mulVec_sub, ← Pi.sub_apply]
      unfold phiT
      rw [Matrix.mulVec_add, Matrix.mulVec_add]
      simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [e]
    exact fb _ _ (hnuR j c).1 (hnuR j c).2
  have hbox : ∀ a, |phiT A y lam i φh a - (φh + dt) a| ≤ nuC a * εp := by
    intro a
    have e : phiT A y lam i φh a - (φh + dt) a = Pi.single a (1 : ℝ) ⬝ᵥ (dstep A y lam i φh - dt) := by
      rw [dot_single_one']; unfold phiT; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [e]
    exact fb _ _ (hnuC a).1 (hnuC a).2
  -- softmax enclosure at φ~
  have hπ1 : ∀ j, j ≠ i → ∀ c, p1lo j c ≤ sm (A j *ᵥ phiT A y lam i φh) c ∧
      sm (A j *ᵥ phiT A y lam i φh) c ≤ p1hi j c := fun j hj c =>
    have hb := sm_box (A j *ᵥ phiT A y lam i φh) (A j *ᵥ (φh + dt)) (fun c => nuR j c * εp) (s1 j)
      (e1lo j) (e1hi j) (zbox j) (fun c => (hexp1 j hj c).1) (fun c => (hexp1 j hj c).2.1)
      (fun c => (hexp1 j hj c).2.2) (hpos1 j hj) c
    ⟨(hp1 j hj c).1.trans hb.1, hb.2.trans (hp1 j hj c).2⟩
  -- γ
  have hgam : gam A y lam i φh ≤ γB := by
    refine gam_le hlam hHpd hη R hδ heta hηB1 hpdH hγ.1 _ _
      (fun a => g_encl hπ1 hbox a) hγ.2
  -- ρ
  have hrho : rho A y lam i φh ≤ ρB := by
    refine maxRng_le A i _ ρB hρ.1 (fun j hj => rng_le _ _ hρ.1 (fun c c' => ?_))
    rw [diff_eq_dot]
    have h1 := fb _ _ (hnuP j c c').1 (hnuP j c c').2
    have h2 := (abs_le.mp h1).2
    have h3 := diff_eq_dot (A j) dt c c'
    rw [dotProduct_sub] at h2
    have h4 := hρ.2 j hj c c'
    linarith
  have hqbar := qbar_le hlam hHpd hη R hδ heta hpdH hq.1 hq.2
  have hlmax := lmax_le hlam hHpd hη R hδ heta hηB1 hpdH hL.1 hL.2
  have hexpρ : Real.exp (rho A y lam i φh) ≤ E := (Real.exp_le_exp.mpr hrho).trans hE
  have hag : acert A y lam i φh < 1 := by
    have hqB := hq.1
    have : acert A y lam i φh ≤ qB * γB * E :=
      mul_le_mul (mul_le_mul hqbar hgam gam_nonneg hqB) hexpρ (Real.exp_pos _).le
        (mul_nonneg hqB hγ.1)
    exact lt_of_le_of_lt this ha
  have htau : tau A y lam i φh ≤ TB := (tau_le hqbar hgam hrho hE ha).trans hT
  obtain ⟨φs, hmin, huniq, _, hl2, _, _, _⟩ := certified_alo hlam hHpd hη hag
  refine ⟨hHpd, heta, hag, φs, hmin, huniq, ?_⟩
  have hτ0 := tau_nonneg (y := y) (lam := lam) (i := i) (φh := φh) hag
  have h1 : l2 (A i *ᵥ φs - A i *ᵥ phiT A y lam i φh) ≤ Real.sqrt LB * TB :=
    hl2.trans (mul_le_mul (Real.sqrt_le_sqrt hlmax) htau hτ0 (Real.sqrt_nonneg _))
  have h2 : l2 (A i *ᵥ phiT A y lam i φh - A i *ᵥ (φh + dt)) ≤ XiB :=
    l2_le_of_abs _ (fun c => nuR i c * εp) hXi.1 (fun c => zbox i c) hXi.2
  have h3 := l2_triangle (A i *ᵥ φs) (A i *ᵥ phiT A y lam i φh) (A i *ᵥ (φh + dt))
  linarith

end Formal.Stats.CertifiedALOFloat
