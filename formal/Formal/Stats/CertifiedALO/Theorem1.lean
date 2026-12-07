import Mathlib
import Formal.Stats.CertifiedALO.Localize

/-!
# Certified ALO, part 6: Theorem 1(i) (existence, uniqueness, localisation of the LOO minimiser)
-/

namespace Formal.Stats.CertifiedALO

open Finset Matrix

variable {n m K : ℕ} [NeZero K]

section abstract

variable {m : ℕ}

lemma qf_smul {N : Matrix (Fin m) (Fin m) ℝ} (r : ℝ) (e : Fin m → ℝ) :
    qf N (r • e) = r ^ 2 * qf N e := by
  simp only [qf, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

lemma unit_decomp {N : Matrix (Fin m) (Fin m) ℝ} (v : Fin m → ℝ) (hv : 0 < qf N v) :
    ∃ r : ℝ, ∃ e : Fin m → ℝ, 0 < r ∧ qf N e = 1 ∧ r • e = v ∧ r ^ 2 = qf N v := by
  have hs := Real.sq_sqrt hv.le
  have hp : Real.sqrt (qf N v) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  refine ⟨Real.sqrt (qf N v), (Real.sqrt (qf N v))⁻¹ • v, Real.sqrt_pos.mpr hv, ?_, ?_, hs⟩
  · rw [qf_smul, inv_pow, hs]; exact inv_mul_cancel₀ hv.ne'
  · rw [smul_smul, mul_inv_cancel₀ hp, one_smul]

/-- A function that is strictly increasing along every `N`-unit ray beyond radius `τ` attains
its global minimum, and every global minimiser lies in the `N`-ball of radius `τ`. -/
theorem min_in_ball {G : (Fin m → ℝ) → ℝ} (hG : Continuous G)
    {N : Matrix (Fin m) (Fin m) ℝ} (hN : N.PosDef) (c0 : Fin m → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hray : ∀ t' > τ, ∀ e : Fin m → ℝ, qf N e = 1 → ∀ t > t', G (c0 + t' • e) < G (c0 + t • e)) :
    (∃ p, ∀ φ, G p ≤ G φ) ∧ ∀ p, (∀ φ, G p ≤ G φ) → qf N (p - c0) ≤ τ ^ 2 := by
  refine ⟨?_, ?_⟩
  · set R := τ + 1 with hR
    have hB := isCompact_nball hN c0 R
    have hne : ({φ : Fin m → ℝ | qf N (φ - c0) ≤ R ^ 2}).Nonempty :=
      ⟨c0, by simp [qf]; positivity⟩
    obtain ⟨p, hp, hmin⟩ := hB.exists_isMinOn hne hG.continuousOn
    refine ⟨p, fun φ => ?_⟩
    by_cases hφ : qf N (φ - c0) ≤ R ^ 2
    · exact hmin hφ
    · have hgt : R ^ 2 < qf N (φ - c0) := not_le.mp hφ
      have hpos : 0 < qf N (φ - c0) := lt_of_le_of_lt (by positivity) hgt
      obtain ⟨r, e, hr, he, hre, hr2⟩ := unit_decomp (N := N) (φ - c0) hpos
      have hrR : R < r := by
        by_contra hcon
        have := not_lt.mp hcon
        nlinarith
      have hRt : τ < R := by rw [hR]; linarith
      have h1 := hray R hRt e he r hrR
      have hφeq : c0 + r • e = φ := by rw [hre]; abel
      rw [hφeq] at h1
      have hin : c0 + R • e ∈ {φ : Fin m → ℝ | qf N (φ - c0) ≤ R ^ 2} := by
        simp only [Set.mem_setOf_eq, add_sub_cancel_left, qf_smul, he]; simp
      exact (hmin hin).trans h1.le
  · intro p hp
    by_contra hcon
    have hgt : τ ^ 2 < qf N (p - c0) := not_le.mp hcon
    have hpos : 0 < qf N (p - c0) := lt_of_le_of_lt (by positivity) hgt
    obtain ⟨r, e, hr, he, hre, hr2⟩ := unit_decomp (N := N) (p - c0) hpos
    have hrτ : τ < r := by
      by_contra h
      have := not_lt.mp h
      nlinarith
    have h1 := hray ((τ + r) / 2) (by linarith) e he r (by linarith)
    have hφeq : c0 + r • e = p := by rw [hre]; abel
    rw [hφeq] at h1
    exact absurd (hp (c0 + ((τ + r) / 2) • e)) (not_le.mpr h1)

end abstract


section model

variable {A : Fin n → Matrix (Fin K) (Fin m) ℝ} {y : Fin n → Fin K} {lam : Fin m → ℝ}
  {i : Fin n} {φh : Fin m → ℝ}

lemma continuous_objS (A : Fin n → Matrix (Fin K) (Fin m) ℝ) (y : Fin n → Fin K)
    (lam : Fin m → ℝ) (s : Finset (Fin n)) : Continuous (objS A y lam s) := by
  unfold objS
  refine Continuous.add (continuous_finsetSum _ fun j _ => ?_) ?_
  · have hz : Continuous fun φ : Fin m → ℝ => A j *ᵥ φ :=
      Continuous.matrix_mulVec continuous_const continuous_id
    refine Continuous.sub ?_ ((continuous_apply (y j)).comp hz)
    unfold lse
    refine Continuous.log (continuous_finsetSum _ fun c _ =>
      Real.continuous_exp.comp ((continuous_apply c).comp hz)) fun φ => ?_
    exact (Finset.sum_pos (fun c _ => Real.exp_pos _) ⟨0, Finset.mem_univ _⟩).ne'
  · exact continuous_const.mul (continuous_finsetSum _ fun a _ =>
      continuous_const.mul ((continuous_apply a).pow 2))

lemma gam_nonneg : 0 ≤ gam A y lam i φh := Real.sqrt_nonneg _

lemma gam_sq (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef) (hη : eta A lam i φh < 1) :
    gam A y lam i φh ^ 2 = qf (Nmat A lam i φh)⁻¹ (ghat A y lam i φh) :=
  Real.sq_sqrt (posDef_psd (Nmat_posDef hlam hH hη).inv _)

/-- Hessian lower bound at an arbitrary point: `D²G(φ)[w,w] ≥ e^{-r} w' N w` with
`r = max_{j≠i} range(A_j(φ - φ̂))` (Lemma 2 with `φ₀ = φ̂`, `s = 1`). -/
lemma hess_lower (hlam : ∀ a, 0 ≤ lam a) (φ w : Fin m → ℝ) :
    Real.exp (-maxRng A i (φ - φh)) * qf (Nmat A lam i φh) w ≤ hessQ A lam i φ w := by
  have h := (lemma2_hessian_sandwich A lam hlam i φh (φ - φh) w 1 ⟨zero_le_one, le_refl 1⟩).1
  have e : φh + (1 : ℝ) • (φ - φh) = φ := by simp
  rw [e, qf_Nmat] at *
  simpa using h

lemma hess_pos (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (φ w : Fin m → ℝ) (hw : w ≠ 0) : 0 < hessQ A lam i φ w := by
  have h1 := hess_lower (A := A) (lam := lam) (i := i) (φh := φh) hlam φ w
  have h2 := posDef_pos (Nmat_posDef hlam hH hη) hw
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) h2) h1

/-- Strict convexity of the leave-`i`-out objective (Theorem 1(i), first claim). -/
theorem Gobj_strictConvex (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) : StrictConvexOn ℝ Set.univ (Gobj A y lam i) :=
  strictConvexOn_objS A y lam _ fun φ w hw => hess_pos hlam hH hη φ w hw

/-- Curvature lower bound along an `N`-unit ray from the ALO point: `ψ''(t) ≥ e^{-ρ-qt}`. -/
lemma ray_curv_lb (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (e : Fin m → ℝ) (he : qf (Nmat A lam i φh) e = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-rho A y lam i φh - qbar A lam i φh * t) ≤ hessQ A lam i (phiT A y lam i φh + t • e) e := by
  have h1 := hess_lower (A := A) (lam := lam) (i := i) (φh := φh) hlam
    (phiT A y lam i φh + t • e) e
  rw [he, mul_one] at h1
  refine le_trans (Real.exp_le_exp.mpr ?_) h1
  have hsub : phiT A y lam i φh + t • e - φh = dstep A y lam i φh + t • e := by
    unfold phiT; abel
  rw [hsub]
  have hq0 : 0 ≤ qbar A lam i φh := qbar_nonneg
  have hB : 0 ≤ rho A y lam i φh + qbar A lam i φh * t :=
    add_nonneg (maxRng_nonneg _ _ _) (mul_nonneg hq0 ht)
  have : maxRng A i (dstep A y lam i φh + t • e) ≤ rho A y lam i φh + qbar A lam i φh * t := by
    refine maxRng_le A i _ _ hB fun j hj => ?_
    have e1 : A j *ᵥ (dstep A y lam i φh + t • e) =
        fun c => (A j *ᵥ dstep A y lam i φh) c + t * (A j *ᵥ e) c := by
      funext c; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [e1]
    refine (rng_add_smul_le _ _ t ht).trans ?_
    have e2 := rng_le_maxRng A i j hj (dstep A y lam i φh)
    have e3 := range_le_qbar hlam hH hη j hj e
    have hn : nnorm (Nmat A lam i φh) e = 1 := by unfold nnorm; rw [he]; simp
    rw [hn, mul_one] at e3
    have : t * rng (A j *ᵥ e) ≤ t * qbar A lam i φh := mul_le_mul_of_nonneg_left e3 ht
    unfold rho
    nlinarith
  linarith

lemma tau_cases : (qbar A lam i φh = 0 ∧ tau A y lam i φh = gam A y lam i φh * Real.exp (rho A y lam i φh)) ∨
    (0 < qbar A lam i φh ∧ tau A y lam i φh =
      -Real.log (1 - qbar A lam i φh * gam A y lam i φh * Real.exp (rho A y lam i φh)) /
        qbar A lam i φh) := by
  by_cases h : qbar A lam i φh = 0
  · left; exact ⟨h, by simp [tau, h]⟩
  · right
    exact ⟨lt_of_le_of_ne qbar_nonneg (Ne.symm h), by simp [tau, h, acert]⟩

lemma tau_nonneg (ha : acert A y lam i φh < 1) : 0 ≤ tau A y lam i φh := by
  rcases tau_cases (A := A) (y := y) (lam := lam) (i := i) (φh := φh) with ⟨_, h⟩ | ⟨hq, h⟩
  · rw [h]; exact mul_nonneg gam_nonneg (Real.exp_pos _).le
  · rw [h]
    have h0 : 0 ≤ qbar A lam i φh * gam A y lam i φh * Real.exp (rho A y lam i φh) :=
      mul_nonneg (mul_nonneg hq.le gam_nonneg) (Real.exp_pos _).le
    have h1 : 0 < 1 - qbar A lam i φh * gam A y lam i φh * Real.exp (rho A y lam i φh) := by
      have : acert A y lam i φh = qbar A lam i φh * gam A y lam i φh * Real.exp (rho A y lam i φh) := rfl
      linarith
    have : Real.log (1 - qbar A lam i φh * gam A y lam i φh * Real.exp (rho A y lam i φh)) ≤ 0 :=
      Real.log_nonpos h1.le (by linarith)
    exact div_nonneg (by linarith) hq.le

/-- Every `N`-unit ray from the ALO point is strictly increasing beyond radius `τ`. -/
theorem ray_increasing (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (ha : acert A y lam i φh < 1) :
    0 ≤ tau A y lam i φh ∧ ∀ t' > tau A y lam i φh, ∀ e : Fin m → ℝ, qf (Nmat A lam i φh) e = 1 →
      ∀ t > t', Gobj A y lam i (phiT A y lam i φh + t' • e) <
        Gobj A y lam i (phiT A y lam i φh + t • e) := by
  have hN := Nmat_posDef hlam hH hη
  have hloc : ∀ e : Fin m → ℝ, qf (Nmat A lam i φh) e = 1 →
      0 ≤ tau A y lam i φh ∧ ∀ t' > tau A y lam i φh, 0 < gradS A y lam (Finset.univ.erase i)
          (phiT A y lam i φh + t' • e) ⬝ᵥ e ∧
        ∀ t > t', objS A y lam (Finset.univ.erase i) (phiT A y lam i φh + t' • e) <
          objS A y lam (Finset.univ.erase i) (phiT A y lam i φh + t • e) := by
    intro e he
    refine localization (fun t => objS A y lam (Finset.univ.erase i) (phiT A y lam i φh + t • e))
      (fun t => gradS A y lam (Finset.univ.erase i) (phiT A y lam i φh + t • e) ⬝ᵥ e)
      (fun t => e ⬝ᵥ hessS A lam (Finset.univ.erase i) (phiT A y lam i φh + t • e) *ᵥ e)
      (gam A y lam i φh) (rho A y lam i φh) (qbar A lam i φh) (tau A y lam i φh)
      gam_nonneg qbar_nonneg ha tau_cases
      (fun t _ => hasDerivAt_objS_line A y lam _ _ e t)
      (fun t _ => hasDerivAt_gradS_line_dot A y lam _ _ e e t) ?_
      (fun t ht => ray_curv_lb hlam hH hη e he t ht)
    have hcs := cs_dual hN (ghat A y lam i φh) e
    rw [he, mul_one, ← gam_sq hlam hH hη] at hcs
    have := (abs_le_of_sq_le_sq' hcs gam_nonneg).1
    simpa [ghat] using this
  refine ⟨tau_nonneg ha, ?_⟩
  intro t' ht' e he t ht
  exact ((hloc e he).2 t' ht').2 t ht

/-- **Theorem 1(i).** Under `H ≻ 0`, `η_i < 1`, `Λ ≥ 0` and `a = qγe^ρ < 1`: the leave-`i`-out
objective `G` is strictly convex, has a unique minimiser `φ*`, and every minimiser satisfies
`‖φ* - φ~‖_N ≤ τ = -ln(1-a)/q` (`τ = γ e^ρ` if `q = 0`). -/
theorem thm1_i (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (ha : acert A y lam i φh < 1) :
    StrictConvexOn ℝ Set.univ (Gobj A y lam i) ∧
    (∃! p : Fin m → ℝ, ∀ φ, Gobj A y lam i p ≤ Gobj A y lam i φ) ∧
    ∀ p : Fin m → ℝ, (∀ φ, Gobj A y lam i p ≤ Gobj A y lam i φ) →
      nnorm (Nmat A lam i φh) (p - phiT A y lam i φh) ≤ tau A y lam i φh := by
  have hN := Nmat_posDef hlam hH hη
  have hconv := Gobj_strictConvex (A := A) (y := y) hlam hH hη
  obtain ⟨hτ, hray⟩ := ray_increasing (y := y) hlam hH hη ha
  obtain ⟨hex, hloc⟩ := min_in_ball (continuous_objS A y lam _) hN (phiT A y lam i φh)
    (tau A y lam i φh) hτ hray
  refine ⟨hconv, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hex
    refine ⟨p, hp, fun q hq => ?_⟩
    by_contra hne
    have h := hconv.2 (Set.mem_univ p) (Set.mem_univ q) (Ne.symm hne) (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    have h1 : Gobj A y lam i p ≤ Gobj A y lam i ((1/2 : ℝ) • p + (1/2 : ℝ) • q) := hp _
    have h2 := hq p
    have h3 : Gobj A y lam i p ≤ Gobj A y lam i q := hp q
    simp only [smul_eq_mul] at h
    have : Gobj A y lam i p = Gobj A y lam i q := le_antisymm h3 h2
    linarith
  · intro p hp
    have := hloc p hp
    unfold nnorm
    exact Real.sqrt_le_iff.mpr ⟨hτ, this⟩

end model

end Formal.Stats.CertifiedALO
