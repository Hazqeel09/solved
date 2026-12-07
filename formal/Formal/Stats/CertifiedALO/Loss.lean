import Mathlib
import Formal.Stats.CertifiedALO.Theorem2

/-!
# Certified ALO, part 8: the loss certificate (Theorem 1(iii))

`range(δ) ≤ √2 ‖δ‖`, `softmax(z+δ)_c ≤ softmax(z)_c e^{range δ}` and the loss-triangle algebra are
ported from `arah/lean/Arah/CertifiedAlo.lean` (`range_le_sqrt_two_norm`,
`softmax_prob_perturbation`, `loss_certificate_from_taylor`); the second-order Taylor bound
along the segment is derived here from the actual `lse` by `HasDerivAt`.
-/

namespace Formal.Stats.CertifiedALO

open Finset Matrix

variable {K : ℕ}

/-- Ported: `δ a - δ b ≤ √2 · ‖δ‖₂`. -/
theorem range_le_sqrt_two_l2 (δ : Fin K → ℝ) (a b : Fin K) : δ a - δ b ≤ Real.sqrt 2 * l2 δ := by
  have hsum_nn : 0 ≤ ∑ c, (δ c) ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hsq : (δ a - δ b) ^ 2 ≤ 2 * ∑ c, (δ c) ^ 2 := by
    by_cases hab : a = b
    · rw [hab, sub_self]
      nlinarith
    · have hpair : (δ a) ^ 2 + (δ b) ^ 2 ≤ ∑ c, (δ c) ^ 2 := by
        have hsub : ({a, b} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun c _ _ => sq_nonneg (δ c))
        simpa [Finset.sum_pair hab] using hle
      nlinarith [sq_nonneg (δ a + δ b)]
  have hl : l2 δ = Real.sqrt (∑ c, (δ c) ^ 2) := by
    rw [l2_eq_sqrt]; simp [dotProduct, sq]
  rw [hl]
  calc
    δ a - δ b ≤ |δ a - δ b| := le_abs_self _
    _ = Real.sqrt ((δ a - δ b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (2 * ∑ c, (δ c) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * Real.sqrt (∑ c, (δ c) ^ 2) := Real.sqrt_mul (by norm_num) _

/-- Ported: `δ a - δ b ≤ R` for all `a, b` gives `softmax(z+δ)_c ≤ softmax(z)_c e^R`. -/
theorem softmax_prob_perturbation [NeZero K] (z δ : Fin K → ℝ) (R : ℝ)
    (hR : ∀ a b, δ a - δ b ≤ R) (c : Fin K) :
    Real.exp (z c + δ c) / (∑ j, Real.exp (z j + δ j)) ≤
      (Real.exp (z c) / (∑ j, Real.exp (z j))) * Real.exp R := by
  have hden_pos : 0 < ∑ j, Real.exp (z j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨c, Finset.mem_univ c⟩
  have hden2_pos : 0 < ∑ j, Real.exp (z j + δ j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨c, Finset.mem_univ c⟩
  have hden_lb :
      Real.exp (δ c - R) * (∑ j, Real.exp (z j)) ≤ ∑ j, Real.exp (z j + δ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hR c j])
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hden2_pos hden_pos]
  have hmul := mul_le_mul_of_nonneg_left hden_lb (Real.exp_pos (z c + R)).le
  have hlhs : Real.exp (z c + δ c) * ∑ j, Real.exp (z j) =
      Real.exp (z c + R) * (Real.exp (δ c - R) * ∑ j, Real.exp (z j)) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 1
    exact congrArg Real.exp (by ring)
  have hrhs : Real.exp (z c) * Real.exp R * ∑ j, Real.exp (z j + δ j) =
      Real.exp (z c + R) * ∑ j, Real.exp (z j + δ j) := by
    rw [← Real.exp_add]
  linarith

/-- Ported: the two-sided loss triangle algebra. -/
theorem loss_certificate_from_taylor (l1 l2' lStar g2 r2 L : ℝ)
    (hL : 0 ≤ L)
    (hlo : -(g2 * r2) ≤ lStar - l2')
    (hhi : lStar - l2' ≤ g2 * r2 + L * r2 ^ 2 / 2) :
    |lStar - l2'| ≤ g2 * r2 + L * r2 ^ 2 / 2 ∧
      |lStar - l1| ≤ max ((l2' - l1) + g2 * r2 + L * r2 ^ 2 / 2) (-(l2' - l1) + g2 * r2) := by
  have hrem_nn : 0 ≤ L * r2 ^ 2 / 2 := by positivity
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor
    · have h1 : -(l2' - l1) + g2 * r2 ≤
          max ((l2' - l1) + g2 * r2 + L * r2 ^ 2 / 2) (-(l2' - l1) + g2 * r2) :=
        le_max_right _ _
      linarith
    · have h1 : (l2' - l1) + g2 * r2 + L * r2 ^ 2 / 2 ≤
          max ((l2' - l1) + g2 * r2 + L * r2 ^ 2 / 2) (-(l2' - l1) + g2 * r2) :=
        le_max_left _ _
      linarith

/-- 1-D second-order Taylor sandwich on `[0,1]`: `0 ≤ ψ'' ≤ B` gives
`ψ'(0) ≤ ψ(1) - ψ(0) ≤ ψ'(0) + B/2`. -/
theorem taylor_two_sided (ψ ψ' ψ'' : ℝ → ℝ) (B : ℝ)
    (hψ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s)
    (hψ' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' s) s)
    (hlo : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ'' s) (hhi : ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ'' s ≤ B) :
    ψ' 0 ≤ ψ 1 - ψ 0 ∧ ψ 1 - ψ 0 ≤ ψ' 0 + B / 2 := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  -- ψ' monotone
  have hmono : MonotoneOn ψ' (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun s hs => (hψ' s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hψ' s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hψ' s (interior_subset hs)).deriv]; exact hlo s (interior_subset hs)
  -- ψ' s ≤ ψ' 0 + B s
  have hq : AntitoneOn (fun s => ψ' s - B * s) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun s hs => ((hψ' s hs).continuousAt.fun_sub
        (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
    · intro s hs
      exact ((hψ' s (interior_subset hs)).fun_sub
        ((hasDerivAt_id s).const_mul B)).differentiableAt.differentiableWithinAt
    · intro s hs
      have := (hψ' s (interior_subset hs)).fun_sub ((hasDerivAt_id s).const_mul B)
      simp only [id_eq] at this
      rw [this.deriv]
      have := hhi s (interior_subset hs)
      simp; linarith
  constructor
  · have hf : MonotoneOn (fun s => ψ s - ψ' 0 * s) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun s hs => ((hψ s hs).continuousAt.fun_sub
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
      · intro s hs
        exact ((hψ s (interior_subset hs)).fun_sub
          ((hasDerivAt_id s).const_mul (ψ' 0))).differentiableAt.differentiableWithinAt
      · intro s hs
        have := (hψ s (interior_subset hs)).fun_sub ((hasDerivAt_id s).const_mul (ψ' 0))
        simp only [id_eq] at this
        rw [this.deriv]
        have := hmono h01 (interior_subset hs) (interior_subset hs).1
        simp; linarith
    have := hf h01 h11 zero_le_one
    simp only [mul_zero, sub_zero, mul_one] at this
    linarith
  · have hf : AntitoneOn (fun s => ψ s - ψ' 0 * s - B * s ^ 2 / 2) (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun s hs => (((hψ s hs).continuousAt.fun_sub
          (continuous_const.mul continuous_id).continuousAt).fun_sub
          ((continuous_const.mul (continuous_id.fun_pow 2)).div_const 2).continuousAt).continuousWithinAt
      · intro s hs
        have h1 := (hψ s (interior_subset hs)).fun_sub ((hasDerivAt_id s).const_mul (ψ' 0))
        have h2 := (((hasDerivAt_id s).fun_pow 2).const_mul B).div_const 2
        exact (h1.fun_sub h2).differentiableAt.differentiableWithinAt
      · intro s hs
        have h1 := (hψ s (interior_subset hs)).fun_sub ((hasDerivAt_id s).const_mul (ψ' 0))
        have h2 := (((hasDerivAt_id s).fun_pow 2).const_mul B).div_const 2
        simp only [id_eq] at h1 h2
        rw [(h1.fun_sub h2).deriv]
        have h3 := hq h01 (interior_subset hs) (interior_subset hs).1
        simp only [mul_zero, sub_zero] at h3
        simp; linarith
    have := hf h01 h11 zero_le_one
    simp only [mul_zero, sub_zero, mul_one, zero_div] at this
    linarith


section loss

variable [NeZero K]

/-- The per-sample loss `l(z) = lse z - z_y`. -/
noncomputable def lossK (yy : Fin K) (z : Fin K → ℝ) : ℝ := lse z - z yy

/-- `L = min(1/2, max_c softmax(z₂)_c e^{√2 r₂})`. -/
noncomputable def Lcoef (z2 : Fin K → ℝ) (r2 : ℝ) : ℝ :=
  min (1 / 2) (⨆ c, sm z2 c * Real.exp (Real.sqrt 2 * r2))

lemma Lcoef_nonneg (z2 : Fin K → ℝ) (r2 : ℝ) : 0 ≤ Lcoef z2 r2 :=
  le_min (by norm_num) (Real.iSup_nonneg fun c => mul_nonneg (sm_pos _ _).le (Real.exp_pos _).le)

lemma dot_le_l2 (g δ : Fin K → ℝ) : |g ⬝ᵥ δ| ≤ l2 g * l2 δ := by
  have h := cs_psd (M := (1 : Matrix (Fin K) (Fin K) ℝ)) (by simp)
    (fun v => by simpa [qf] using dot_self_nonneg' v) g δ
  simp only [qf, Matrix.one_mulVec] at h
  have : (g ⬝ᵥ δ) ^ 2 ≤ (l2 g * l2 δ) ^ 2 := by
    rw [mul_pow, l2_sq, l2_sq]; exact h
  exact abs_le_of_sq_le_sq' this (mul_nonneg (l2_nonneg _) (l2_nonneg _)) |> fun h' => abs_le.mpr h'

/-- Second-order Taylor sandwich for the per-sample loss on a logit ball of radius `r₂`. -/
theorem loss_taylor (z2 δ : Fin K → ℝ) (yy : Fin K) (r2 : ℝ) (hδ : l2 δ ≤ r2) :
    -(l2 (sm z2 - Pi.single yy 1) * r2) ≤ lossK yy (z2 + δ) - lossK yy z2 ∧
    lossK yy (z2 + δ) - lossK yy z2 ≤
      l2 (sm z2 - Pi.single yy 1) * r2 + Lcoef z2 r2 * r2 ^ 2 / 2 := by
  have hr2 : 0 ≤ r2 := le_trans (l2_nonneg _) hδ
  set g2 := sm z2 - Pi.single yy 1 with hg2
  set B := Lcoef z2 r2 * (δ ⬝ᵥ δ) with hB
  let ψ : ℝ → ℝ := fun s => lossK yy (line z2 δ s)
  let ψ' : ℝ → ℝ := fun s => expect (sm (line z2 δ s)) δ - δ yy
  let ψ'' : ℝ → ℝ := fun s => pvar (sm (line z2 δ s)) δ
  have hd1 : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := by
    intro s
    have h1 := hasDerivAt_lse_line z2 δ s
    have h2 : HasDerivAt (fun s : ℝ => z2 yy + s * δ yy) (δ yy) s := by
      simpa using ((hasDerivAt_id s).mul_const (δ yy)).const_add (z2 yy)
    exact h1.sub h2
  have hd2 : ∀ s : ℝ, HasDerivAt ψ' (ψ'' s) s := by
    intro s
    have := (lemma1_softmax_derivatives z2 δ δ).2.1 s
    exact this.sub_const (δ yy)
  have hψ''lo : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ'' s := fun s _ =>
    pvar_nonneg _ _ fun c => (sm_pos _ c).le
  have hψ''hi : ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ'' s ≤ B := by
    intro s hs
    have hsm : ∀ c, sm (line z2 δ s) c ≤ ⨆ c, sm z2 c * Real.exp (Real.sqrt 2 * r2) := by
      intro c
      have hR : ∀ a b, s * δ a - s * δ b ≤ Real.sqrt 2 * r2 := by
        intro a b
        have h1 := range_le_sqrt_two_l2 δ a b
        have h2 : Real.sqrt 2 * l2 δ ≤ Real.sqrt 2 * r2 :=
          mul_le_mul_of_nonneg_left hδ (Real.sqrt_nonneg _)
        have h3 : 0 ≤ Real.sqrt 2 * r2 := mul_nonneg (Real.sqrt_nonneg _) hr2
        by_cases hab : 0 ≤ δ a - δ b
        · nlinarith [hs.1, hs.2]
        · nlinarith [hs.1, hs.2]
      have := softmax_prob_perturbation z2 (fun c => s * δ c) (Real.sqrt 2 * r2) hR c
      refine le_trans ?_ (le_ciSup (f := fun c => sm z2 c * Real.exp (Real.sqrt 2 * r2))
        (Set.finite_range _).bddAbove c)
      exact this
    have hb := var_upper_bounds (sm (line z2 δ s)) δ
      (⨆ c, sm z2 c * Real.exp (Real.sqrt 2 * r2)) (fun c => (sm_pos _ c).le) (sum_sm _) hsm
    have hdd : ∑ c, δ c ^ 2 = δ ⬝ᵥ δ := by simp [dotProduct, sq]
    show pvar (sm (line z2 δ s)) δ ≤ Lcoef z2 r2 * (δ ⬝ᵥ δ)
    rw [← hdd]
    unfold Lcoef
    rw [min_mul_of_nonneg _ _ (Finset.sum_nonneg fun c _ => sq_nonneg (δ c))]
    exact le_min (by linarith [hb.2.2]) hb.2.1
  have hT := taylor_two_sided ψ ψ' ψ'' B (fun s _ => hd1 s) (fun s _ => hd2 s) hψ''lo hψ''hi
  have e1 : ψ 1 = lossK yy (z2 + δ) := by
    show lossK yy (line z2 δ 1) = _; congr 1; funext c; simp [line]
  have e0 : ψ 0 = lossK yy z2 := by
    show lossK yy (line z2 δ 0) = _; congr 1; funext c; simp [line]
  have e0' : ψ' 0 = g2 ⬝ᵥ δ := by
    show expect (sm (line z2 δ 0)) δ - δ yy = _
    have : line z2 δ 0 = z2 := by funext c; simp [line]
    rw [this, hg2, sub_dotProduct, dot_single_one]
    rfl
  rw [e1, e0, e0'] at hT
  have hcs := dot_le_l2 g2 δ
  have hcs' : |g2 ⬝ᵥ δ| ≤ l2 g2 * r2 :=
    hcs.trans (mul_le_mul_of_nonneg_left hδ (l2_nonneg _))
  have hδδ : δ ⬝ᵥ δ ≤ r2 ^ 2 := by
    rw [← l2_sq]; exact pow_le_pow_left₀ (l2_nonneg _) hδ 2
  have hL := Lcoef_nonneg z2 r2
  have hBle : B ≤ Lcoef z2 r2 * r2 ^ 2 := mul_le_mul_of_nonneg_left hδδ hL
  rw [abs_le] at hcs'
  constructor
  · linarith [hT.1]
  · linarith [hT.2]

end loss


section thm1iii

variable [NeZero K] {n m : ℕ} {A : Fin n → Matrix (Fin K) (Fin m) ℝ} {y : Fin n → Fin K} {lam : Fin m → ℝ}
  {i : Fin n} {φh : Fin m → ℝ}

/-- **Theorem 1(iii) (loss certificate).** With `z₂ = z~_i - c`, `g₂ = softmax(z₂) - e_{y_i}`,
`L = min(1/2, max_c softmax(z₂)_c e^{√2 r₂})` and `D₀ = l_i(z₂) - l_i(z~_i)`, every minimiser `φ*`
of `G` satisfies `|l_i(z*_i) - l_i(z₂)| ≤ ‖g₂‖ r₂ + L r₂²/2` and
`|l_i(z*_i) - l_i(z~_i)| ≤ max(D₀ + ‖g₂‖ r₂ + L r₂²/2, -D₀ + ‖g₂‖ r₂)`. -/
theorem thm1_iii (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (ha : acert A y lam i φh < 1) (φs : Fin m → ℝ)
    (hmin : ∀ φ, Gobj A y lam i φs ≤ Gobj A y lam i φ) :
    let zT := A i *ᵥ phiT A y lam i φh
    let z2 := zT - cvec A y lam i φh
    let zs := A i *ᵥ φs
    let r2 := rTwo A y lam i φh
    let g2 := sm z2 - Pi.single (y i) 1
    let L := Lcoef z2 r2
    let D0 := lossK (y i) z2 - lossK (y i) zT
    |lossK (y i) zs - lossK (y i) z2| ≤ l2 g2 * r2 + L * r2 ^ 2 / 2 ∧
    |lossK (y i) zs - lossK (y i) zT| ≤
      max (D0 + l2 g2 * r2 + L * r2 ^ 2 / 2) (-D0 + l2 g2 * r2) := by
  intro zT z2 zs r2 g2 L D0
  have h2 := (thm1_ii (y := y) hlam hH hη ha φs hmin).1
  have hδ : l2 (zs - z2) ≤ r2 := h2
  have hz : zs = z2 + (zs - z2) := by abel
  have ht := loss_taylor z2 (zs - z2) (y i) r2 hδ
  rw [← hz] at ht
  have := loss_certificate_from_taylor (lossK (y i) zT) (lossK (y i) z2) (lossK (y i) zs)
    (l2 g2) r2 L (Lcoef_nonneg _ _) (by linarith [ht.1]) (by linarith [ht.2])
  exact this

end thm1iii

end Formal.Stats.CertifiedALO
