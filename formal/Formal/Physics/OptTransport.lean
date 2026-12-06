import Mathlib

/-!
# Discrete optimal transport, entropic regularisation, and score-matching blindness

Formalizes, for finite spaces:
1. Kantorovich *weak* duality and the complementary-slackness equivalence
   (`kantorovich_weak_duality`); strong duality is in `Formal.Physics.OptTransportDuality`;
2. the per-plan entropic sandwich `⟨C, π⟩ ≤ F_ε(π) ≤ ⟨C, π⟩ + ε * min (H a, H b)` with
   `F_ε(π) = ⟨C, π⟩ + ε D_KL(π ‖ a ⊗ b)` (`sinkhorn_entropic_sandwich`);
3. the KL excess identity `F_ε(π) - F_ε(π*) = ε D_KL(π ‖ π*)` for a feasible plan `π*` *assumed* to
   have Gibbs (Sinkhorn scaling) form (`sinkhorn_gibbs_optimality`); that Sinkhorn fixed points
   have this form is in `Formal.Physics.OptTransportDuality`;
4. the Wasserstein-TV sandwich on a finite space (`wasserstein_tv_sandwich`);
5. a pointwise envelope for the Fisher-divergence integrand of two separated unit-variance
   Gaussian mixtures with different mode weights (`score_mode_blindness`); the closed form of
   the score is taken as the definition (see Wenliang–Kanagawa 2020 for the phenomenon).
-/

open scoped BigOperators
open Finset

namespace Formal.Physics.OptTransport

/-- Shannon entropy `H(p) = - ∑ i, p i * log (p i)` (with `0 * log 0 = 0` in Mathlib). -/
noncomputable def shannonH {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  -∑ i : ι, p i * Real.log (p i)

/-- Discrete KL divergence `D_KL(p ‖ q) = ∑ i, p i * log (p i / q i)`. -/
noncomputable def klDiv {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * Real.log (p i / q i)

/-- **Theorem 1 (Kantorovich Weak Duality and Complementary Slackness).**
For any marginals `a : Fin m → ℝ`, `b : Fin n → ℝ`, cost matrix `C : Fin m → Fin n → ℝ`,
any valid coupling `π : Fin m → Fin n → ℝ` (`π i j ≥ 0`, row sums `a`, column sums `b`),
and any dual potentials `(u, v)` obeying `u i + v j ≤ C i j`:
(a) `∑ i, a i * u i + ∑ j, b j * v j ≤ ∑ i, ∑ j, π i j * C i j`;
(b) equality holds iff complementary slackness `π i j > 0 → u i + v j = C i j` holds. -/
theorem kantorovich_weak_duality {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (C : Fin m → Fin n → ℝ)
    (π : Fin m → Fin n → ℝ) (hπ_nn : ∀ i j, 0 ≤ π i j)
    (hrow : ∀ i, ∑ j : Fin n, π i j = a i) (hcol : ∀ j, ∑ i : Fin m, π i j = b j)
    (u : Fin m → ℝ) (v : Fin n → ℝ) (hdual : ∀ i j, u i + v j ≤ C i j) :
    ((∑ i : Fin m, a i * u i) + (∑ j : Fin n, b j * v j) ≤
      ∑ i : Fin m, ∑ j : Fin n, π i j * C i j) ∧
    (((∑ i : Fin m, a i * u i) + (∑ j : Fin n, b j * v j) =
      ∑ i : Fin m, ∑ j : Fin n, π i j * C i j) ↔
      ∀ i j, 0 < π i j → u i + v j = C i j) := by
  have hdual_eq : (∑ i : Fin m, a i * u i) + (∑ j : Fin n, b j * v j) =
      ∑ i : Fin m, ∑ j : Fin n, π i j * (u i + v j) := by
    have h1 : ∑ i : Fin m, a i * u i = ∑ i : Fin m, ∑ j : Fin n, π i j * u i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hrow i, Finset.sum_mul]
    have h2 : ∑ j : Fin n, b j * v j = ∑ i : Fin m, ∑ j : Fin n, π i j * v j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hcol j, Finset.sum_mul]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hgap : (∑ i : Fin m, ∑ j : Fin n, π i j * C i j) -
      ((∑ i : Fin m, a i * u i) + (∑ j : Fin n, b j * v j)) =
      ∑ i : Fin m, ∑ j : Fin n, π i j * (C i j - (u i + v j)) := by
    rw [hdual_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hterm_nn : ∀ i j, 0 ≤ π i j * (C i j - (u i + v j)) :=
    fun i j => mul_nonneg (hπ_nn i j) (sub_nonneg.mpr (hdual i j))
  have hle : (∑ i : Fin m, a i * u i) + (∑ j : Fin n, b j * v j) ≤
      ∑ i : Fin m, ∑ j : Fin n, π i j * C i j := by
    have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, π i j * (C i j - (u i + v j)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq i j hpos
    have hzero : ∑ i' : Fin m, ∑ j' : Fin n, π i' j' * (C i' j' - (u i' + v j')) = 0 := by
      linarith
    have hrow0 : ∑ j' : Fin n, π i j' * (C i j' - (u i + v j')) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
        Finset.sum_nonneg fun j' _ => hterm_nn i' j')).mp hzero i (Finset.mem_univ i)
    have hcell0 : π i j * (C i j - (u i + v j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hterm_nn i j')).mp hrow0 j (Finset.mem_univ j)
    have hsub0 : C i j - (u i + v j) = 0 :=
      (mul_eq_zero.mp hcell0).resolve_left (ne_of_gt hpos)
    linarith
  · intro hcs
    have hzero : ∑ i : Fin m, ∑ j : Fin n, π i j * (C i j - (u i + v j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rcases eq_or_lt_of_le (hπ_nn i j) with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [hcs i j hpos, sub_self, mul_zero]
    linarith

/-- Helper: elementary Gibbs/KL nonnegativity `∑ p i * log (p i / q i) ≥ 0` for
distributions `p, q` with `∑ p = ∑ q` and `p i > 0 → q i > 0`. -/
lemma klDiv_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i : ι, p i = ∑ i : ι, q i)
    (hsupp : ∀ i, 0 < p i → 0 < q i) :
    0 ≤ klDiv p q := by
  unfold klDiv
  have hterm : ∀ i : ι, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    rcases eq_or_lt_of_le (hp i) with h0 | hpos
    · rw [← h0, zero_mul, zero_sub]; linarith [hq i]
    · have hqi : 0 < q i := hsupp i hpos
      have hlog : Real.log (q i / p i) ≤ q i / p i - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hqi hpos)
      have hinv : Real.log (q i / p i) = -Real.log (p i / q i) := by
        rw [Real.log_div (ne_of_gt hqi) (ne_of_gt hpos),
          Real.log_div (ne_of_gt hpos) (ne_of_gt hqi)]
        ring
      have h1 : 1 - q i / p i ≤ Real.log (p i / q i) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
      have hsimp : p i * (1 - q i / p i) = p i - q i := by field_simp [ne_of_gt hpos]
      linarith
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_sub_distrib, hsum, sub_self] at hsum_le
  exact hsum_le

/-- **Theorem 2 (Entropic regularisation bias sandwich via mutual information).**
For any coupling `π` with positive marginals `a, b` (`∑ a = ∑ b = 1`, `π i j ≥ 0`) and
regularization `ε ≥ 0`, the mutual information `I(π) = D_KL(π ‖ a ⊗ b)` satisfies
`0 ≤ I(π) ≤ min (H(a)) (H(b))`. Consequently the entropic transport cost
`F_ε(π) = ⟨C, π⟩ + ε * I(π)` obeys the two-sided sandwich
`⟨C, π⟩ ≤ F_ε(π) ≤ ⟨C, π⟩ + ε * min (H(a)) (H(b))`. -/
theorem sinkhorn_entropic_sandwich {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (C : Fin m → Fin n → ℝ)
    (π : Fin m → Fin n → ℝ)
    (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ j, 0 < b j)
    (ha_sum : ∑ i : Fin m, a i = 1) (hb_sum : ∑ j : Fin n, b j = 1)
    (hπ_nn : ∀ i j, 0 ≤ π i j)
    (hrow : ∀ i, ∑ j : Fin n, π i j = a i) (hcol : ∀ j, ∑ i : Fin m, π i j = b j)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let prod : Fin m × Fin n → ℝ := fun z => a z.1 * b z.2
    let joint : Fin m × Fin n → ℝ := fun z => π z.1 z.2
    let cost := ∑ i : Fin m, ∑ j : Fin n, π i j * C i j
    let I_π := klDiv joint prod
    0 ≤ I_π ∧ I_π ≤ min (shannonH a) (shannonH b) ∧
      cost ≤ cost + ε * I_π ∧
      cost + ε * I_π ≤ cost + ε * min (shannonH a) (shannonH b) := by
  intro prod joint cost I_π
  have hsum_j : ∑ z : Fin m × Fin n, joint z = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ i : Fin m, ∑ j : Fin n, π i j = ∑ i : Fin m, a i :=
        Finset.sum_congr rfl fun i _ => hrow i
      _ = 1 := ha_sum
  have hsum_p : ∑ z : Fin m × Fin n, prod z = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ i : Fin m, ∑ j : Fin n, a i * b j = (∑ i : Fin m, a i) * (∑ j : Fin n, b j) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = 1 := by rw [ha_sum, hb_sum, mul_one]
  have hI_nn : 0 ≤ I_π :=
    klDiv_nonneg joint prod (fun z => hπ_nn z.1 z.2)
      (fun z => mul_nonneg (le_of_lt (ha_pos z.1)) (le_of_lt (hb_pos z.2)))
      (by linarith) (fun z _ => mul_pos (ha_pos z.1) (hb_pos z.2))
  -- Expand I(π) = ∑_{i,j} π_{ij} log(π_{ij} / a_i) - ∑_j b_j log b_j ≤ H(b)
  have hI_le_Hb : I_π ≤ shannonH b := by
    have hsplit : I_π = (∑ i : Fin m, ∑ j : Fin n, π i j * Real.log (π i j / a i)) + shannonH b := by
      dsimp [I_π, klDiv, joint, prod, shannonH]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i j, π i j * Real.log (π i j / (a i * b j)) =
          π i j * Real.log (π i j / a i) - π i j * Real.log (b j) := by
        intro i j
        rcases eq_or_lt_of_le (hπ_nn i j) with h0 | hpos
        · rw [← h0]; simp
        · rw [Real.log_div (ne_of_gt hpos) (ne_of_gt (mul_pos (ha_pos i) (hb_pos j))),
            Real.log_mul (ne_of_gt (ha_pos i)) (ne_of_gt (hb_pos j)),
            Real.log_div (ne_of_gt hpos) (ne_of_gt (ha_pos i))]
          ring
      have hb_sum_eq : ∑ i : Fin m, ∑ j : Fin n, π i j * Real.log (b j) =
          ∑ j : Fin n, b j * Real.log (b j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, hcol j]
      have h1 : ∑ i : Fin m, ∑ j : Fin n, π i j * Real.log (π i j / (a i * b j)) =
          (∑ i : Fin m, ∑ j : Fin n, π i j * Real.log (π i j / a i)) -
          (∑ i : Fin m, ∑ j : Fin n, π i j * Real.log (b j)) := by
        simp_rw [hterm, Finset.sum_sub_distrib]
      linarith
    -- Since π i j ≤ a i for all i, j, log (π i j / a i) ≤ 0 whenever π i j > 0
    have hcond_le : ∑ i : Fin m, ∑ j : Fin n, π i j * Real.log (π i j / a i) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      rcases eq_or_lt_of_le (hπ_nn i j) with h0 | hpos
      · rw [← h0, zero_mul]
      · have hle : π i j ≤ a i := by
          rw [← hrow i]
          exact Finset.single_le_sum (f := fun j' => π i j') (fun j' _ => hπ_nn i j') (Finset.mem_univ j)
        have hdiv_le : π i j / a i ≤ 1 := (div_le_one (ha_pos i)).mpr hle
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos)
          (Real.log_nonpos (div_nonneg (le_of_lt hpos) (le_of_lt (ha_pos i))) hdiv_le)
    linarith
  have hI_le_Ha : I_π ≤ shannonH a := by
    have hsplit : I_π = (∑ i : Fin m, ∑ j : Fin n, π i j * Real.log (π i j / b j)) + shannonH a := by
      dsimp [I_π, klDiv, joint, prod, shannonH]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i j, π i j * Real.log (π i j / (a i * b j)) =
          π i j * Real.log (π i j / b j) - π i j * Real.log (a i) := by
        intro i j
        rcases eq_or_lt_of_le (hπ_nn i j) with h0 | hpos
        · rw [← h0]; simp
        · rw [Real.log_div (ne_of_gt hpos) (ne_of_gt (mul_pos (ha_pos i) (hb_pos j))),
            Real.log_mul (ne_of_gt (ha_pos i)) (ne_of_gt (hb_pos j)),
            Real.log_div (ne_of_gt hpos) (ne_of_gt (hb_pos j))]
          ring
      have ha_sum_eq : ∑ i : Fin m, ∑ j : Fin n, π i j * Real.log (a i) =
          ∑ i : Fin m, a i * Real.log (a i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, hrow i]
      have h1 : ∑ i : Fin m, ∑ j : Fin n, π i j * Real.log (π i j / (a i * b j)) =
          (∑ i : Fin m, ∑ j : Fin n, π i j * Real.log (π i j / b j)) -
          (∑ i : Fin m, ∑ j : Fin n, π i j * Real.log (a i)) := by
        simp_rw [hterm, Finset.sum_sub_distrib]
      linarith
    have hcond_le : ∑ i : Fin m, ∑ j : Fin n, π i j * Real.log (π i j / b j) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      rcases eq_or_lt_of_le (hπ_nn i j) with h0 | hpos
      · rw [← h0, zero_mul]
      · have hle : π i j ≤ b j := by
          rw [← hcol j]
          exact Finset.single_le_sum (f := fun i' => π i' j) (fun i' _ => hπ_nn i' j) (Finset.mem_univ i)
        have hdiv_le : π i j / b j ≤ 1 := (div_le_one (hb_pos j)).mpr hle
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos)
          (Real.log_nonpos (div_nonneg (le_of_lt hpos) (le_of_lt (hb_pos j))) hdiv_le)
    linarith
  have hI_min : I_π ≤ min (shannonH a) (shannonH b) := le_min hI_le_Ha hI_le_Hb
  refine ⟨hI_nn, hI_min, ?_, ?_⟩
  · linarith [mul_nonneg hε hI_nn]
  · linarith [mul_le_mul_of_nonneg_left hI_min hε]

/-- **Theorem 3 (Gibbs-form couplings minimise the entropic objective: KL excess identity).**
If a coupling `πStar` with marginals `(a, b)` takes the Sinkhorn Gibbs-scaling form
`πStar i j = a i * b j * exp ((u i + v j - C i j) / ε)` (`ε > 0`), then every feasible
coupling `π` with the same marginals satisfies the exact Bregman–KL identity
`F_ε(π) - F_ε(πStar) = ε * D_KL(π ‖ πStar) ≥ 0`. -/
theorem sinkhorn_gibbs_optimality {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (C : Fin m → Fin n → ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ j, 0 < b j)
    (πStar π : Fin m → Fin n → ℝ)
    (hgibbs : ∀ i j, πStar i j = a i * b j * Real.exp ((u i + v j - C i j) / ε))
    (hπ_nn : ∀ i j, 0 ≤ π i j)
    (hrow_s : ∀ i, ∑ j : Fin n, πStar i j = a i) (hcol_s : ∀ j, ∑ i : Fin m, πStar i j = b j)
    (hrow : ∀ i, ∑ j : Fin n, π i j = a i) (hcol : ∀ j, ∑ i : Fin m, π i j = b j) :
    let prod : Fin m × Fin n → ℝ := fun z => a z.1 * b z.2
    let F : (Fin m → Fin n → ℝ) → ℝ := fun γ =>
      (∑ i : Fin m, ∑ j : Fin n, γ i j * C i j) +
        ε * klDiv (fun z : Fin m × Fin n => γ z.1 z.2) prod
    F π - F πStar =
      ε * klDiv (fun z : Fin m × Fin n => π z.1 z.2) (fun z : Fin m × Fin n => πStar z.1 z.2) ∧
      F πStar ≤ F π := by
  intro prod F
  have hπStar_pos : ∀ i j, 0 < πStar i j := fun i j => by
    rw [hgibbs i j]; exact mul_pos (mul_pos (ha_pos i) (hb_pos j)) (Real.exp_pos _)
  -- Key identity: for any coupling γ with marginals (a, b),
  -- F γ = ∑ a_i u_i + ∑ b_j v_j + ε * D_KL(γ ‖ πStar)
  have hident : ∀ γ : Fin m → Fin n → ℝ, (∀ i j, 0 ≤ γ i j) →
      (∀ i, ∑ j : Fin n, γ i j = a i) → (∀ j, ∑ i : Fin m, γ i j = b j) →
      F γ = (∑ i : Fin m, a i * u i) + (∑ j : Fin n, b j * v j) +
        ε * klDiv (fun z : Fin m × Fin n => γ z.1 z.2) (fun z : Fin m × Fin n => πStar z.1 z.2) := by
    intro γ hγ_nn hγr hγc
    dsimp [F, klDiv, prod]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hdual : (∑ i : Fin m, a i * u i) + (∑ j : Fin n, b j * v j) =
        ∑ i : Fin m, ∑ j : Fin n, γ i j * (u i + v j) := by
      have h1 : ∑ i : Fin m, a i * u i = ∑ i : Fin m, ∑ j : Fin n, γ i j * u i :=
        Finset.sum_congr rfl fun i _ => by rw [← hγr i, Finset.sum_mul]
      have h2 : ∑ j : Fin n, b j * v j = ∑ i : Fin m, ∑ j : Fin n, γ i j * v j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [← hγc j, Finset.sum_mul]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdual, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_lt_of_le (hγ_nn i j) with h0 | hpos
    · rw [← h0]; ring
    · have hlog_s : Real.log (πStar i j / (a i * b j)) = (u i + v j - C i j) / ε := by
        rw [hgibbs i j, mul_div_cancel_left₀ _ (ne_of_gt (mul_pos (ha_pos i) (hb_pos j))),
          Real.log_exp]
      have hlog_split : Real.log (γ i j / (a i * b j)) =
          Real.log (γ i j / πStar i j) + Real.log (πStar i j / (a i * b j)) := by
        rw [Real.log_div (ne_of_gt hpos) (ne_of_gt (mul_pos (ha_pos i) (hb_pos j))),
          Real.log_div (ne_of_gt hpos) (ne_of_gt (hπStar_pos i j)),
          Real.log_div (ne_of_gt (hπStar_pos i j)) (ne_of_gt (mul_pos (ha_pos i) (hb_pos j)))]
        ring
      rw [hlog_split, hlog_s]
      field_simp [ne_of_gt hε]
      ring
  have h1 := hident π hπ_nn hrow hcol
  have h2 := hident πStar (fun i j => le_of_lt (hπStar_pos i j)) hrow_s hcol_s
  have hkl0 : klDiv (fun z : Fin m × Fin n => πStar z.1 z.2) (fun z => πStar z.1 z.2) = 0 := by
    unfold klDiv
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [div_self (ne_of_gt (hπStar_pos z.1 z.2)), Real.log_one, mul_zero]
  have hsum_eq : ∑ z : Fin m × Fin n, π z.1 z.2 = ∑ z : Fin m × Fin n, πStar z.1 z.2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrow i, hrow_s i]
  have hkl_nn : 0 ≤ klDiv (fun z : Fin m × Fin n => π z.1 z.2) (fun z => πStar z.1 z.2) :=
    klDiv_nonneg _ _ (fun z => hπ_nn z.1 z.2) (fun z => le_of_lt (hπStar_pos z.1 z.2))
      hsum_eq (fun z _ => hπStar_pos z.1 z.2)
  have hexact : F π - F πStar =
      ε * klDiv (fun z : Fin m × Fin n => π z.1 z.2) (fun z : Fin m × Fin n => πStar z.1 z.2) := by
    rw [h1, h2, hkl0]; ring
  exact ⟨hexact, by nlinarith⟩

/-- Total variation distance `(1 / 2) ∑ i, |a i - b i|` on a finite state space. -/
noncomputable def tvDist {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, |a i - b i|

/-- **Theorem 4 (Wasserstein–Total-Variation Metric Sandwich).**
On any finite space with metric/cost `d : Fin n → Fin n → ℝ` (`d i i = 0`, `d_min ≤ d i j`
for `i ≠ j`, `d i j ≤ D_max` for all `i, j`):
(a) every coupling `π` of `(a, b)` satisfies `d_min * TV(a, b) ≤ ∑_{i,j} π i j * d i j`;
(b) if `TV(a, b) > 0`, the maximal-overlap coupling (not claimed W₁-optimal) achieves
    `∑_{i,j} π_opt i j * d i j ≤ D_max * TV(a, b)`. -/
theorem wasserstein_tv_sandwich {n : ℕ}
    (a b : Fin n → ℝ) (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i)
    (ha_sum : ∑ i : Fin n, a i = 1) (hb_sum : ∑ i : Fin n, b i = 1)
    (d : Fin n → Fin n → ℝ) {d_min D_max : ℝ} (hd_min : 0 ≤ d_min) (_hD_max : 0 ≤ D_max)
    (hd_diag : ∀ i, d i i = 0)
    (hd_lo : ∀ i j, i ≠ j → d_min ≤ d i j)
    (hd_hi : ∀ i j, d i j ≤ D_max)
    (π : Fin n → Fin n → ℝ) (hπ_nn : ∀ i j, 0 ≤ π i j)
    (hrow : ∀ i, ∑ j : Fin n, π i j = a i) (hcol : ∀ j, ∑ i : Fin n, π i j = b j) :
    d_min * tvDist a b ≤ ∑ i : Fin n, ∑ j : Fin n, π i j * d i j ∧
      ∃ πStar : Fin n → Fin n → ℝ,
        (∀ i j, 0 ≤ πStar i j) ∧
        (∀ i, ∑ j : Fin n, πStar i j = a i) ∧
        (∀ j, ∑ i : Fin n, πStar i j = b j) ∧
        ∑ i : Fin n, ∑ j : Fin n, πStar i j * d i j ≤ D_max * tvDist a b := by
  classical
  -- Identity: ∑ min(a_i, b_i) = 1 - TV(a, b)
  have hmin_sum : ∑ i : Fin n, min (a i) (b i) = 1 - tvDist a b := by
    have hpt : ∀ i : Fin n, min (a i) (b i) = (a i + b i - |a i - b i|) / 2 := fun i => by
      rcases le_total (a i) (b i) with hab | hba
      · rw [min_eq_left hab, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right hba, abs_of_nonneg (by linarith)]; ring
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ha_sum, hb_sum]
    unfold tvDist; ring
  have hpos_sum : ∑ i : Fin n, max 0 (a i - b i) = tvDist a b := by
    have hpt : ∀ i : Fin n, max 0 (a i - b i) = a i - min (a i) (b i) := fun i => by
      rcases le_total (a i) (b i) with hab | hba
      · rw [min_eq_left hab, max_eq_left (by linarith)]; ring
      · rw [min_eq_right hba, max_eq_right (by linarith)]
    simp_rw [hpt, Finset.sum_sub_distrib, ha_sum, hmin_sum]; ring
  have hneg_sum : ∑ j : Fin n, max 0 (b j - a j) = tvDist a b := by
    have hpt : ∀ j : Fin n, max 0 (b j - a j) = b j - min (a j) (b j) := fun j => by
      rcases le_total (a j) (b j) with hab | hba
      · rw [min_eq_left hab, max_eq_right (by linarith)]
      · rw [min_eq_right hba, max_eq_left (by linarith)]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hb_sum, hmin_sum]; ring
  constructor
  · -- Part (a): off-diagonal mass is ≥ TV(a, b) since π i i ≤ min (a i) (b i)
    have hdiag_le : ∑ i : Fin n, π i i ≤ 1 - tvDist a b := by
      rw [← hmin_sum]
      refine Finset.sum_le_sum fun i _ => le_min ?_ ?_
      · rw [← hrow i]
        exact Finset.single_le_sum (f := fun j => π i j) (fun j _ => hπ_nn i j) (Finset.mem_univ i)
      · rw [← hcol i]
        exact Finset.single_le_sum (f := fun j => π j i) (fun j _ => hπ_nn j i) (Finset.mem_univ i)
    have htot : ∑ i : Fin n, ∑ j : Fin n, π i j = 1 := by
      calc ∑ i : Fin n, ∑ j : Fin n, π i j = ∑ i : Fin n, a i :=
            Finset.sum_congr rfl fun i _ => hrow i
        _ = 1 := ha_sum
    have hoff : tvDist a b ≤ ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else π i j := by
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, π i j =
          (∑ i : Fin n, π i i) + (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else π i j) := by
        have h1 : ∀ i : Fin n, ∑ j : Fin n, π i j =
            π i i + ∑ j : Fin n, if i = j then 0 else π i j := by
          intro i
          have h2 : ∑ j : Fin n, (if i = j then π i j else 0) +
              ∑ j : Fin n, (if i = j then 0 else π i j) = ∑ j : Fin n, π i j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          have h3 : ∑ j : Fin n, (if i = j then π i j else 0) = π i i := by simp
          linarith
        simp_rw [h1, Finset.sum_add_distrib]
      linarith
    calc
      d_min * tvDist a b
          ≤ d_min * ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else π i j :=
              mul_le_mul_of_nonneg_left hoff hd_min
      _ = ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else π i j * d_min := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, π i j * d i j := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              by_cases hij : i = j
              · subst hij; simp [hd_diag]
              · simp only [hij, ↓reduceIte]
                exact mul_le_mul_of_nonneg_left (hd_lo i j hij) (hπ_nn i j)
  · -- Part (b): explicit maximal-overlap coupling πStar
    by_cases htv : tvDist a b = 0
    · -- a = b, so diagonal coupling has zero cost
      have hab : ∀ i, a i = b i := by
        have hsum0 : ∑ i : Fin n, |a i - b i| = 0 := by unfold tvDist at htv; linarith
        intro i
        have hi0 : |a i - b i| = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg _)).mp hsum0 i (Finset.mem_univ i)
        linarith [abs_eq_zero.mp hi0]
      refine ⟨fun i j => if i = j then a i else 0, ?_, ?_, ?_, ?_⟩
      · intro i j; dsimp; split_ifs; exact ha_nn i; exact le_rfl
      · intro i; simp
      · intro j; simp [hab j]
      · rw [htv, mul_zero]
        have hz : ∑ i : Fin n, ∑ j : Fin n, (if i = j then a i else 0) * d i j = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          split_ifs with h
          · subst h; rw [hd_diag, mul_zero]
          · rw [zero_mul]
        linarith
    · have htv_pos : 0 < tvDist a b := by
        have hnn : 0 ≤ tvDist a b := by
          unfold tvDist; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => abs_nonneg _)
        exact lt_of_le_of_ne hnn (Ne.symm htv)
      let πStar : Fin n → Fin n → ℝ := fun i j =>
        (if i = j then min (a i) (b i) else 0) +
        max 0 (a i - b i) * max 0 (b j - a j) / tvDist a b
      refine ⟨πStar, ?_, ?_, ?_, ?_⟩
      · intro i j
        dsimp [πStar]
        have h1 : 0 ≤ if i = j then min (a i) (b i) else 0 := by
          split_ifs; exact le_min (ha_nn i) (hb_nn i); exact le_rfl
        have h2 : 0 ≤ max 0 (a i - b i) * max 0 (b j - a j) / tvDist a b :=
          div_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _)) (le_of_lt htv_pos)
        linarith
      · intro i
        dsimp [πStar]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i,
          ← Finset.sum_div, ← Finset.mul_sum, hneg_sum,
          mul_div_cancel_right₀ _ (ne_of_gt htv_pos)]
        simp only [Finset.mem_univ, ↓reduceIte]
        rcases le_total (a i) (b i) with hab | hba
        · rw [min_eq_left hab, max_eq_left (by linarith), add_zero]
        · rw [min_eq_right hba, max_eq_right (by linarith)]; ring
      · intro j
        dsimp [πStar]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j,
          ← Finset.sum_div, ← Finset.sum_mul, hpos_sum,
          mul_div_cancel_left₀ _ (ne_of_gt htv_pos)]
        simp only [Finset.mem_univ, ↓reduceIte]
        rcases le_total (a j) (b j) with hab | hba
        · rw [min_eq_left hab, max_eq_right (by linarith)]; ring
        · rw [min_eq_right hba, max_eq_left (by linarith), add_zero]
      · calc
          ∑ i : Fin n, ∑ j : Fin n, πStar i j * d i j
              = ∑ i : Fin n, ∑ j : Fin n,
                  (max 0 (a i - b i) * max 0 (b j - a j) / tvDist a b) * d i j := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                dsimp [πStar]
                by_cases hij : i = j
                · subst hij; simp [hd_diag]
                · simp [hij]
          _ ≤ ∑ i : Fin n, ∑ j : Fin n,
                (max 0 (a i - b i) * max 0 (b j - a j) / tvDist a b) * D_max := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                exact mul_le_mul_of_nonneg_left (hd_hi i j)
                  (div_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _)) (le_of_lt htv_pos))
          _ = D_max * tvDist a b := by
                have hfac : ∑ i : Fin n, ∑ j : Fin n,
                    (max 0 (a i - b i) * max 0 (b j - a j) / tvDist a b) * D_max =
                    ((∑ i : Fin n, max 0 (a i - b i)) * (∑ j : Fin n, max 0 (b j - a j)) /
                      tvDist a b) * D_max := by
                  have h1 : ∀ i : Fin n,
                      ∑ j : Fin n, (max 0 (a i - b i) * max 0 (b j - a j) / tvDist a b) * D_max =
                      max 0 (a i - b i) * ((∑ j : Fin n, max 0 (b j - a j)) / tvDist a b * D_max) := by
                    intro i
                    rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ => by ring
                  simp_rw [h1, ← Finset.sum_mul]
                  ring
                rw [hfac, hpos_sum, hneg_sum]
                field_simp [ne_of_gt htv_pos]

/-- **Theorem 5 (Score-matching mode-weight blindness: pointwise Fisher-integrand envelope).**
Consider two 1D symmetric Gaussian mixtures with unit variance and mode separation `2 μ`:
`p_w(x) = (2π)^{-1/2} (w exp(-(x + μ)²/2) + (1 - w) exp(-(x - μ)²/2))`
with mode weights `w, w' ∈ (0, 1)`. Their score difference `s_w(x) - s_{w'}(x)` (the closed form of `(log p_w)'`, taken as the definition `s_w` below) obeys
the exact cancellation identity, and for EVERY `x ∈ ℝ` the Fisher-divergence integrand obeys
`p_w(x) * (s_w(x) - s_{w'}(x))² ≤ C(w, w', μ) * exp(-μ² / 2) * (exp(-x² / 2) / √(2π))`,
where `C(w, w', μ) = μ² (w - w')² / (2 √(w (1 - w)) w' (1 - w'))`.
(Integrating this pointwise envelope over `x` is not done in this file.) -/
theorem score_mode_blindness {w w' μ : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hw'0 : 0 < w') (hw'1 : w' < 1) (x : ℝ) :
    let φ : ℝ := Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi)
    let A : ℝ := (1 - w) * Real.exp (μ * x) + w * Real.exp (-(μ * x))
    let A' : ℝ := (1 - w') * Real.exp (μ * x) + w' * Real.exp (-(μ * x))
    let p_w : ℝ := φ * Real.exp (-(μ ^ 2) / 2) * A
    let s_w : ℝ := -x + μ * ((1 - w) * Real.exp (μ * x) - w * Real.exp (-(μ * x))) / A
    let s_w' : ℝ := -x + μ * ((1 - w') * Real.exp (μ * x) - w' * Real.exp (-(μ * x))) / A'
    s_w - s_w' = 2 * μ * (w' - w) / (A * A') ∧
      p_w * (s_w - s_w') ^ 2 ≤
        (μ ^ 2 * (w' - w) ^ 2 / (2 * Real.sqrt (w * (1 - w)) * (w' * (1 - w')))) *
          Real.exp (-(μ ^ 2) / 2) * φ := by
  intro φ A A' p_w s_w s_w'
  have h1w : 0 < 1 - w := by linarith
  have h1w' : 0 < 1 - w' := by linarith
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA'_pos : 0 < A' := by dsimp [A']; positivity
  have hφ_nn : 0 ≤ φ := by dsimp [φ]; positivity
  -- Step 1: exact cancellation of e^{2μx} and e^{-2μx} in the score difference
  have hdiff : s_w - s_w' = 2 * μ * (w' - w) / (A * A') := by
    dsimp [s_w, s_w']
    have hnum :
        ((1 - w) * Real.exp (μ * x) - w * Real.exp (-(μ * x))) * A' -
        ((1 - w') * Real.exp (μ * x) - w' * Real.exp (-(μ * x))) * A = 2 * (w' - w) := by
      dsimp [A, A']
      have hexp1 : Real.exp (μ * x) * Real.exp (-(μ * x)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hexp2 : Real.exp (-(μ * x)) * Real.exp (μ * x) = 1 := by
        rw [mul_comm, hexp1]
      nlinarith
    field_simp [ne_of_gt hA_pos, ne_of_gt hA'_pos]
    have hkey := congrArg (fun t => μ * t) hnum
    have hcomm : x * μ = μ * x := mul_comm x μ
    rw [hcomm]
    linarith
  -- Step 2: AM-GM lower bounds A ≥ 2 √(w(1-w)) and A' ≥ 2 √(w'(1-w'))
  have hamgm : ∀ a b : ℝ, 0 < a → 0 < b →
      2 * Real.sqrt (a * b) ≤ a * Real.exp (μ * x) + b * Real.exp (-(μ * x)) := by
    intro a b ha hb
    have hsq : 0 ≤ (Real.sqrt (a * Real.exp (μ * x)) - Real.sqrt (b * Real.exp (-(μ * x)))) ^ 2 :=
      sq_nonneg _
    have hs1 : (Real.sqrt (a * Real.exp (μ * x))) ^ 2 = a * Real.exp (μ * x) :=
      Real.sq_sqrt (by positivity)
    have hs2 : (Real.sqrt (b * Real.exp (-(μ * x)))) ^ 2 = b * Real.exp (-(μ * x)) :=
      Real.sq_sqrt (by positivity)
    have hmul : Real.sqrt (a * Real.exp (μ * x)) * Real.sqrt (b * Real.exp (-(μ * x))) =
        Real.sqrt (a * b) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have hexp : Real.exp (μ * x) * Real.exp (-(μ * x)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        a * Real.exp (μ * x) * (b * Real.exp (-(μ * x)))
            = a * b * (Real.exp (μ * x) * Real.exp (-(μ * x))) := by ring
        _ = a * b := by rw [hexp, mul_one]
    nlinarith
  have hA_lb : 2 * Real.sqrt (w * (1 - w)) ≤ A := by
    have := hamgm (1 - w) w h1w hw0
    rwa [mul_comm (1 - w) w] at this
  have hA'_lb : 2 * Real.sqrt (w' * (1 - w')) ≤ A' := by
    have := hamgm (1 - w') w' h1w' hw'0
    rwa [mul_comm (1 - w') w'] at this
  have hden_lb : 8 * Real.sqrt (w * (1 - w)) * (w' * (1 - w')) ≤ A * A' ^ 2 := by
    have hA'2 : 4 * (w' * (1 - w')) ≤ A' ^ 2 := by
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (w' * (1 - w'))]) hA'_lb
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hmul := mul_le_mul hA_lb hA'2 (by positivity) (le_of_lt hA_pos)
    linarith
  have hden_pos : 0 < 8 * Real.sqrt (w * (1 - w)) * (w' * (1 - w')) := by positivity
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  have hsimp : p_w * (2 * μ * (w' - w) / (A * A')) ^ 2 =
      (4 * μ ^ 2 * (w' - w) ^ 2 / (A * A' ^ 2)) * Real.exp (-(μ ^ 2) / 2) * φ := by
    dsimp [p_w]
    field_simp [ne_of_gt hA_pos, ne_of_gt hA'_pos]
    ring
  rw [hsimp]
  have hfrac : 4 * μ ^ 2 * (w' - w) ^ 2 / (A * A' ^ 2) ≤
      μ ^ 2 * (w' - w) ^ 2 / (2 * Real.sqrt (w * (1 - w)) * (w' * (1 - w'))) := by
    have h1 : 4 * μ ^ 2 * (w' - w) ^ 2 / (A * A' ^ 2) ≤
        4 * μ ^ 2 * (w' - w) ^ 2 / (8 * Real.sqrt (w * (1 - w)) * (w' * (1 - w'))) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_lb
    have h2 : 4 * μ ^ 2 * (w' - w) ^ 2 / (8 * Real.sqrt (w * (1 - w)) * (w' * (1 - w'))) =
        μ ^ 2 * (w' - w) ^ 2 / (2 * Real.sqrt (w * (1 - w)) * (w' * (1 - w'))) := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (mul_pos hw0 h1w)), ne_of_gt hw'0, ne_of_gt h1w']
      ring
    linarith
  have hfac_nn : 0 ≤ Real.exp (-(μ ^ 2) / 2) * φ := mul_nonneg (le_of_lt (Real.exp_pos _)) hφ_nn
  have hmul := mul_le_mul_of_nonneg_right hfrac hfac_nn
  linarith [show (4 * μ ^ 2 * (w' - w) ^ 2 / (A * A' ^ 2)) * (Real.exp (-(μ ^ 2) / 2) * φ) =
      (4 * μ ^ 2 * (w' - w) ^ 2 / (A * A' ^ 2)) * Real.exp (-(μ ^ 2) / 2) * φ by ring,
    show (μ ^ 2 * (w' - w) ^ 2 / (2 * Real.sqrt (w * (1 - w)) * (w' * (1 - w')))) *
      (Real.exp (-(μ ^ 2) / 2) * φ) =
      (μ ^ 2 * (w' - w) ^ 2 / (2 * Real.sqrt (w * (1 - w)) * (w' * (1 - w')))) *
        Real.exp (-(μ ^ 2) / 2) * φ by ring]

end Formal.Physics.OptTransport
