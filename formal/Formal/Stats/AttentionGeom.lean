import Mathlib

/-!
# Attention Window Truncation, Softmax Geometry, Rank Collapse, and Linear-Attention Walls

Formalizes five sharp architectural barriers for self-attention and multi-head transformers:
1. Local-window attention truncation exact TV distance `TV(p, q) = η` and output drift
   `‖O_win - O_full‖ ≤ 2 η max_j ‖v_j‖`;
2. Softmax shift invariance, log-sum-exp sharp `[max, max + log n]` sandwich, and
   exact `1`-Lipschitz continuity of `LSE` in `ℓ_∞`;
3. Dobrushin / Dong–Cordonnier–Loukas attention convex-hull diameter contraction
   `‖(A V)_i - (A V)_{i'}‖ ≤ (1 - δ) max_{a,b} ‖V_a - V_b‖` (rank-collapse barrier);
4. Linear-attention rank-`d` expressivity wall: approximating `I_N` by any rank-`d` matrix
   `Q Kᵀ` (`d ≤ N`) incurs Frobenius squared error `≥ N - d`;
5. Multi-head head-drop perturbation ceiling and orthogonal-head Pythagorean energy sum.
-/

open scoped BigOperators
open Finset

namespace Formal.Stats.AttentionGeom

/-- **Theorem 1 (Exact Local-Window Attention Truncation TV & Output Error Bound).**
Let `p : Fin n → ℝ` be an attention probability distribution (`p j ≥ 0`, `∑ j, p j = 1`),
`W : Finset (Fin n)` a local window with out-of-window attention mass
`η = ∑ j ∈ Wᶜ, p j < 1`, and `q j = if j ∈ W then p j / (1 - η) else 0` the renormalized
windowed attention weights. Then:
(a) `∑ j, q j = 1` and the exact `ℓ₁` discrepancy is `∑ j, |q j - p j| = 2 * η`
    (so `TV(p, q) = η`);
(b) for any value vectors `v : Fin n → E` with `‖v j‖ ≤ M`, the windowed attention output
    obeys `‖(∑ j, q j • v j) - (∑ j, p j • v j)‖ ≤ 2 * η * M`. -/
theorem window_truncation_error {n : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin n → ℝ) (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : Fin n, p j = 1)
    (W : Finset (Fin n)) (hη_lt : ∑ j ∈ Wᶜ, p j < 1)
    (v : Fin n → E) {M : ℝ} (hv : ∀ j, ‖v j‖ ≤ M) :
    let η : ℝ := ∑ j ∈ Wᶜ, p j
    let q : Fin n → ℝ := fun j => if j ∈ W then p j / (1 - η) else 0
    (∑ j : Fin n, q j = 1) ∧
      (∑ j : Fin n, |q j - p j| = 2 * η) ∧
      ‖(∑ j : Fin n, q j • v j) - (∑ j : Fin n, p j • v j)‖ ≤ 2 * η * M := by
  classical
  intro η q
  have h1m_pos : 0 < 1 - η := by dsimp [η]; linarith
  have hη_nn : 0 ≤ η := Finset.sum_nonneg fun j _ => hp_nn j
  have hW_sum : ∑ j ∈ W, p j = 1 - η := by
    have hsplit : (∑ j ∈ W, p j) + (∑ j ∈ Wᶜ, p j) = ∑ j : Fin n, p j := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    dsimp [η]; linarith
  have hq_sum : ∑ j : Fin n, q j = 1 := by
    have hsplit : ∑ j : Fin n, q j = (∑ j ∈ W, q j) + (∑ j ∈ Wᶜ, q j) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [hsplit]
    have h1 : ∑ j ∈ W, q j = (∑ j ∈ W, p j) / (1 - η) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => by simp [q, hj]
    have h2 : ∑ j ∈ Wᶜ, q j = 0 := by
      refine Finset.sum_eq_zero fun j hj => by simp [q, Finset.mem_compl.mp hj]
    rw [h1, h2, add_zero, hW_sum, div_self (ne_of_gt h1m_pos)]
  have hl1 : ∑ j : Fin n, |q j - p j| = 2 * η := by
    have hsplit : ∑ j : Fin n, |q j - p j| =
        (∑ j ∈ W, |q j - p j|) + (∑ j ∈ Wᶜ, |q j - p j|) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [hsplit]
    have h1 : ∑ j ∈ W, |q j - p j| = η := by
      have hterm : ∀ j ∈ W, |q j - p j| = p j * (η / (1 - η)) := by
        intro j hj
        have hdiff : q j - p j = p j * (η / (1 - η)) := by
          simp only [q, hj, ↓reduceIte]
          field_simp [ne_of_gt h1m_pos]
          ring
        rw [hdiff, abs_of_nonneg (mul_nonneg (hp_nn j) (div_nonneg hη_nn (le_of_lt h1m_pos)))]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hW_sum]
      field_simp [ne_of_gt h1m_pos]
    have h2 : ∑ j ∈ Wᶜ, |q j - p j| = η := by
      have hterm : ∀ j ∈ Wᶜ, |q j - p j| = p j := by
        intro j hj
        have hj' : j ∉ W := Finset.mem_compl.mp hj
        simp only [q, hj', ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg (hp_nn j)]
      rw [Finset.sum_congr rfl hterm]
    linarith
  refine ⟨hq_sum, hl1, ?_⟩
  have hdiff : (∑ j : Fin n, q j • v j) - (∑ j : Fin n, p j • v j) =
      ∑ j : Fin n, (q j - p j) • v j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
  rw [hdiff]
  calc
    ‖∑ j : Fin n, (q j - p j) • v j‖
        ≤ ∑ j : Fin n, ‖(q j - p j) • v j‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, |q j - p j| * ‖v j‖ := by
        refine Finset.sum_congr rfl fun j _ => by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin n, |q j - p j| * M :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j : Fin n, |q j - p j|) * M := (Finset.sum_mul _ _ _).symm
    _ = 2 * η * M := by rw [hl1]

/-- Softmax probability vector on `Fin n`. -/
noncomputable def softmax {n : ℕ} (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.exp (z i) / ∑ j : Fin n, Real.exp (z j)

/-- Log-sum-exp potential `log (∑ j, exp (z j))`. -/
noncomputable def logSumExp {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  Real.log (∑ j : Fin n, Real.exp (z j))

/-- **Theorem 2 (Softmax Shift Invariance, LSE Sharp Sandwich, and 1-Lipschitz Continuity).**
For any nonempty index size `n ≥ 1`, logits `z, z' : Fin n → ℝ`, and shift `c ∈ ℝ`:
(a) `softmax (fun i => z i + c) = softmax z`;
(b) `max_i z_i ≤ logSumExp z ≤ max_i z_i + log n`;
(c) if `|z' i - z i| ≤ δ` for all `i`, then `|logSumExp z' - logSumExp z| ≤ δ`. -/
theorem softmax_shift_and_lip {n : ℕ} (hn : 0 < n) (z z' : Fin n → ℝ) (c : ℝ)
    {δ : ℝ} (hδ : ∀ i : Fin n, |z' i - z i| ≤ δ) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    let M : ℝ := Finset.univ.sup' hne z
    softmax (fun i => z i + c) = softmax z ∧
      M ≤ logSumExp z ∧ logSumExp z ≤ M + Real.log (n : ℝ) ∧
      |logSumExp z' - logSumExp z| ≤ δ := by
  intro hne M
  have hsum_pos : ∀ w : Fin n → ℝ, 0 < ∑ j : Fin n, Real.exp (w j) := fun w =>
    Finset.sum_pos (fun j _ => Real.exp_pos (w j)) hne
  have hshift : softmax (fun i => z i + c) = softmax z := by
    ext i
    unfold softmax
    have hnum : Real.exp (z i + c) = Real.exp c * Real.exp (z i) := by
      rw [Real.exp_add]; ring
    have hden : ∑ j : Fin n, Real.exp (z j + c) = Real.exp c * ∑ j : Fin n, Real.exp (z j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Real.exp_add]; ring
    rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos c))]
  have hlo : M ≤ logSumExp z := by
    rcases Finset.exists_mem_eq_sup' hne z with ⟨i0, hi0, hM⟩
    have hle : Real.exp M ≤ ∑ j : Fin n, Real.exp (z j) := by
      dsimp [M]; rw [hM]
      exact Finset.single_le_sum (f := fun j => Real.exp (z j))
        (fun j _ => le_of_lt (Real.exp_pos _)) hi0
    have hlog := Real.log_le_log (Real.exp_pos M) hle
    rwa [Real.log_exp] at hlog
  have hhi : logSumExp z ≤ M + Real.log (n : ℝ) := by
    have hle : ∑ j : Fin n, Real.exp (z j) ≤ (n : ℝ) * Real.exp M := by
      calc
        ∑ j : Fin n, Real.exp (z j) ≤ ∑ _j : Fin n, Real.exp M :=
            Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr (Finset.le_sup' z (Finset.mem_univ j))
        _ = (n : ℝ) * Real.exp M := by simp
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog := Real.log_le_log (hsum_pos z) hle
    rw [Real.log_mul (ne_of_gt hnpos) (ne_of_gt (Real.exp_pos M)), Real.log_exp] at hlog
    unfold logSumExp; linarith
  have hstep : ∀ a b : Fin n → ℝ, (∀ i, a i ≤ b i + δ) → logSumExp a ≤ logSumExp b + δ := by
    intro a b hab
    have hle : ∑ j : Fin n, Real.exp (a j) ≤ Real.exp δ * ∑ j : Fin n, Real.exp (b j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hab j])
    have hlog := Real.log_le_log (hsum_pos a) hle
    rw [Real.log_mul (ne_of_gt (Real.exp_pos δ)) (ne_of_gt (hsum_pos b)), Real.log_exp] at hlog
    unfold logSumExp; linarith
  have hlip : |logSumExp z' - logSumExp z| ≤ δ := by
    rw [abs_le]
    have h1 := hstep z' z (fun i => by linarith [(abs_le.mp (hδ i)).2])
    have h2 := hstep z z' (fun i => by linarith [(abs_le.mp (hδ i)).1])
    exact ⟨by linarith, by linarith⟩
  exact ⟨hshift, hlo, hhi, hlip⟩

/-- **Theorem 3 (Dobrushin / Dong–Cordonnier–Loukas Attention Diameter Contraction).**
Let `A : Fin n → Fin n → ℝ` be any row-stochastic attention matrix (`A i j ≥ 0`,
`∑ j, A i j = 1`), and let `v : Fin n → E` have pairwise diameter `‖v a - v b‖ ≤ D` (`D ≥ 0`).
For any two token rows `i₁, i₂`, setting their overlap `δ = ∑ j, min (A i₁ j) (A i₂ j)`,
the attention outputs obey the exact Dobrushin contraction bound
`‖(∑ j, A i₁ j • v j) - (∑ j, A i₂ j • v j)‖ ≤ (1 - δ) * D`.
Iterated without residual skip connections, pairwise token diameter contracts geometrically
toward zero (rank collapse). -/
theorem attention_dobrushin_collapse {n : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Fin n → Fin n → ℝ) (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j : Fin n, A i j = 1)
    (v : Fin n → E) {D : ℝ} (hdiam : ∀ a b : Fin n, ‖v a - v b‖ ≤ D)
    (i₁ i₂ : Fin n) :
    let δ : ℝ := ∑ j : Fin n, min (A i₁ j) (A i₂ j)
    0 ≤ δ ∧ δ ≤ 1 ∧
      ‖(∑ j : Fin n, A i₁ j • v j) - (∑ j : Fin n, A i₂ j • v j)‖ ≤ (1 - δ) * D := by
  intro δ
  have hδ_nn : 0 ≤ δ := Finset.sum_nonneg (fun j _ => le_min (hA_nn i₁ j) (hA_nn i₂ j))
  have hδ_le : δ ≤ 1 := by
    calc δ ≤ ∑ j : Fin n, A i₁ j := Finset.sum_le_sum (fun j _ => min_le_left _ _)
      _ = 1 := hA_row i₁
  refine ⟨hδ_nn, hδ_le, ?_⟩
  let pos : Fin n → ℝ := fun j => max 0 (A i₁ j - A i₂ j)
  let neg : Fin n → ℝ := fun j => max 0 (A i₂ j - A i₁ j)
  have hpos_nn : ∀ j, 0 ≤ pos j := fun j => le_max_left _ _
  have hneg_nn : ∀ j, 0 ≤ neg j := fun j => le_max_left _ _
  have hpos_sum : ∑ j : Fin n, pos j = 1 - δ := by
    have hpt : ∀ j, pos j = A i₁ j - min (A i₁ j) (A i₂ j) := fun j => by
      dsimp [pos]
      rcases le_total (A i₁ j) (A i₂ j) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]
    simp_rw [hpt, Finset.sum_sub_distrib, hA_row i₁]
    rfl
  have hneg_sum : ∑ j : Fin n, neg j = 1 - δ := by
    have hpt : ∀ j, neg j = A i₂ j - min (A i₁ j) (A i₂ j) := fun j => by
      dsimp [neg]
      rcases le_total (A i₁ j) (A i₂ j) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hA_row i₂]
    rfl
  have hdiff_pt : ∀ j, A i₁ j - A i₂ j = pos j - neg j := fun j => by
    dsimp [pos, neg]
    rcases le_total (A i₁ j) (A i₂ j) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  by_cases h1m : 1 - δ = 0
  · have hpos0 : ∀ j, pos j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hpos_nn k)).mp (by linarith) j (Finset.mem_univ j)
    have hneg0 : ∀ j, neg j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hneg_nn k)).mp (by linarith) j (Finset.mem_univ j)
    have h0 : (∑ j : Fin n, A i₁ j • v j) - (∑ j : Fin n, A i₂ j • v j) = 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← sub_smul, hdiff_pt j, hpos0 j, hneg0 j, sub_self, zero_smul]
    rw [h0, norm_zero, h1m, zero_mul]
  · have h1m_pos : 0 < 1 - δ := by
      have hnn : 0 ≤ 1 - δ := by linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ => hpos_nn j]
      exact lt_of_le_of_ne hnn (Ne.symm h1m)
    -- Express difference as convex coupling (1/(1-δ)) ∑_{a,b} pos a * neg b • (v a - v b)
    have hrepr : (1 - δ) • ((∑ j : Fin n, A i₁ j • v j) - (∑ j : Fin n, A i₂ j • v j)) =
        ∑ a : Fin n, ∑ b : Fin n, (pos a * neg b) • (v a - v b) := by
      have hL : (∑ j : Fin n, A i₁ j • v j) - (∑ j : Fin n, A i₂ j • v j) =
          (∑ a : Fin n, pos a • v a) - (∑ b : Fin n, neg b • v b) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← sub_smul, ← sub_smul, hdiff_pt j]
      rw [hL, smul_sub]
      have hR : ∑ a : Fin n, ∑ b : Fin n, (pos a * neg b) • (v a - v b) =
          (∑ a : Fin n, ∑ b : Fin n, (pos a * neg b) • v a) -
          (∑ a : Fin n, ∑ b : Fin n, (pos a * neg b) • v b) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ => smul_sub _ _ _
      have hR1 : ∑ a : Fin n, ∑ b : Fin n, (pos a * neg b) • v a =
          (1 - δ) • ∑ a : Fin n, pos a • v a := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_smul, ← Finset.mul_sum, hneg_sum, mul_comm, mul_smul]
      have hR2 : ∑ a : Fin n, ∑ b : Fin n, (pos a * neg b) • v b =
          (1 - δ) • ∑ b : Fin n, neg b • v b := by
        rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_smul, ← Finset.sum_mul, hpos_sum, mul_smul]
      rw [hR, hR1, hR2]
    have hbound : ‖(1 - δ) • ((∑ j : Fin n, A i₁ j • v j) - (∑ j : Fin n, A i₂ j • v j))‖ ≤
        (1 - δ) * ((1 - δ) * D) := by
      rw [hrepr]
      calc
        ‖∑ a : Fin n, ∑ b : Fin n, (pos a * neg b) • (v a - v b)‖
            ≤ ∑ a : Fin n, ‖∑ b : Fin n, (pos a * neg b) • (v a - v b)‖ := norm_sum_le _ _
        _ ≤ ∑ a : Fin n, ∑ b : Fin n, ‖(pos a * neg b) • (v a - v b)‖ :=
            Finset.sum_le_sum fun a _ => norm_sum_le _ _
        _ = ∑ a : Fin n, ∑ b : Fin n, (pos a * neg b) * ‖v a - v b‖ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpos_nn a) (hneg_nn b))]
        _ ≤ ∑ a : Fin n, ∑ b : Fin n, (pos a * neg b) * D :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left (hdiam a b) (mul_nonneg (hpos_nn a) (hneg_nn b))
        _ = (1 - δ) * ((1 - δ) * D) := by
            have hfac : ∑ a : Fin n, ∑ b : Fin n, (pos a * neg b) * D =
                (∑ a : Fin n, pos a) * ((∑ b : Fin n, neg b) * D) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring
            rw [hfac, hpos_sum, hneg_sum]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1m_pos] at hbound
    exact le_of_mul_le_mul_left hbound h1m_pos

/-- **Theorem 4 (Linear-Attention Rank-`d` Expressivity Wall Against Identity Retrieval).**
Any linear-attention matrix `M = Q * Kᵀ` of inner feature dimension `d ≤ N` approximating
the `N × N` identity (exact token copy/retrieval) with orthonormal feature basis `e : Fin d → (Fin N → ℝ)`
obeys the sharp Frobenius lower floor `(N : ℝ) - (d : ℝ) ≤ ‖I_N - M‖_F²`. -/
theorem linear_attn_rank_wall {N d : ℕ} (hdN : d ≤ N)
    (e : Fin d → (Fin N → ℝ))
    (he_norm : ∀ l, ∑ i : Fin N, (e l i) ^ 2 = 1)
    (he_orth : ∀ l₁ l₂, l₁ ≠ l₂ → ∑ i : Fin N, e l₁ i * e l₂ i = 0)
    (c : Fin N → Fin d → ℝ) :
    (N : ℝ) - (d : ℝ) ≤
      ∑ j : Fin N, ∑ i : Fin N, ((if i = j then (1 : ℝ) else 0) - ∑ l : Fin d, c j l * e l i) ^ 2 := by
  -- For each column j, orthogonal projection onto span(e) gives residual ≥ 1 - ∑_l (e l j)²
  have hcol : ∀ j : Fin N, 1 - ∑ l : Fin d, (e l j) ^ 2 ≤
      ∑ i : Fin N, ((if i = j then (1 : ℝ) else 0) - ∑ l : Fin d, c j l * e l i) ^ 2 := by
    intro j
    -- Expand: ∑_i (δ_{ij} - ∑_l c_{jl} e_{li})² = 1 - 2 ∑_l c_{jl} e_{lj} + ∑_l c_{jl}²
    --       = (1 - ∑_l e_{lj}²) + ∑_l (c_{jl} - e_{lj})²
    have h1 : ∑ i : Fin N, (if i = j then (1 : ℝ) else 0) ^ 2 = 1 := by
      have hcon : ∀ i : Fin N, (if i = j then (1 : ℝ) else 0) ^ 2 = if i = j then 1 else 0 :=
        fun i => by split_ifs <;> norm_num
      simp_rw [hcon]; simp
    have h2 : ∑ i : Fin N, (if i = j then (1 : ℝ) else 0) * (∑ l : Fin d, c j l * e l i) =
        ∑ l : Fin d, c j l * e l j := by
      have hcon : ∀ i : Fin N,
          (if i = j then (1 : ℝ) else 0) * (∑ l : Fin d, c j l * e l i) =
          if i = j then ∑ l : Fin d, c j l * e l i else 0 := fun i => by split_ifs <;> ring
      simp_rw [hcon]; simp
    have h3 : ∑ i : Fin N, (∑ l : Fin d, c j l * e l i) ^ 2 = ∑ l : Fin d, (c j l) ^ 2 := by
      calc
        ∑ i : Fin N, (∑ l : Fin d, c j l * e l i) ^ 2
            = ∑ i : Fin N, ∑ l₁ : Fin d, ∑ l₂ : Fin d, c j l₁ * c j l₂ * (e l₁ i * e l₂ i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun l₁ _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun l₂ _ => by ring
        _ = ∑ l₁ : Fin d, ∑ l₂ : Fin d, c j l₁ * c j l₂ * (∑ i : Fin N, e l₁ i * e l₂ i) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l₁ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l₂ _ => ?_
                rw [Finset.mul_sum]
        _ = ∑ l₁ : Fin d, (c j l₁) ^ 2 := by
                refine Finset.sum_congr rfl fun l₁ _ => ?_
                have hinner : ∀ l₂ : Fin d,
                    c j l₁ * c j l₂ * (∑ i : Fin N, e l₁ i * e l₂ i) =
                    if l₂ = l₁ then (c j l₁) ^ 2 else 0 := by
                  intro l₂
                  by_cases hEq : l₂ = l₁
                  · subst hEq
                    have hsq : ∑ i : Fin N, e l₂ i * e l₂ i = 1 := by
                      have := he_norm l₂
                      simpa [sq] using this
                    simp [hsq, sq]
                  · simp [hEq, he_orth l₁ l₂ (Ne.symm hEq)]
                simp_rw [hinner]; simp
    have hexp : ∑ i : Fin N, ((if i = j then (1 : ℝ) else 0) - ∑ l : Fin d, c j l * e l i) ^ 2 =
        (1 - ∑ l : Fin d, (e l j) ^ 2) + ∑ l : Fin d, (c j l - e l j) ^ 2 := by
      have hL : ∑ i : Fin N, ((if i = j then (1 : ℝ) else 0) - ∑ l : Fin d, c j l * e l i) ^ 2 =
          (∑ i : Fin N, (if i = j then (1 : ℝ) else 0) ^ 2) -
          2 * (∑ i : Fin N, (if i = j then (1 : ℝ) else 0) * (∑ l : Fin d, c j l * e l i)) +
          (∑ i : Fin N, (∑ l : Fin d, c j l * e l i) ^ 2) := by
        have hpt : ∀ i : Fin N,
            ((if i = j then (1 : ℝ) else 0) - ∑ l : Fin d, c j l * e l i) ^ 2 =
            (if i = j then (1 : ℝ) else 0) ^ 2 -
            2 * ((if i = j then (1 : ℝ) else 0) * (∑ l : Fin d, c j l * e l i)) +
            (∑ l : Fin d, c j l * e l i) ^ 2 := fun i => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hR : ∑ l : Fin d, (c j l - e l j) ^ 2 =
          (∑ l : Fin d, (c j l) ^ 2) - 2 * (∑ l : Fin d, c j l * e l j) +
          (∑ l : Fin d, (e l j) ^ 2) := by
        have hpt : ∀ l : Fin d, (c j l - e l j) ^ 2 =
            (c j l) ^ 2 - 2 * (c j l * e l j) + (e l j) ^ 2 := fun l => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hL, h1, h2, h3, hR]; ring
    rw [hexp]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun l (_ : l ∈ Finset.univ) => sq_nonneg (c j l - e l j)]
  have _ := hdN
  calc
    (N : ℝ) - (d : ℝ)
        = ∑ j : Fin N, (1 - ∑ l : Fin d, (e l j) ^ 2) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, Finset.sum_comm]
            have hsum_e : ∑ l : Fin d, ∑ j : Fin N, (e l j) ^ 2 = (d : ℝ) := by
              simp_rw [he_norm]; simp
            rw [hsum_e]
    _ ≤ ∑ j : Fin N, ∑ i : Fin N,
          ((if i = j then (1 : ℝ) else 0) - ∑ l : Fin d, c j l * e l i) ^ 2 :=
            Finset.sum_le_sum fun j _ => hcol j

/-- **Theorem 5 (Multi-Head Attention Head-Drop Bound & Orthogonal-Head Energy Sum).**
For `H` attention heads with output vectors `o : Fin H → E` in a real inner-product space `E`:
(a) dropping any subset `S : Finset (Fin H)` of heads changes the multi-head output
    `∑ h, o h` by at most `∑ h ∈ S, ‖o h‖`;
(b) if the head outputs are mutually orthogonal (`h₁ ≠ h₂ → ⟪o h₁, o h₂⟫ = 0`), then total
    squared output norm decomposes additively `‖∑ h, o h‖² = ∑ h, ‖o h‖²` and dropping
    subset `S` changes squared norm by exact `‖∑ h ∈ S, o h‖² = ∑ h ∈ S, ‖o h‖²`. -/
theorem multihead_drop_error_bound {H : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (o : Fin H → E) (S : Finset (Fin H)) :
    ‖(∑ h : Fin H, o h) - (∑ h ∈ Sᶜ, o h)‖ ≤ ∑ h ∈ S, ‖o h‖ ∧
      ((∀ h₁ h₂ : Fin H, h₁ ≠ h₂ → @inner ℝ E _ (o h₁) (o h₂) = 0) →
        ‖∑ h : Fin H, o h‖ ^ 2 = ∑ h : Fin H, ‖o h‖ ^ 2 ∧
        ‖(∑ h : Fin H, o h) - (∑ h ∈ Sᶜ, o h)‖ ^ 2 = ∑ h ∈ S, ‖o h‖ ^ 2) := by
  classical
  have hdiff : (∑ h : Fin H, o h) - (∑ h ∈ Sᶜ, o h) = ∑ h ∈ S, o h := by
    have hsplit : (∑ h ∈ S, o h) + (∑ h ∈ Sᶜ, o h) = ∑ h : Fin H, o h := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    exact (eq_sub_of_add_eq hsplit).symm
  have hpyth_set : ∀ (T : Finset (Fin H)),
      (∀ h₁ h₂ : Fin H, h₁ ≠ h₂ → @inner ℝ E _ (o h₁) (o h₂) = 0) →
      ‖∑ h ∈ T, o h‖ ^ 2 = ∑ h ∈ T, ‖o h‖ ^ 2 := by
    intro T horth
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
    rw [inner_sum]
    have hterm : ∀ h₂ ∈ T, @inner ℝ E _ (o h₁) (o h₂) = if h₂ = h₁ then ‖o h₁‖ ^ 2 else 0 := by
      intro h₂ _
      by_cases heq : h₂ = h₁
      · subst heq; simp
      · simp [heq, horth h₁ h₂ (Ne.symm heq)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' T h₁]
    simp [hh₁]
  refine ⟨?_, fun horth => ?_⟩
  · rw [hdiff]; exact norm_sum_le S o
  · rw [hdiff]
    exact ⟨hpyth_set Finset.univ horth, hpyth_set S horth⟩

end Formal.Stats.AttentionGeom
