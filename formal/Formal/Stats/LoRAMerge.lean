import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Formal.Stats.EckartYoung

/-!
# Low-Rank Adapter Subspace Merging, Task-Vector Orthogonality, and Sign-Conflict Loss

Nine linear-algebraic and inner-product-space theorems (five groups) for low-rank parameter adaptation
and multi-task model merging:
1. `lora_rank_param_budget`: Exact low-rank parameter compression threshold
   `r (m + n) < m n ↔ r < m n / (m + n)` and exact compression ratio `r (1/m + 1/n)`.
2. `task_arith_interference`: Exact multi-task vector sum squared-norm decomposition
   `‖∑_k Δ_k‖^2 = ∑_k ‖Δ_k‖^2 + ∑_{i ≠ j} ⟨Δ_i, Δ_j⟩`, decoupling additively under orthogonality.
3. `ortho_task_zero_interf`: Task adapters annihilating each other's chosen inputs `Δ₁, Δ₂` merge additively into
   `W + Δ₁ + Δ₂` with exact simultaneous zero interference on both task domains.
4. `sorted_tail_sq_envelope` (+ `_attained`, `matrix_tail_envelope`, `lora_frobenius_floor`):
   tail envelope `σ_r^2 ≤ ∑_{i ≥ r} σ_i^2 ≤ (d - r) σ_r^2`, its attainment, its instance for real
   matrix singular values, and the Eckart–Young–Mirsky floor for LoRA products (reusing
   `Formal.Stats.EckartYoung`).
5. `sign_conflict_ties_loss`: Averaging two opposite-sign scalar updates (`δ₁ > 0, δ₂ < 0`)
   incurs exact cancellation energy loss `(δ₁ - δ₂)^2 / 4 > 0` and strict magnitude shrinkage.
-/

namespace Formal.Stats.LoRAMerge

open scoped BigOperators

/-- **Theorem 1 (Low-Rank Adapter Parameter Compression Threshold).**
For matrix dimensions `m, n > 0` and adapter rank `r > 0`:
(a) `r * (m + n) < m * n ↔ (r : ℝ) < (m : ℝ) * (n : ℝ) / ((m : ℝ) + (n : ℝ))`;
(b) Exact compression ratio `(r * (m + n) : ℝ) / (m * n : ℝ) = (r : ℝ) * (1 / (m : ℝ) + 1 / (n : ℝ))`. -/
theorem lora_rank_param_budget {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (r * (m + n) < m * n ↔ (r : ℝ) < (m : ℝ) * (n : ℝ) / ((m : ℝ) + (n : ℝ))) ∧
      ((r : ℝ) * ((m : ℝ) + (n : ℝ))) / ((m : ℝ) * (n : ℝ)) =
        (r : ℝ) * (1 / (m : ℝ) + 1 / (n : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hsum]
    exact_mod_cast Iff.rfl
  · field_simp [ne_of_gt hmpos, ne_of_gt hnpos]; ring

/-- **Theorem 2 (Multi-Task Vector Interference Decomposition and Orthogonal Decoupling).**
For `K` task vectors `Δ : Fin K → E` in any real inner product space:
(a) `‖∑ i, Δ i‖^2 = (∑ i, ‖Δ i‖^2) + ∑ i, ∑ j, (if i = j then 0 else inner ℝ (Δ i) (Δ j))`;
(b) If `∀ i j, i ≠ j → inner ℝ (Δ i) (Δ j) = 0`, then `‖∑ i, Δ i‖^2 = ∑ i, ‖Δ i‖^2`. -/
theorem task_arith_interference {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (Δ : Fin K → E) :
    ‖∑ i : Fin K, Δ i‖ ^ 2 =
      (∑ i : Fin K, ‖Δ i‖ ^ 2) +
        ∑ i : Fin K, ∑ j : Fin K, (if i = j then (0 : ℝ) else inner ℝ (Δ i) (Δ j)) ∧
    ((∀ i j : Fin K, i ≠ j → inner ℝ (Δ i) (Δ j) = 0) →
      ‖∑ i : Fin K, Δ i‖ ^ 2 = ∑ i : Fin K, ‖Δ i‖ ^ 2) := by
  have hdecomp : ‖∑ i : Fin K, Δ i‖ ^ 2 =
      (∑ i : Fin K, ‖Δ i‖ ^ 2) +
        ∑ i : Fin K, ∑ j : Fin K, (if i = j then (0 : ℝ) else inner ℝ (Δ i) (Δ j)) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    have hsplit : ∀ i : Fin K,
        (∑ j : Fin K, inner ℝ (Δ i) (Δ j)) =
          ‖Δ i‖ ^ 2 + ∑ j : Fin K, (if i = j then (0 : ℝ) else inner ℝ (Δ i) (Δ j)) := by
      intro i
      have h1 : ∑ j : Fin K, inner ℝ (Δ i) (Δ j) =
          ∑ j : Fin K, ((if i = j then inner ℝ (Δ i) (Δ j) else 0) +
            (if i = j then 0 else inner ℝ (Δ i) (Δ j))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [h]
      rw [h1, Finset.sum_add_distrib]
      have hdiag : ∑ j : Fin K, (if i = j then inner ℝ (Δ i) (Δ j) else 0) = ‖Δ i‖ ^ 2 := by
        simp
      rw [hdiag]
    simp_rw [hsplit, Finset.sum_add_distrib]
  refine ⟨hdecomp, ?_⟩
  intro hortho
  rw [hdecomp]
  have hzero : ∑ i : Fin K, ∑ j : Fin K,
      (if i = j then (0 : ℝ) else inner ℝ (Δ i) (Δ j)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h : i = j
    · simp [h]
    · simp [h, hortho i j h]
  rw [hzero, add_zero]

/-- **Theorem 3 (Additive merging on inputs annihilated by the other adapter; pointwise hypotheses).**
If linear adapters `Δ₁, Δ₂ : E →ₗ[ℝ] F` annihilate each other's inputs (`Δ₂ x = 0` and `Δ₁ y = 0`),
then the merged operator `W + Δ₁ + Δ₂` simultaneously matches `W + Δ₁` on `x` and `W + Δ₂` on `y`. -/
theorem ortho_task_zero_interf {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (W Δ₁ Δ₂ : E →ₗ[ℝ] F) (x y : E)
    (hx : Δ₂ x = 0) (hy : Δ₁ y = 0) :
    (W + Δ₁ + Δ₂) x = (W + Δ₁) x ∧ (W + Δ₁ + Δ₂) y = (W + Δ₂) y := by
  refine ⟨?_, ?_⟩
  · simp [hx]
  · simp [hy]

/-- **Theorem 4 (Tail-sum envelope for a sorted nonnegative sequence; elementary).**
For sorted nonnegative singular values `σ : Fin d → ℝ` (`0 ≤ σ i`, `i ≤ j → σ j ≤ σ i`) and
rank cutoff `r < d`, the squared Frobenius tail `T = ∑ i : Fin d, if r ≤ i.val then (σ i)^2 else 0`
satisfies `(σ ⟨r, hr⟩)^2 ≤ T ≤ (d - r) * (σ ⟨r, hr⟩)^2`. Attainment of both ends is
Theorem 4b; the link to matrix singular values is Theorem 4c. -/
theorem sorted_tail_sq_envelope {d r : ℕ} (hr : r < d) (σ : Fin d → ℝ)
    (hnn : ∀ i : Fin d, 0 ≤ σ i) (hanti : ∀ i j : Fin d, i ≤ j → σ j ≤ σ i) :
    let T : ℝ := ∑ i : Fin d, if r ≤ i.val then (σ i) ^ 2 else 0
    let sr : ℝ := σ ⟨r, hr⟩
    sr ^ 2 ≤ T ∧ T ≤ ((d - r : ℕ) : ℝ) * sr ^ 2 := by
  intro T sr
  have hsingle : sr ^ 2 ≤ T := by
    dsimp [T, sr]
    have hmem : (⟨r, hr⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
    have hle := Finset.single_le_sum
      (f := fun i : Fin d => if r ≤ i.val then (σ i) ^ 2 else 0)
      (fun i _ => by split_ifs <;> positivity) hmem
    simpa using hle
  have hupper : T ≤ ((d - r : ℕ) : ℝ) * sr ^ 2 := by
    dsimp [T, sr]
    have hterm : ∀ i : Fin d,
        (if r ≤ i.val then (σ i) ^ 2 else 0) ≤ (if r ≤ i.val then (σ ⟨r, hr⟩) ^ 2 else 0) := by
      intro i
      split_ifs with hi
      · exact pow_le_pow_left₀ (hnn i) (hanti ⟨r, hr⟩ i hi) 2
      · exact le_refl 0
    calc ∑ i : Fin d, (if r ≤ i.val then (σ i) ^ 2 else 0)
        ≤ ∑ i : Fin d, (if r ≤ i.val then (σ ⟨r, hr⟩) ^ 2 else 0) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin d => r ≤ i.val), (σ ⟨r, hr⟩) ^ 2 := by
          rw [Finset.sum_filter]
      _ = ((Finset.univ.filter (fun i : Fin d => r ≤ i.val)).card : ℝ) * (σ ⟨r, hr⟩) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((d - r : ℕ) : ℝ) * (σ ⟨r, hr⟩) ^ 2 := by
          congr 2
          have hcard : (Finset.univ.filter (fun i : Fin d => r ≤ i.val)).card = d - r := by
            have hbi : (Finset.univ.filter (fun i : Fin d => r ≤ i.val)).card =
                (Finset.Ico r d).card := by
              refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
              · intro i₁ _ i₂ _ h; exact Fin.ext h
              · intro b hb
                rcases Finset.mem_Ico.mp hb with ⟨h1, h2⟩
                exact ⟨⟨b, h2⟩, by simp [h1], rfl⟩
            rw [hbi, Nat.card_Ico]
          exact hcard
  exact ⟨hsingle, hupper⟩

/-- **Theorem 4b (Both ends of Theorem 4 are attained, explicit witnesses).**
For `r < d`: the constant sequence `σ ≡ 1` has `T = d - r = (d - r) * σ_r^2` (upper end), and the
sequence `σ i = if i ≤ r then 1 else 0` has `T = 1 = σ_r^2` (lower end). -/
theorem sorted_tail_sq_envelope_attained {d r : ℕ} (hr : r < d) :
    (∑ i : Fin d, if r ≤ i.val then ((fun _ : Fin d => (1 : ℝ)) i) ^ 2 else 0) =
        ((d - r : ℕ) : ℝ) * ((fun _ : Fin d => (1 : ℝ)) ⟨r, hr⟩) ^ 2 ∧
      (∑ i : Fin d, if r ≤ i.val then
          ((fun i : Fin d => if i.val ≤ r then (1 : ℝ) else 0) i) ^ 2 else 0) =
        ((fun i : Fin d => if i.val ≤ r then (1 : ℝ) else 0) ⟨r, hr⟩) ^ 2 := by
  constructor
  · simp only [one_pow, mul_one]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hbi : (Finset.univ.filter (fun i : Fin d => r ≤ i.val)).card = (Finset.Ico r d).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro b hb
        rcases Finset.mem_Ico.mp hb with ⟨h1, h2⟩
        exact ⟨⟨b, h2⟩, by simp [h1], rfl⟩
    rw [hbi, Nat.card_Ico]
  · have : ∀ i : Fin d, (if r ≤ i.val then
        ((fun i : Fin d => if i.val ≤ r then (1 : ℝ) else 0) i) ^ 2 else 0) =
        if i = ⟨r, hr⟩ then 1 else 0 := by
      intro i
      by_cases h1 : r ≤ i.val
      · by_cases h2 : i.val ≤ r
        · have : i = ⟨r, hr⟩ := Fin.ext (le_antisymm h2 h1)
          simp [this]
        · have : i ≠ ⟨r, hr⟩ := fun h => h2 (by simp [h])
          simp [h1, h2, this]
      · have : i ≠ ⟨r, hr⟩ := fun h => h1 (by simp [h])
        simp [h1, this]
    rw [Finset.sum_congr rfl fun i _ => this i]
    simp

/-- **Theorem 4c (Singular-value tail envelope for a real matrix, via Mathlib's
`LinearMap.singularValues`).** For `A : Matrix (Fin m) (Fin n) ℝ` and `r < n`, with
`σ_j = singularValues (toEuclideanLin A) j` and
`tail = Formal.Stats.EckartYoung.tailSq (toEuclideanLin A) r = ∑_{j = r}^{n-1} σ_j^2`:
`σ_r^2 ≤ tail ≤ (n - r) σ_r^2`. -/
theorem matrix_tail_envelope {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {r : ℕ} (hr : r < n) :
    (Matrix.toEuclideanLin A).singularValues r ^ 2 ≤
        Formal.Stats.EckartYoung.tailSq (Matrix.toEuclideanLin A) r ∧
      Formal.Stats.EckartYoung.tailSq (Matrix.toEuclideanLin A) r ≤
        ((n - r : ℕ) : ℝ) * (Matrix.toEuclideanLin A).singularValues r ^ 2 := by
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  unfold Formal.Stats.EckartYoung.tailSq
  rw [hfr]
  set T := Matrix.toEuclideanLin A
  constructor
  · have hmem : r ∈ Finset.Ico r n := Finset.mem_Ico.mpr ⟨le_refl r, hr⟩
    exact Finset.single_le_sum (f := fun j => T.singularValues j ^ 2)
      (fun j _ => sq_nonneg _) hmem
  · calc ∑ j ∈ Finset.Ico r n, T.singularValues j ^ 2
        ≤ ∑ _j ∈ Finset.Ico r n, T.singularValues r ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := (Finset.mem_Ico.mp hj).1
          exact pow_le_pow_left₀ (T.singularValues_nonneg j) (T.singularValues_antitone hj') 2
      _ = ((n - r : ℕ) : ℝ) * T.singularValues r ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]

/-- **Theorem 4d (LoRA-form Frobenius floor; consequence of Eckart–Young–Mirsky).**
For every `A : Matrix (Fin m) (Fin n) ℝ`, `r : ℕ` and every adapter factorization
`B' : m × r`, `A' : r × n`:
`tailSq (toEuclideanLin A) r ≤ ∑ i j, (A i j - (B' * A') i j)^2`,
i.e. no rank-`r` LoRA product approximates `A` better than the singular-value tail
(Eckart–Young 1936; Mirsky 1960; Mathlib-based proof `Formal.Stats.EckartYoung.eym_matrix`).
Attainment by some rank-`≤ r` matrix is `Formal.Stats.EckartYoung.eym_matrix`. -/
theorem lora_frobenius_floor {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B' : Matrix (Fin m) (Fin r) ℝ) (A' : Matrix (Fin r) (Fin n) ℝ) :
    Formal.Stats.EckartYoung.tailSq (Matrix.toEuclideanLin A) r ≤
      ∑ i : Fin m, ∑ j : Fin n, (A i j - (B' * A') i j) ^ 2 :=
  (Formal.Stats.EckartYoung.eym_matrix A r).1 (B' * A')
    ((Matrix.rank_mul_le_left B' A').trans (Matrix.rank_le_width B'))

/-- **Theorem 1b (A LoRA product has rank at most `r`).** For `B : m × r`, `A : r × n`,
`(B * A).rank ≤ r`. -/
theorem lora_product_rank_le {m n r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin n) ℝ) : (B * A).rank ≤ r :=
  (Matrix.rank_mul_le_left B A).trans (Matrix.rank_le_width B)

/-- **Theorem 5 (Sign-Conflict Averaging Cancellation Energy Loss and Magnitude Shrinkage).**
For two opposing-sign scalar updates `δ₁ > 0` and `δ₂ < 0`:
(a) Exact cancellation energy loss: `(δ₁^2 + δ₂^2) / 2 - ((δ₁ + δ₂) / 2)^2 = (δ₁ - δ₂)^2 / 4 > 0`;
(b) Strict magnitude attenuation: `|(δ₁ + δ₂) / 2| < max |δ₁| |δ₂|`. -/
theorem sign_conflict_ties_loss {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h2 : δ₂ < 0) :
    (δ₁ ^ 2 + δ₂ ^ 2) / 2 - ((δ₁ + δ₂) / 2) ^ 2 = (δ₁ - δ₂) ^ 2 / 4 ∧
      0 < (δ₁ - δ₂) ^ 2 / 4 ∧
      |(δ₁ + δ₂) / 2| < max |δ₁| |δ₂| := by
  have hid : (δ₁ ^ 2 + δ₂ ^ 2) / 2 - ((δ₁ + δ₂) / 2) ^ 2 = (δ₁ - δ₂) ^ 2 / 4 := by ring
  have hpos : 0 < (δ₁ - δ₂) ^ 2 / 4 := by
    have hdiff : 0 < δ₁ - δ₂ := by linarith
    positivity
  have hmag : |(δ₁ + δ₂) / 2| < max |δ₁| |δ₂| := by
    rw [abs_of_pos h1, abs_of_neg h2, abs_lt]
    constructor
    · have : -δ₂ ≤ max δ₁ (-δ₂) := le_max_right _ _
      linarith
    · have : δ₁ ≤ max δ₁ (-δ₂) := le_max_left _ _
      linarith
  exact ⟨hid, hpos, hmag⟩

end Formal.Stats.LoRAMerge
