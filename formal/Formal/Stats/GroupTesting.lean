import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Combinatorial Group Testing, Dorfman & Ungar Phase Transitions, and Disjunct Decoding

Complete Lean 4 / Mathlib formalization of:
1. `info_counting_lower_bound`: Exact information-theoretic counting barrier for zero-error
   identification of `d` defectives among `n` items using `T` binary tests:
   `(n.choose d : ℝ) ≤ 2^T` and `ln(n.choose d) / ln 2 ≤ T`.
2. `dorfman_cutoff_threshold`: Exact Dorfman (1943) two-stage pooling cost
   `E(k, p) = 1/k + 1 - (1 - p)^k`, exact integer maximization `k^3 ≤ 3^k` for all `k ≥ 2`,
   and the exact universal Dorfman impossibility wall `(1 - p)^3 ≤ 1/3` (`p ≥ 1 - 3^(-1/3)`),
   above which NO two-stage pool size `k ≥ 2` beats individual testing, while `k = 3` strictly
   wins below the wall.
3. `ungar_golden_ratio_wall`: Exact Ungar (1960) adaptive group-testing golden-ratio cutoff
   `p_U = (3 - √5) / 2`, proving exact 2-item adaptive optimality `1 + 3p - p² < 2 ↔ p < p_U`,
   and exact strict separation `1 - 3^(-1/3) < (3 - √5)/2` via `((√5 - 1)/2)^3 = √5 - 2 < 1/3`,
   identifying the strict regime where ALL Dorfman pooling fails yet adaptive pooling succeeds.
4. `disjunct_exact_decoding`: Formal `d`-disjunct binary pooling matrices, exact one-round
   zero-error Boolean OR-decoding `decode M (poolOutcome M S) = S` for every `|S| ≤ d`,
   injectivity on all `d`-subsets, and the induced information-theoretic test-count floor
   `ln(n.choose d) / ln 2 ≤ T`.
5. `dilution_constrained_pooling`: Exact assay-dilution pool-size cap `k ≤ S_min / θ` and
   dilution-constrained Dorfman cost lower floor `E(k, p) ≥ 1 / k_max + p` and speedup ceiling.
-/

namespace Formal.Stats.GroupTesting

open Real

/-! ## Section 1: Exact Information-Theoretic Counting Lower Bound -/

/-- Exact information-theoretic counting and Shannon bit lower bound for any deterministic
zero-error group-testing scheme identifying `d`-element defective subsets of `Fin n` in `T` tests. -/
theorem info_counting_lower_bound (n d T : ℕ) (hd : d ≤ n)
    (encode : {S : Finset (Fin n) // S ∈ Finset.powersetCard d Finset.univ} → (Fin T → Bool))
    (hinj : Function.Injective encode) :
    -- (1) Exact cardinality lower bound: C(n, d) ≤ 2^T
    ((n.choose d : ℝ) ≤ (2 : ℝ) ^ T) ∧
    -- (2) Exact Shannon bit lower bound: log₂ C(n, d) ≤ T
    (Real.log (n.choose d : ℝ) / Real.log 2 ≤ (T : ℝ)) := by
  have hcard_le : (Finset.powersetCard d (Finset.univ : Finset (Fin n))).card ≤
      (Finset.univ : Finset (Fin T → Bool)).card := by
    refine Finset.card_le_card_of_injOn (fun S => if h : S ∈ Finset.powersetCard d Finset.univ then encode ⟨S, h⟩ else fun _ => false)
      (fun _ _ => Finset.mem_univ _) ?_
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 : S₁ ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)) := Finset.mem_coe.mp hS₁
    have h2 : S₂ ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)) := Finset.mem_coe.mp hS₂
    dsimp only at heq
    simp only [h1, h2, ↓reduceDIte] at heq
    exact congrArg Subtype.val (hinj heq)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Finset.card_univ] at hcard_le
  have hrhs_card : Fintype.card (Fin T → Bool) = 2 ^ T := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hrhs_card] at hcard_le
  have hreal : (n.choose d : ℝ) ≤ (2 : ℝ) ^ T := by exact_mod_cast hcard_le
  refine ⟨hreal, ?_⟩
  have hch_pos : (0 : ℝ) < (n.choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2_pos]
  have hlog_le := Real.log_le_log hch_pos hreal
  rw [Real.log_pow] at hlog_le
  exact hlog_le

/-! ## Section 2: Exact Dorfman Two-Stage Pooling Cutoff (k = 3 Universal Wall) -/

/-- Expected tests per item in Dorfman two-stage pooling of pool size `k` at defect rate `p`. -/
noncomputable def dorfmanCost (k : ℕ) (p : ℝ) : ℝ :=
  (k : ℝ)⁻¹ + 1 - (1 - p) ^ k

lemma nat_cube_le_three_pow : ∀ k : ℕ, 2 ≤ k → k ^ 3 ≤ 3 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
      by_cases hm : m < 2
      · have hm1 : m = 1 := by omega
        subst hm1
        norm_num
      · push Not at hm
        by_cases hm2 : m = 2
        · subst hm2; norm_num
        · have hm3 : 3 ≤ m := by omega
          have hih := ih hm
          have hstep : (m + 1) ^ 3 ≤ 3 * m ^ 3 := by
            have h1 : 3 * m ^ 2 ≤ m ^ 3 := by nlinarith
            have h2 : 3 * m + 1 ≤ m ^ 3 := by nlinarith
            nlinarith
          calc (m + 1) ^ 3 ≤ 3 * m ^ 3 := hstep
            _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 hih
            _ = 3 ^ (m + 1) := by rw [pow_succ']

/-- Exact Dorfman two-stage pooling cutoff: `k = 3` achieves the universal prevalence ceiling
`p* = 1 - 3^(-1/3)` (characterized algebraically by `(1 - p)^3 = 1/3`); above it NO pool size
`k ≥ 2` beats individual testing, while below it `k = 3` strictly wins. -/
theorem dorfman_cutoff_threshold (p : ℝ) (_hp0 : 0 < p) (hp1 : p < 1) :
    -- (1) Exact beat-individual equivalence for every pool size k ≥ 2
    (∀ k : ℕ, 2 ≤ k → (dorfmanCost k p < 1 ↔ (k : ℝ)⁻¹ < (1 - p) ^ k)) ∧
    -- (2) Universal integer power law: k^3 ≤ 3^k for all k ≥ 2
    (∀ k : ℕ, 2 ≤ k → (k : ℝ) ^ 3 ≤ (3 : ℝ) ^ k) ∧
    -- (3) Exact universal Dorfman impossibility wall: (1 - p)^3 ≤ 1/3 ⇒ ∀ k ≥ 2, E(k, p) ≥ 1
    ((1 - p) ^ 3 ≤ (1 / 3 : ℝ) → ∀ k : ℕ, 2 ≤ k → 1 ≤ dorfmanCost k p) ∧
    -- (4) Exact sharpness: (1 - p)^3 > 1/3 ⇒ k = 3 strictly beats individual testing
    ((1 / 3 : ℝ) < (1 - p) ^ 3 → dorfmanCost 3 p < 1) := by
  have h1p_pos : 0 < 1 - p := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _
    unfold dorfmanCost
    constructor <;> intro h <;> linarith
  · intro k hk
    exact_mod_cast nat_cube_le_three_pow k hk
  · intro hwall k hk
    unfold dorfmanCost
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hpow_le : ((1 - p) ^ k) ^ 3 ≤ ((k : ℝ)⁻¹) ^ 3 := by
      have h1 : ((1 - p) ^ k) ^ 3 = ((1 - p) ^ 3) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
      have h2 : ((1 - p) ^ 3) ^ k ≤ ((1 / 3 : ℝ)) ^ k :=
        pow_le_pow_left₀ (pow_nonneg (le_of_lt h1p_pos) 3) hwall k
      have h3 : ((1 / 3 : ℝ)) ^ k = ((3 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
      have h4 : ((3 : ℝ) ^ k)⁻¹ ≤ ((k : ℝ) ^ 3)⁻¹ :=
        inv_anti₀ (pow_pos hk_pos 3) (by exact_mod_cast nat_cube_le_three_pow k hk)
      have h5 : ((k : ℝ) ^ 3)⁻¹ = ((k : ℝ)⁻¹) ^ 3 := (inv_pow (k : ℝ) 3).symm
      linarith [h1, h2, h3, h4, h5]
    have hle : (1 - p) ^ k ≤ (k : ℝ)⁻¹ := by
      by_contra hgt
      push Not at hgt
      have hlt3 : ((k : ℝ)⁻¹) ^ 3 < ((1 - p) ^ k) ^ 3 :=
        pow_lt_pow_left₀ hgt (le_of_lt (inv_pos.mpr hk_pos)) (by norm_num)
      linarith
    linarith
  · intro hlt
    unfold dorfmanCost
    norm_num at hlt ⊢
    linarith

/-! ## Section 3: Ungar Golden-Ratio Adaptive Cutoff & Separation from Dorfman -/

/-- Exact 2-item adaptive group-testing expected cost `(1 - p)² + 2 p(1 - p) + 3 p = 1 + 3p - p²`. -/
def adaptiveTwoCost (p : ℝ) : ℝ :=
  (1 - p) ^ 2 + 2 * p * (1 - p) + 3 * p

/-- Exact Ungar (1960) golden-ratio cutoff `p_U = (3 - √5) / 2`, 2-item adaptive optimality
phase transition, and strict separation from Dorfman's non-adaptive cutoff `1 - 3^(-1/3)`. -/
theorem ungar_golden_ratio_wall (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let pU := (3 - √5) / 2
    -- (1) Exact 2-item adaptive cost simplification and golden-ratio bounds
    (adaptiveTwoCost p = 1 + 3 * p - p ^ 2 ∧ 0 < pU ∧ pU < 1 ∧ pU ^ 2 - 3 * pU + 1 = 0) ∧
    -- (2) Exact 2-item adaptive phase transition: beats individual testing (2) iff p < (3 - √5) / 2
    (adaptiveTwoCost p < 2 ↔ p < pU) ∧
    -- (3) Exact strict separation: Dorfman fails completely at p = p_U since (1 - p_U)^3 = √5 - 2 < 1/3
    ((1 - pU) ^ 3 = √5 - 2 ∧ (1 - pU) ^ 3 < (1 / 3 : ℝ) ∧
      ∀ k : ℕ, 2 ≤ k → 1 ≤ dorfmanCost k pU) ∧
    -- (4) Concrete witness p = 1/3 ∈ (1 - 3^(-1/3), (3 - √5)/2):
    --     ALL Dorfman pools fail (E(k, 1/3) ≥ 1), while adaptive pooling strictly beats individual!
    ((∀ k : ℕ, 2 ≤ k → 1 ≤ dorfmanCost k (1 / 3)) ∧ adaptiveTwoCost (1 / 3) < 2) := by
  intro pU
  have h5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_gt2 : (2 : ℝ) < √5 := by nlinarith [h5_sq, Real.sqrt_nonneg (5 : ℝ)]
  have h5_lt3 : √5 < (3 : ℝ) := by nlinarith [h5_sq, Real.sqrt_nonneg (5 : ℝ)]
  have hpU_pos : 0 < pU := by unfold pU; linarith
  have hpU_lt1 : pU < 1 := by unfold pU; linarith
  have hpU_root : pU ^ 2 - 3 * pU + 1 = 0 := by
    unfold pU; nlinarith [h5_sq]
  have hsimp : adaptiveTwoCost p = 1 + 3 * p - p ^ 2 := by unfold adaptiveTwoCost; ring
  have hcube : (1 - pU) ^ 3 = √5 - 2 := by
    unfold pU
    have h1 : (1 - (3 - √5) / 2) ^ 3 = ((√5 - 1) / 2) ^ 3 := by ring
    rw [h1]
    have h2 : ((√5 - 1) / 2) ^ 3 = (√5 ^ 2 * √5 - 3 * √5 ^ 2 + 3 * √5 - 1) / 8 := by ring
    rw [h2, h5_sq]
    ring
  have hcube_lt : (1 - pU) ^ 3 < (1 / 3 : ℝ) := by
    rw [hcube]
    have hlt : √5 < (7 / 3 : ℝ) := by nlinarith [h5_sq, Real.sqrt_nonneg (5 : ℝ)]
    linarith
  refine ⟨⟨hsimp, hpU_pos, hpU_lt1, hpU_root⟩, ?_, ?_, ?_⟩
  · rw [hsimp]
    -- 1 + 3p - p² < 2 ↔ p² - 3p + 1 > 0 ↔ (p - pU)(p - (3 + √5)/2) > 0
    have hfact : p ^ 2 - 3 * p + 1 = (p - pU) * (p - (3 + √5) / 2) := by
      unfold pU; nlinarith [h5_sq]
    have hother_neg : p - (3 + √5) / 2 < 0 := by linarith
    constructor
    · intro hlt
      have hpos : 0 < (p - pU) * (p - (3 + √5) / 2) := by linarith [hfact]
      nlinarith
    · intro hlt
      have hpos : 0 < (p - pU) * (p - (3 + √5) / 2) :=
        mul_pos_of_neg_of_neg (by linarith) hother_neg
      linarith [hfact]
  · refine ⟨hcube, hcube_lt, ?_⟩
    exact (dorfman_cutoff_threshold pU hpU_pos hpU_lt1).2.2.1 (le_of_lt hcube_lt)
  · constructor
    · have hwall : (1 - (1 / 3 : ℝ)) ^ 3 ≤ (1 / 3 : ℝ) := by norm_num
      exact (dorfman_cutoff_threshold (1 / 3) (by norm_num) (by norm_num)).2.2.1 hwall
    · unfold adaptiveTwoCost
      norm_num

/-! ## Section 4: d-Disjunct Matrices & Exact One-Round Zero-Error Decoding -/

/-- A binary pooling matrix `M` (`T` tests × `n` items) is `d`-disjunct if every item `j`
not in a `≤ d`-set `S` participates in at least one test containing no member of `S`. -/
def IsDisjunct {T n : ℕ} (M : Fin T → Fin n → Bool) (d : ℕ) : Prop :=
  ∀ (j : Fin n) (S : Finset (Fin n)), S.card ≤ d → j ∉ S →
    ∃ t : Fin T, M t j = true ∧ ∀ i ∈ S, M t i = false

/-- Ideal noiseless Boolean OR pool outcomes for defective set `S`. -/
def poolOutcome {T n : ℕ} (M : Fin T → Fin n → Bool) (S : Finset (Fin n)) : Fin T → Bool :=
  fun t => decide (∃ i ∈ S, M t i = true)

/-- Simple one-round Boolean decoder returning all items whose every participating test is positive. -/
def orDecode {T n : ℕ} (M : Fin T → Fin n → Bool) (y : Fin T → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ∀ t : Fin T, M t j = true → y t = true)

/-- Exact soundness of one-round `d`-disjunct decoding and induced Shannon test-count lower bound. -/
theorem disjunct_exact_decoding {T n d : ℕ} (hd : d ≤ n)
    (M : Fin T → Fin n → Bool) (hdisj : IsDisjunct M d) :
    -- (1) Exact one-round zero-error decoding for EVERY subset S with |S| ≤ d
    (∀ S : Finset (Fin n), S.card ≤ d → orDecode M (poolOutcome M S) = S) ∧
    -- (2) Induced information-theoretic test-count floor: C(n, d) ≤ 2^T and log₂ C(n, d) ≤ T
    ((n.choose d : ℝ) ≤ (2 : ℝ) ^ T ∧ Real.log (n.choose d : ℝ) / Real.log 2 ≤ (T : ℝ)) := by
  have hdec : ∀ S : Finset (Fin n), S.card ≤ d → orDecode M (poolOutcome M S) = S := by
    intro S hScard
    ext j
    simp only [orDecode, Finset.mem_filter, Finset.mem_univ, true_and, poolOutcome,
      decide_eq_true_eq]
    constructor
    · intro hall
      by_contra hj_not
      obtain ⟨t, htj, hS_false⟩ := hdisj j S hScard hj_not
      obtain ⟨i, hiS, hti⟩ := hall t htj
      have hf := hS_false i hiS
      rw [hf] at hti
      exact Bool.false_ne_true hti
    · intro hjS t htj
      exact ⟨j, hjS, htj⟩
  refine ⟨hdec, ?_⟩
  let enc : {S : Finset (Fin n) // S ∈ Finset.powersetCard d Finset.univ} → (Fin T → Bool) :=
    fun S => poolOutcome M S.1
  have hinj : Function.Injective enc := by
    intro S₁ S₂ heq
    apply Subtype.ext
    have hc1 : S₁.1.card = d := (Finset.mem_powersetCard.mp S₁.2).2
    have hc2 : S₂.1.card = d := (Finset.mem_powersetCard.mp S₂.2).2
    have h1 := hdec S₁.1 (le_of_eq hc1)
    have h2 := hdec S₂.1 (le_of_eq hc2)
    have hpool : poolOutcome M S₁.1 = poolOutcome M S₂.1 := heq
    rw [← h1, ← h2, hpool]
  exact info_counting_lower_bound n d T hd enc hinj

/-! ## Section 5: Dilution-Constrained Pooling Floor -/

/-- Under assay dilution `S_min / k ≥ θ`, pool size is capped at `k ≤ k_max ≤ S_min / θ`,
bounding Dorfman cost below by `1 / k_max + p` and speedup above by `1 / (1 / k_max + p)`. -/
theorem dilution_constrained_pooling (Smin θ p : ℝ) (k kmax : ℕ)
    (_hS : 0 < Smin) (hθ : 0 < θ) (hp0 : 0 < p) (hp1 : p < 1)
    (hk_ge : 2 ≤ k) (hk_le : k ≤ kmax) (hkmax_feas : (kmax : ℝ) ≤ Smin / θ) :
    -- (1) Dilution feasibility preserved: S_min / k ≥ θ
    (θ ≤ Smin / (k : ℝ)) ∧
    -- (2) Sharp dilution-constrained Dorfman cost lower floor: E(k, p) ≥ 1 / k_max + p
    ((kmax : ℝ)⁻¹ + p ≤ dorfmanCost k p) ∧
    -- (3) Strict speedup ceiling: 1 / E(k, p) ≤ 1 / (1 / k_max + p) < min(k_max, 1 / p)
    ((dorfmanCost k p)⁻¹ ≤ ((kmax : ℝ)⁻¹ + p)⁻¹ ∧
      ((kmax : ℝ)⁻¹ + p)⁻¹ < (kmax : ℝ) ∧
      ((kmax : ℝ)⁻¹ + p)⁻¹ < p⁻¹) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkmax_pos : (0 : ℝ) < (kmax : ℝ) := by exact_mod_cast (by omega : 0 < kmax)
  have hk_le_r : (k : ℝ) ≤ (kmax : ℝ) := by exact_mod_cast hk_le
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_le1 : 1 - p ≤ 1 := by linarith
  have hpow_le : (1 - p) ^ k ≤ 1 - p := by
    have hk1 : 1 ≤ k := by omega
    calc (1 - p) ^ k = (1 - p) ^ (k - 1) * (1 - p) := by
            rw [← pow_succ, Nat.sub_add_cancel hk1]
      _ ≤ 1 * (1 - p) := mul_le_mul_of_nonneg_right (pow_le_one₀ (le_of_lt h1p_pos) h1p_le1)
            (le_of_lt h1p_pos)
      _ = 1 - p := one_mul _
  have hinv_le : (kmax : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ := inv_anti₀ hk_pos hk_le_r
  have hcost_ge : (kmax : ℝ)⁻¹ + p ≤ dorfmanCost k p := by
    unfold dorfmanCost
    linarith [hinv_le, hpow_le]
  have hfloor_pos : 0 < (kmax : ℝ)⁻¹ + p := add_pos (inv_pos.mpr hkmax_pos) hp0
  refine ⟨?_, hcost_ge, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hk_pos]
    have h1 : (kmax : ℝ) * θ ≤ Smin := (le_div_iff₀ hθ).mp hkmax_feas
    nlinarith [hk_le_r, hθ]
  · exact inv_anti₀ hfloor_pos hcost_ge
  · have h1 : (kmax : ℝ)⁻¹ < (kmax : ℝ)⁻¹ + p := by linarith
    have h2 := inv_strictAnti₀ (inv_pos.mpr hkmax_pos) h1
    rwa [inv_inv] at h2
  · have h1 : p < (kmax : ℝ)⁻¹ + p := by linarith [inv_pos.mpr hkmax_pos]
    exact inv_strictAnti₀ hp0 h1

end Formal.Stats.GroupTesting
