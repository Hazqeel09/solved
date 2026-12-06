import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# UCB1 pull-count bound on the good event, alpha-beta search correctness, rollout truncation, verifier lift

Formalized here:
1. `ucb_subopt_pull_cap`: the algebraic step of the UCB1 analysis (confidence radii versus gap).
2. `ucb1_step_bound`, `ucb1_pull_count_good_event`, `ucb1_regret_good_event`: for a play sequence that
   follows UCB1 (initial round-robin, then greedy in `m j n_j + √(2 ln t / n_j)`), on the *good event*
   (a hypothesis: all confidence intervals `|m j s - μ j| ≤ √(2 ln t / s)` hold) every suboptimal
   arm satisfies `n_i(T) ≤ 8 ln T / Δ_i² + 1` and the regret is at most
   `∑ (8 ln T / Δ_i + Δ_i)` (Auer, Cesa-Bianchi, Fischer 2002, deterministic part of Theorem 1).
   The probability of the good event and the expected-regret bound are not formalized. There is no
   tree in this part, so it is a bandit result and not a UCT result.
3. `ucb_regret_decomp`: pseudo-regret identity.
4. `ab_spec`, `alphabeta_root`: a fail-soft window specification (which implies conditions (9) of Knuth and Moore 1975, Section 2) for alpha-beta on uniform-depth
   finite game trees (negamax form), and `ab d t ⊥ ⊤ = negamax d t`.
5. `rollout_discount_tail`: discounted tail bound.
6. `verifier_bayes_lift`: Bayes posterior lift criterion for a binary verifier.
-/

namespace Formal.Stats.MCTSSearch

open scoped BigOperators

/-- **Algebraic step of the UCB1 analysis.** Under `μ* ≤ μ̂* + rad*` and
`μ̂_i ≤ μ_i + c √(L / n_i)` (`c > 0`, `L ≥ 0`, `n_i > 0`) for an arm with gap `Δ = μ* - μ_i > 0`:
if `4 c² L / Δ² < n_i`, then `μ̂_i + c √(L / n_i) < μ̂* + rad*`. This is a pure inequality; the
pull-count statement built on it is `ucb1_pull_count_good_event`. -/
theorem ucb_subopt_pull_cap {μstar μi μhatStar μhati radStar c L ni : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hni : 0 < ni)
    (hgap : 0 < μstar - μi)
    (hopt : μstar ≤ μhatStar + radStar)
    (hsub : μhati ≤ μi + c * Real.sqrt (L / ni))
    (hpull : 4 * c ^ 2 * L / (μstar - μi) ^ 2 < ni) :
    μhati + c * Real.sqrt (L / ni) < μhatStar + radStar := by
  set Δ : ℝ := μstar - μi
  have hΔ2 : 0 < Δ ^ 2 := pow_pos hgap 2
  have hrad_lt : 2 * c * Real.sqrt (L / ni) < Δ := by
    have hmul : 4 * c ^ 2 * L < ni * Δ ^ 2 := by
      have h1 := (div_lt_iff₀ hΔ2).mp hpull
      linarith
    have hdiv : 4 * c ^ 2 * (L / ni) < Δ ^ 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hni]
      linarith
    have hsq_eq : (2 * c * Real.sqrt (L / ni)) ^ 2 = 4 * c ^ 2 * (L / ni) := by
      have hnn : 0 ≤ L / ni := div_nonneg hL (le_of_lt hni)
      calc (2 * c * Real.sqrt (L / ni)) ^ 2 = 4 * c ^ 2 * Real.sqrt (L / ni) ^ 2 := by ring
        _ = 4 * c ^ 2 * (L / ni) := by rw [Real.sq_sqrt hnn]
    have hnn_lhs : 0 ≤ 2 * c * Real.sqrt (L / ni) := by positivity
    nlinarith
  linarith


/-- **Bandit pseudo-regret identity.**
For `K` arms with pull counts `n : Fin K → ℝ` (`0 ≤ n i`, `∑ n i = T`), true means `μ : Fin K → ℝ`,
and optimal mean `μstar` (`∀ i, μ i ≤ μstar`):
`T * μstar - ∑ i, n i * μ i = ∑ i, n i * (μstar - μ i) ≥ 0`. -/
theorem ucb_regret_decomp {K : ℕ} (n μ : Fin K → ℝ) {T μstar : ℝ}
    (hn : ∀ i : Fin K, 0 ≤ n i) (hsum : ∑ i : Fin K, n i = T)
    (hopt : ∀ i : Fin K, μ i ≤ μstar) :
    T * μstar - (∑ i : Fin K, n i * μ i) = ∑ i : Fin K, n i * (μstar - μ i) ∧
      0 ≤ ∑ i : Fin K, n i * (μstar - μ i) := by
  have hid : T * μstar - (∑ i : Fin K, n i * μ i) = ∑ i : Fin K, n i * (μstar - μ i) := by
    rw [← hsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hnn : 0 ≤ ∑ i : Fin K, n i * (μstar - μ i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (sub_nonneg.mpr (hopt i))
  exact ⟨hid, hnn⟩


/-! ### UCB1 deterministic pull-count bound (Auer, Cesa-Bianchi, Fischer 2002, Theorem 1, deterministic part)

Setting: `K` arms, a play sequence `A : ℕ → Fin K` (arm played in round `t = 0, 1, ...`), and
`m j s`, the empirical mean of arm `j` after `s` pulls. UCB1 plays each arm once, then in round
`t ≥ K` plays an arm maximizing `m j n_j(t) + √(2 ln t / n_j(t))`, `n_j(t)` the number of earlier
pulls of `j`. The *good event* (`GoodEvent`) says all empirical means are within
`√(2 ln t / s)` of the true means for every round `t ≥ K` and count `1 ≤ s ≤ t`; it is a
**hypothesis** here. Its probability (Hoeffding plus a union bound; Auer et al. bound the expected number of interval failures by `π²/3`) is not formalized. No tree is involved, so this is UCB1, not UCT. -/

section UCB1

variable {K : ℕ}

/-- `pulls A i t`: number of rounds `s < t` in which arm `i` was played. -/
def pulls (A : ℕ → Fin K) (i : Fin K) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun s => A s = i)).card

theorem pulls_succ (A : ℕ → Fin K) (i : Fin K) (t : ℕ) :
    pulls A i (t + 1) = pulls A i t + if A t = i then 1 else 0 := by
  unfold pulls
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : A t = i
  · simp [h]
  · simp [h]

theorem pulls_le (A : ℕ → Fin K) (i : Fin K) (t : ℕ) : pulls A i t ≤ t :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- UCB1 index of arm `j` at round `t`. -/
noncomputable def ucbIndex (m : Fin K → ℕ → ℝ) (A : ℕ → Fin K) (t : ℕ) (j : Fin K) : ℝ :=
  m j (pulls A j t) + Real.sqrt (2 * Real.log t / (pulls A j t : ℝ))

/-- The play sequence follows UCB1: initial round-robin, then greedy in the UCB index
(ties broken arbitrarily). -/
def IsUCB1 (A : ℕ → Fin K) (m : Fin K → ℕ → ℝ) : Prop :=
  (∀ t (_ : t < K), (A t : ℕ) = t) ∧
    ∀ t, K ≤ t → ∀ j, ucbIndex m A t j ≤ ucbIndex m A t (A t)

/-- The good event: all confidence intervals hold (a hypothesis, see the section comment). -/
def GoodEvent (μ : Fin K → ℝ) (m : Fin K → ℕ → ℝ) : Prop :=
  ∀ t, K ≤ t → ∀ j s, 1 ≤ s → s ≤ t → |m j s - μ j| ≤ Real.sqrt (2 * Real.log t / (s : ℝ))

theorem pulls_pos_of_init {A : ℕ → Fin K} (hinit : ∀ t (_ : t < K), (A t : ℕ) = t)
    (i : Fin K) {t : ℕ} (ht : K ≤ t) : 0 < pulls A i t := by
  unfold pulls
  apply Finset.card_pos.mpr
  refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le i.2 ht), ?_⟩⟩
  exact Fin.ext (hinit i.val i.2)

theorem pulls_le_one_of_init {A : ℕ → Fin K} (hinit : ∀ t (_ : t < K), (A t : ℕ) = t)
    (i : Fin K) {t : ℕ} (ht : t ≤ K) : pulls A i t ≤ 1 := by
  unfold pulls
  apply Finset.card_le_one.mpr
  intro a ha b hb
  rw [Finset.mem_filter, Finset.mem_range] at ha hb
  have h1 := hinit a (lt_of_lt_of_le ha.1 ht)
  have h2 := hinit b (lt_of_lt_of_le hb.1 ht)
  rw [ha.2] at h1
  rw [hb.2] at h2
  omega

/-- If arm `i` (with `μ i < μ o`, `o` an optimal arm) is played in round `t`, `K ≤ t < T`, then on
the good event its earlier pull count is at most `8 ln T / Δ²`. -/
theorem ucb1_step_bound {A : ℕ → Fin K} {m : Fin K → ℕ → ℝ} {μ : Fin K → ℝ}
    (hU : IsUCB1 A m) (hG : GoodEvent μ m) {o i : Fin K} (hi : μ i < μ o)
    {t T : ℕ} (hKt : K ≤ t) (htT : t < T) (hAt : A t = i) :
    (pulls A i t : ℝ) ≤ 8 * Real.log T / (μ o - μ i) ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hΔ : 0 < μ o - μ i := sub_pos.mpr hi
  have hni : (0 : ℝ) < pulls A i t := Nat.cast_pos.mpr (pulls_pos_of_init hU.1 i hKt)
  have hnop : 0 < pulls A o t := pulls_pos_of_init hU.1 o hKt
  have hno : (0 : ℝ) < pulls A o t := Nat.cast_pos.mpr hnop
  have hK1 : 1 ≤ K := by have := i.2; omega
  have ht1 : 1 ≤ t := hK1.trans hKt
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast ht1)
  have hlogle : Real.log t ≤ Real.log T :=
    Real.log_le_log htpos (by exact_mod_cast htT.le)
  have hgo := hG t hKt o (pulls A o t) hnop (pulls_le A o t)
  have hgi := hG t hKt i (pulls A i t) (pulls_pos_of_init hU.1 i hKt) (pulls_le A i t)
  have hopt : μ o ≤ m o (pulls A o t) + Real.sqrt (2 * Real.log t / (pulls A o t : ℝ)) := by
    linarith [(abs_le.mp hgo).1]
  have hsub : m i (pulls A i t) ≤ μ i + 1 * Real.sqrt (2 * Real.log t / (pulls A i t : ℝ)) := by
    linarith [(abs_le.mp hgi).2]
  have hpull : 4 * (1 : ℝ) ^ 2 * (2 * Real.log t) / (μ o - μ i) ^ 2 < (pulls A i t : ℝ) := by
    have e : 4 * (1 : ℝ) ^ 2 * (2 * Real.log t) = 8 * Real.log t := by ring
    rw [e]
    refine lt_of_le_of_lt ?_ hlt
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have key := ucb_subopt_pull_cap (c := 1) (L := 2 * Real.log t) one_pos (by linarith) hni
    (sub_pos.mpr hi) hopt hsub hpull
  have hg := hU.2 t hKt o
  unfold ucbIndex at hg
  rw [hAt] at hg
  linarith

/-- **UCB1 pull-count bound on the good event** (Auer, Cesa-Bianchi, Fischer 2002, proof of
Theorem 1, deterministic part). If the play sequence follows UCB1 and the good event holds, `o` is an
optimal arm and `μ i < μ o`, then for every horizon `T ≥ 1`,
`n_i(T) ≤ 8 ln T / (μ o - μ i)^2 + 1`. -/
theorem ucb1_pull_count_good_event {A : ℕ → Fin K} {m : Fin K → ℕ → ℝ} {μ : Fin K → ℝ}
    (hU : IsUCB1 A m) (hG : GoodEvent μ m) {o i : Fin K} (hi : μ i < μ o) {T : ℕ} (hT : 1 ≤ T) :
    (pulls A i T : ℝ) ≤ 8 * Real.log T / (μ o - μ i) ^ 2 + 1 := by
  have hΔ : 0 < μ o - μ i := sub_pos.mpr hi
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT)
  have hB : 0 ≤ 8 * Real.log T / (μ o - μ i) ^ 2 := by positivity
  have claim : ∀ t, t ≤ T → (pulls A i t : ℝ) ≤ 8 * Real.log T / (μ o - μ i) ^ 2 + 1 := by
    intro t
    induction t with
    | zero => intro _; simp [pulls]; linarith
    | succ t ih =>
      intro hle
      have ih' := ih (by omega)
      rw [pulls_succ]
      by_cases hAt : A t = i
      · simp only [hAt, ↓reduceIte]
        rcases lt_or_ge t K with htK | htK
        · have h1 : pulls A i (t + 1) ≤ 1 := pulls_le_one_of_init hU.1 i (by omega)
          have h1' : (pulls A i (t + 1) : ℝ) ≤ 1 := by exact_mod_cast h1
          rw [pulls_succ] at h1'; simp only [hAt, ↓reduceIte] at h1'
          linarith
        · have := ucb1_step_bound hU hG hi htK (by omega : t < T) hAt (o := o)
          push_cast
          linarith
      · simp only [hAt, ↓reduceIte]; simpa using ih'
  exact claim T le_rfl

theorem regret_fiber (A : ℕ → Fin K) (μ : Fin K → ℝ) (c : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (c - μ (A t)) = ∑ i, (pulls A i T : ℝ) * (c - μ i) := by
  rw [← Finset.sum_fiberwise (Finset.range T) A (fun t => c - μ (A t))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => c - μ j)
    (fun t ht => by rw [(Finset.mem_filter.mp ht).2])]
  rw [Finset.sum_const, nsmul_eq_mul, pulls, mul_comm]

/-- **UCB1 regret on the good event.** With the hypotheses of `ucb1_pull_count_good_event` for all
suboptimal arms, `∑_{t<T} (μ o - μ (A t)) ≤ ∑_{i : μ i < μ o} (8 ln T / (μ o - μ i) + (μ o - μ i))`. -/
theorem ucb1_regret_good_event {A : ℕ → Fin K} {m : Fin K → ℕ → ℝ} {μ : Fin K → ℝ}
    (hU : IsUCB1 A m) (hG : GoodEvent μ m) {o : Fin K} (ho : ∀ j, μ j ≤ μ o) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, (μ o - μ (A t)) ≤
      ∑ i ∈ Finset.univ.filter (fun i => μ i < μ o),
        (8 * Real.log T / (μ o - μ i) + (μ o - μ i)) := by
  rw [regret_fiber A μ (μ o) T,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => μ i < μ o)]
  have hz : ∑ i ∈ Finset.univ.filter (fun i => ¬ μ i < μ o), (pulls A i T : ℝ) * (μ o - μ i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have : μ i = μ o := le_antisymm (ho i) (not_lt.mp (Finset.mem_filter.mp hi).2)
    simp [this]
  rw [hz, add_zero]
  refine Finset.sum_le_sum fun i hi => ?_
  have hlt : μ i < μ o := (Finset.mem_filter.mp hi).2
  have hΔ : 0 < μ o - μ i := sub_pos.mpr hlt
  have h := ucb1_pull_count_good_event hU hG hlt hT
  calc (pulls A i T : ℝ) * (μ o - μ i)
      ≤ (8 * Real.log T / (μ o - μ i) ^ 2 + 1) * (μ o - μ i) :=
        mul_le_mul_of_nonneg_right h hΔ.le
    _ = 8 * Real.log T / (μ o - μ i) + (μ o - μ i) := by field_simp

end UCB1

/-! ### Alpha-beta search on finite game trees (Knuth and Moore 1975)

Trees have uniform depth `d`: a depth-`0` tree is a leaf value in `ℝ`, a depth-`d+1` tree is a list
of depth-`d` subtrees. Values are in negamax form: `negamax` of a leaf is its value, and of an
inner node the maximum of the negated child values (`⊥` for an empty child list). `ab` is the
fail-soft variant (Fishburn) of the alpha-beta procedure `F2` of Knuth and Moore, whose `F2` is fail-hard
(starts with `m := α`). The theorem `ab_spec` is a fail-soft window specification that implies their
correctness conditions (9) (Section 2, pp. 297-298), and `alphabeta_root` is their (10): it says the search with window `(⊥, ⊤)` returns the
negamax value. Arbitrary-depth leaves are not covered (uniform depth only). -/

section AlphaBeta

/-- Uniform-depth game trees. -/
def GT : ℕ → Type
  | 0 => ℝ
  | d + 1 => List (GT d)

/-- Negamax value. -/
noncomputable def negamax : (d : ℕ) → GT d → EReal
  | 0, v => ((show ℝ from v : ℝ) : EReal)
  | d + 1, cs => ((cs : List (GT d)).map (fun c => -negamax d c)).foldr max ⊥

/-- Loop over the children of a node (fail-soft alpha-beta, `m` is the running best value). -/
noncomputable def abLoop {X : Type} (F : X → EReal → EReal → EReal) :
    List X → EReal → EReal → EReal → EReal
  | [], m, _, _ => m
  | c :: cs, m, α, β =>
      if β ≤ max m (-F c (-β) (-(max α m))) then max m (-F c (-β) (-(max α m)))
      else abLoop F cs (max m (-F c (-β) (-(max α m)))) α β

/-- Fail-soft alpha-beta search of a tree in the window `(α, β)`. -/
noncomputable def ab : (d : ℕ) → GT d → EReal → EReal → EReal
  | 0, v, _, _ => ((show ℝ from v : ℝ) : EReal)
  | d + 1, cs, α, β => abLoop (ab d) (cs : List (GT d)) ⊥ α β

/-- The specification of a window search: `g` is the returned value, `v` the true value. -/
def Spec {X : Type*} [LinearOrder X] (v α β g : X) : Prop :=
  (v ≤ α → v ≤ g ∧ g ≤ α) ∧ (α < v → v < β → g = v) ∧ (β ≤ v → β ≤ g ∧ g ≤ v)

theorem inv_step {X : Type*} [LinearOrder X] {p m u t α β : X} (hαβ : α < β) (hmβ : m < β)
    (hI : Spec p α β m) (hB : Spec u (max α m) β t) :
    Spec (max p u) α β (max m t) := by
  obtain ⟨A1, A2, A3⟩ := hI
  obtain ⟨B1, B2, B3⟩ := hB
  have hpβ : p < β := by
    by_contra h
    exact absurd (A3 (not_lt.mp h)).1 (not_le.mpr hmβ)
  have hP : (p ≤ α ∧ p ≤ m ∧ m ≤ α) ∨ (α < p ∧ m = p) := by
    rcases le_or_gt p α with h | h
    · exact Or.inl ⟨h, (A1 h).1, (A1 h).2⟩
    · exact Or.inr ⟨h, A2 h hpβ⟩
  have hU : (u ≤ max α m ∧ u ≤ t ∧ t ≤ max α m) ∨ (max α m < u ∧ u < β ∧ t = u) ∨
      (β ≤ u ∧ β ≤ t ∧ t ≤ u) := by
    rcases le_or_gt u (max α m) with h | h
    · exact Or.inl ⟨h, (B1 h).1, (B1 h).2⟩
    · rcases lt_or_ge u β with h' | h'
      · exact Or.inr (Or.inl ⟨h, h', B2 h h'⟩)
      · exact Or.inr (Or.inr ⟨h', (B3 h').1, (B3 h').2⟩)
  clear A1 A2 A3 B1 B2 B3
  rcases hP with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;>
    rcases hU with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ <;>
    refine ⟨fun h => ⟨?_, ?_⟩, fun h h' => ?_, fun h => ⟨?_, ?_⟩⟩ <;> order

theorem cut_spec {X : Type*} [LinearOrder X] {p m α β : X} (hαβ : α < β)
    (hI : Spec p α β m) (hcut : β ≤ m) (r : X) : Spec (max p r) α β m := by
  obtain ⟨A1, A2, A3⟩ := hI
  have hp : β ≤ p := by
    by_contra h
    rcases le_or_gt p α with h1 | h1
    · have := (A1 h1).2; order
    · have := A2 h1 (not_le.mp h); order
  have := (A3 hp).2
  refine ⟨fun h => ⟨?_, ?_⟩, fun h h' => ?_, fun h => ⟨?_, ?_⟩⟩ <;> order

/-- Negation transports a window specification. -/
theorem spec_of_neg {w g a β : EReal} (h : Spec w (-β) (-a) g) : Spec (-w) a β (-g) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun hu => ?_, fun hlt hlt' => ?_, fun hb => ?_⟩
  · have : -a ≤ w := by simpa using EReal.neg_le_neg_iff.mpr hu
    obtain ⟨c1, c2⟩ := h3 this
    exact ⟨EReal.neg_le_neg_iff.mpr c2, by simpa using EReal.neg_le_neg_iff.mpr c1⟩
  · have e1 : w < -a := by simpa using EReal.neg_lt_neg_iff.mpr hlt
    have e2 : -β < w := by simpa using EReal.neg_lt_neg_iff.mpr hlt'
    rw [h2 e2 e1]
  · have : w ≤ -β := by simpa using EReal.neg_le_neg_iff.mpr hb
    obtain ⟨c1, c2⟩ := h1 this
    exact ⟨by simpa using EReal.neg_le_neg_iff.mpr c2, EReal.neg_le_neg_iff.mpr c1⟩

/-- Loop invariant: if the current best `m` is a window estimate of the already processed
maximum `p`, then the loop returns a window estimate of the overall maximum. -/
theorem abLoop_spec {X : Type} (F : X → EReal → EReal → EReal) (V : X → EReal)
    (hF : ∀ c α β, α < β → Spec (V c) α β (F c α β)) :
    ∀ (cs : List X) (p m α β : EReal), α < β → m < β → Spec p α β m →
      Spec (max p ((cs.map (fun c => -V c)).foldr max ⊥)) α β (abLoop F cs m α β) := by
  intro cs
  induction cs with
  | nil =>
    intro p m α β _ _ hI
    simpa [abLoop] using hI
  | cons c cs ih =>
    intro p m α β hαβ hmβ hI
    have haβ : max α m < β := max_lt hαβ hmβ
    have hchild := spec_of_neg (hF c (-β) (-(max α m)) (EReal.neg_lt_neg_iff.mpr haβ))
    have hstep := inv_step hαβ hmβ hI hchild
    simp only [List.map_cons, List.foldr_cons]
    rw [← max_assoc]
    unfold abLoop
    split_ifs with hcut
    · exact cut_spec hαβ hstep hcut _
    · exact ih _ _ α β hαβ (not_le.mp hcut) hstep

theorem spec_bot {α β : EReal} (hαβ : α < β) : Spec (⊥ : EReal) α β ⊥ := by
  refine ⟨fun _ => ⟨le_rfl, bot_le⟩, fun h _ => absurd h (not_lt.mpr bot_le), fun h => ?_⟩
  exact absurd (lt_of_lt_of_le hαβ h) (not_lt.mpr bot_le)

/-- **Fail-soft alpha-beta window specification (implies Knuth–Moore conditions (9); uniform-depth trees).** For every tree and every
window `α < β`, with `v` the negamax value and `g` the search result:
`v ≤ α → v ≤ g ≤ α`; `α < v < β → g = v`; `β ≤ v → β ≤ g ≤ v`. -/
theorem ab_spec : ∀ (d : ℕ) (t : GT d) (α β : EReal), α < β →
    Spec (negamax d t) α β (ab d t α β) := by
  intro d
  induction d with
  | zero =>
    intro t α β _
    simp only [negamax, ab]
    refine ⟨fun h => ⟨le_rfl, h⟩, fun _ _ => rfl, fun h => ⟨h, le_rfl⟩⟩
  | succ d ih =>
    intro t α β hαβ
    have := abLoop_spec (ab d) (negamax d) ih (t : List (GT d)) ⊥ ⊥ α β hαβ
      (lt_of_le_of_lt bot_le hαβ) (spec_bot hαβ)
    simpa [negamax, ab] using this

/-- **Alpha-beta with the full window returns the negamax value.** -/
theorem alphabeta_root (d : ℕ) (t : GT d) : ab d t ⊥ ⊤ = negamax d t := by
  obtain ⟨h1, h2, h3⟩ := ab_spec d t ⊥ ⊤ (by simp)
  set v := negamax d t
  set g := ab d t ⊥ ⊤
  by_cases hb : v ≤ ⊥
  · obtain ⟨c1, c2⟩ := h1 hb
    exact le_antisymm (c2.trans bot_le) c1
  · by_cases ht : ⊤ ≤ v
    · obtain ⟨c1, c2⟩ := h3 ht
      exact le_antisymm c2 (le_top.trans c1)
    · exact h2 (not_le.mp hb) (not_le.mp ht)

end AlphaBeta

/-- **Discounted rollout truncation tail bound.**
For discount factor `γ ∈ [0, 1)`, bounded rewards `|r t| ≤ R` (`0 ≤ R`), truncation depth `H : ℕ`,
and any finite horizon extension `K : ℕ`:
`|∑ k ∈ Finset.range K, γ ^ (H + k) * r (H + k)| ≤ R * γ^H * (1 - γ^K) / (1 - γ) ≤ R * γ^H / (1 - γ)`. -/
theorem rollout_discount_tail (r : ℕ → ℝ) {γ R : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : 0 ≤ R) (hr : ∀ t : ℕ, |r t| ≤ R) (H K : ℕ) :
    |∑ k ∈ Finset.range K, γ ^ (H + k) * r (H + k)| ≤ R * γ ^ H * (1 - γ ^ K) / (1 - γ) ∧
      R * γ ^ H * (1 - γ ^ K) / (1 - γ) ≤ R * γ ^ H / (1 - γ) := by
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have hgeom : (∑ k ∈ Finset.range K, γ ^ k) = (1 - γ ^ K) / (1 - γ) := by
    have h1 : (∑ k ∈ Finset.range K, γ ^ k) * (1 - γ) = 1 - γ ^ K := by
      induction K with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
    exact eq_div_of_mul_eq (ne_of_gt h1m) h1
  have h1 : |∑ k ∈ Finset.range K, γ ^ (H + k) * r (H + k)| ≤
      R * γ ^ H * (1 - γ ^ K) / (1 - γ) := by
    calc |∑ k ∈ Finset.range K, γ ^ (H + k) * r (H + k)|
        ≤ ∑ k ∈ Finset.range K, |γ ^ (H + k) * r (H + k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, γ ^ (H + k) * R := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
          exact mul_le_mul_of_nonneg_left (hr (H + k)) (pow_nonneg hγ0 _)
      _ = R * γ ^ H * ∑ k ∈ Finset.range K, γ ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_add]; ring
      _ = R * γ ^ H * (1 - γ ^ K) / (1 - γ) := by rw [hgeom]; ring
  have h2 : R * γ ^ H * (1 - γ ^ K) / (1 - γ) ≤ R * γ ^ H / (1 - γ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt h1m)
    have hpow : 0 ≤ γ ^ K := pow_nonneg hγ0 K
    have hrg : 0 ≤ R * γ ^ H := mul_nonneg hR (pow_nonneg hγ0 H)
    nlinarith
  exact ⟨h1, h2⟩

/-- **Bayes posterior lift criterion for an imperfect verifier.**
For rollout base pass probability `p ∈ (0, 1)` and verifier rates `α > 0` (TPR), `β ≥ 0` (FPR):
posterior precision `p * α / (p * α + (1 - p) * β)` strictly beats base rate `p` if and only if
`β < α`. -/
theorem verifier_bayes_lift {p α β : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α) (hβ : 0 ≤ β) :
    p < p * α / (p * α + (1 - p) * β) ↔ β < α := by
  have hden : 0 < p * α + (1 - p) * β := by nlinarith
  rw [lt_div_iff₀ hden]
  have hdiff : p * α - p * (p * α + (1 - p) * β) = p * (1 - p) * (α - β) := by ring
  have hp1p : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  constructor
  · intro h
    have hpos : 0 < p * (1 - p) * (α - β) := by linarith
    have hsub := pos_of_mul_pos_right hpos (le_of_lt hp1p)
    linarith
  · intro h
    have hpos : 0 < p * (1 - p) * (α - β) := mul_pos hp1p (sub_pos.mpr h)
    linarith


end Formal.Stats.MCTSSearch
