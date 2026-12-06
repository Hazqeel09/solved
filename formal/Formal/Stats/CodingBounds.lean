import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Coding-Theoretic Singleton, Plotkin, Hamming, and Gilbert-Varshamov Barriers

Singleton bound (prefix truncation), binary Plotkin bound (double counting), the Hamming
sphere-packing bound and the Gilbert-Varshamov existence bound for `q`-ary Hamming balls in
`Fin n → Fin q` with the explicit volume `∑_{i ≤ r} C(n,i)(q-1)^i`, and the unique-decoding
radius `2t < d`. Two abstract packing/covering lemmas are used by the Hamming and GV proofs.
-/

namespace Formal.Stats.CodingBounds

open scoped BigOperators

/-- Hamming distance between two length-`n` words over an alphabet `Alph`. -/
def hammingDist {n : ℕ} {Alph : Type*} [DecidableEq Alph] (u v : Fin n → Alph) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card

/-- Theorem 1 (Singleton bound, 1964, via prefix-truncation injectivity):
For a `q`-ary block code `C` of length `n` and minimum Hamming distance `d`
(`1 ≤ d ≤ n`), truncating to the first `n - d + 1` symbols is injective on `C`,
yielding `|C| ≤ q^(n - d + 1)` (both in `ℕ` and `ℝ`). -/
theorem singleton_bound {n d : ℕ} {Alph : Type*} [Fintype Alph] [DecidableEq Alph]
    (C : Finset (Fin n → Alph)) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hdist : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v) :
    (C.card ≤ (Fintype.card Alph) ^ (n - d + 1)) ∧
    ((C.card : ℝ) ≤ (Fintype.card Alph : ℝ) ^ (n - d + 1)) := by
  let k := n - d + 1
  have hkn : k ≤ n := by omega
  let proj : (Fin n → Alph) → (Fin k → Alph) := fun w i => w ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
  have hinj : Set.InjOn proj (C : Set (Fin n → Alph)) := by
    intro u hu v hv heq
    by_contra hne
    have hd_le : d ≤ hammingDist u v := hdist u hu v hv hne
    let S := Finset.univ.filter (fun i : Fin n => u i ≠ v i)
    let P := Finset.univ.filter (fun i : Fin n => i.val < k)
    have hdisj : Disjoint S P := by
      rw [Finset.disjoint_left]
      intro i hiS hiP
      simp only [S, P, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hiP
      have hidx : proj u ⟨i.val, hiP⟩ = proj v ⟨i.val, hiP⟩ := congrFun heq ⟨i.val, hiP⟩
      exact hiS hidx
    have hPcard : P.card = k := by
      have hbij : P = Finset.univ.image (fun j : Fin k => (⟨j.val, lt_of_lt_of_le j.isLt hkn⟩ : Fin n)) := by
        ext i
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi
          exact ⟨⟨i.val, hi⟩, rfl⟩
        · rintro ⟨j, rfl⟩
          exact j.isLt
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
    have hunion : (S ∪ P).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hPcard, Fintype.card_fin] at hunion
    have hScard : S.card = hammingDist u v := rfl
    omega
  have hcard_le : C.card ≤ (Finset.univ : Finset (Fin k → Alph)).card := by
    calc C.card = (C.image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin k → Alph)).card := Finset.card_le_univ _
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard_le
  exact ⟨hcard_le, by exact_mod_cast hcard_le⟩

/-- Theorem 2 (binary Plotkin bound, via double counting; the classical form without the integer-part refinement):
For a binary code `C` of length `n` with minimum distance `d` obeying `n < 2 d`,
double-counting pairwise Hamming distances yields
`(2 d - n) * |C| ≤ 2 d` and `|C| ≤ 2 d / (2 d - n)`. -/
theorem plotkin_binary_bound {n d : ℕ}
    (C : Finset (Fin n → Bool))
    (hplot : (n : ℝ) < 2 * (d : ℝ))
    (hdist : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v) :
    ((2 * (d : ℝ) - (n : ℝ)) * (C.card : ℝ) ≤ 2 * (d : ℝ)) ∧
    ((C.card : ℝ) ≤ 2 * (d : ℝ) / (2 * (d : ℝ) - (n : ℝ))) := by
  set M : ℝ := (C.card : ℝ)
  have hden : 0 < 2 * (d : ℝ) - (n : ℝ) := by linarith
  by_cases hM0 : C.card = 0
  · have hMz : M = 0 := by simp [M, hM0]
    rw [hMz, mul_zero]
    refine ⟨by positivity, div_nonneg (by positivity) (le_of_lt hden)⟩
  · have hMpos : 0 < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
    -- Lower bound on ∑_{u ∈ C} ∑_{v ∈ C} hammingDist u v
    have hlb_nat : C.card * (C.card - 1) * d ≤ ∑ u ∈ C, ∑ v ∈ C, hammingDist u v := by
      have hinner : ∀ u ∈ C, (C.card - 1) * d ≤ ∑ v ∈ C, hammingDist u v := by
        intro u hu
        have hsplit : ∑ v ∈ C, hammingDist u v =
            hammingDist u u + ∑ v ∈ C.erase u, hammingDist u v :=
          (Finset.add_sum_erase C (fun v => hammingDist u v) hu).symm
        rw [hsplit]
        have hsum_er : (C.erase u).card * d ≤ ∑ v ∈ C.erase u, hammingDist u v := by
          have := Finset.sum_le_sum (s := C.erase u) (f := fun _ => d) (g := fun v => hammingDist u v)
            (fun v hv => hdist u hu v (Finset.mem_of_mem_erase hv) (Ne.symm (Finset.ne_of_mem_erase hv)))
          simpa using this
        rw [Finset.card_erase_of_mem hu] at hsum_er
        omega
      have htot := Finset.sum_le_sum (s := C) (f := fun _ => (C.card - 1) * d)
        (g := fun u => ∑ v ∈ C, hammingDist u v) hinner
      simpa [mul_assoc] using htot
    -- Upper bound on ∑_{u ∈ C} ∑_{v ∈ C} hammingDist u v by swapping sums over coordinates
    have hswap : ∑ u ∈ C, ∑ v ∈ C, hammingDist u v =
        ∑ i : Fin n, ∑ u ∈ C, ∑ v ∈ C, if u i ≠ v i then 1 else 0 := by
      have hpt : ∀ u v : Fin n → Bool,
          hammingDist u v = ∑ i : Fin n, if u i ≠ v i then 1 else 0 := by
        intro u v
        unfold hammingDist
        rw [Finset.card_filter]
      simp_rw [hpt]
      calc ∑ u ∈ C, ∑ v ∈ C, ∑ i : Fin n, (if u i ≠ v i then 1 else 0)
          = ∑ u ∈ C, ∑ i : Fin n, ∑ v ∈ C, (if u i ≠ v i then 1 else 0) :=
              Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
        _ = ∑ i : Fin n, ∑ u ∈ C, ∑ v ∈ C, (if u i ≠ v i then 1 else 0) := Finset.sum_comm
    have hcoord_ub : ∀ i : Fin n,
        ((∑ u ∈ C, ∑ v ∈ C, if u i ≠ v i then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ M ^ 2 / 2 := by
      intro i
      let T := C.filter (fun w => w i = true)
      let F := C.filter (fun w => w i = false)
      have hdisj : Disjoint T F := by
        rw [Finset.disjoint_left]
        intro w hT hF
        simp only [T, F, Finset.mem_filter] at hT hF
        rw [hT.2] at hF
        exact Bool.noConfusion hF.2
      have hunion : T ∪ F = C := by
        ext w
        simp only [T, F, Finset.mem_union, Finset.mem_filter]
        cases hw : w i <;> simp
      have hTF : (T.card : ℝ) + (F.card : ℝ) = M := by
        dsimp only [M]
        rw [← Nat.cast_add, ← Finset.card_union_of_disjoint hdisj, hunion]
      have hcount_nat : (∑ u ∈ C, ∑ v ∈ C, if u i ≠ v i then 1 else 0) = 2 * T.card * F.card := by
        have hsplit_u : ∀ f : (Fin n → Bool) → ℕ, ∑ u ∈ C, f u = ∑ u ∈ T, f u + ∑ u ∈ F, f u := by
          intro f
          rw [← hunion, Finset.sum_union hdisj]
        rw [hsplit_u]
        have hTpart : ∑ u ∈ T, ∑ v ∈ C, (if u i ≠ v i then 1 else 0) = T.card * F.card := by
          have hin : ∀ u ∈ T, ∑ v ∈ C, (if u i ≠ v i then 1 else 0) = F.card := by
            intro u hu
            have hui : u i = true := (Finset.mem_filter.mp hu).2
            rw [hsplit_u]
            have h1 : ∑ v ∈ T, (if u i ≠ v i then 1 else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro v hv
              rw [hui, (Finset.mem_filter.mp hv).2]
              simp
            have h2 : ∑ v ∈ F, (if u i ≠ v i then 1 else 0) = F.card := by
              have : ∀ v ∈ F, (if u i ≠ v i then 1 else 0) = 1 := by
                intro v hv
                rw [hui, (Finset.mem_filter.mp hv).2]
                simp
              rw [Finset.sum_congr rfl this]
              simp
            omega
          rw [Finset.sum_congr rfl hin]
          simp
        have hFpart : ∑ u ∈ F, ∑ v ∈ C, (if u i ≠ v i then 1 else 0) = F.card * T.card := by
          have hin : ∀ u ∈ F, ∑ v ∈ C, (if u i ≠ v i then 1 else 0) = T.card := by
            intro u hu
            have hui : u i = false := (Finset.mem_filter.mp hu).2
            rw [hsplit_u]
            have h1 : ∑ v ∈ T, (if u i ≠ v i then 1 else 0) = T.card := by
              have : ∀ v ∈ T, (if u i ≠ v i then 1 else 0) = 1 := by
                intro v hv
                rw [hui, (Finset.mem_filter.mp hv).2]
                simp
              rw [Finset.sum_congr rfl this]
              simp
            have h2 : ∑ v ∈ F, (if u i ≠ v i then 1 else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro v hv
              rw [hui, (Finset.mem_filter.mp hv).2]
              simp
            omega
          rw [Finset.sum_congr rfl hin]
          simp
        rw [hTpart, hFpart]
        ring
      rw [hcount_nat]
      push_cast
      nlinarith [sq_nonneg ((T.card : ℝ) - (F.card : ℝ)), hTF]
    have hub_real : ((∑ u ∈ C, ∑ v ∈ C, hammingDist u v : ℕ) : ℝ) ≤ (n : ℝ) * (M ^ 2 / 2) := by
      rw [hswap]
      push_cast
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
        (fun i _ => hcoord_ub i)
      simpa using hsum
    have hlb_real : M * (M - 1) * (d : ℝ) ≤ ((∑ u ∈ C, ∑ v ∈ C, hammingDist u v : ℕ) : ℝ) := by
      have h1 : 1 ≤ C.card := Nat.one_le_iff_ne_zero.mpr hM0
      have hsub : ((C.card - 1 : ℕ) : ℝ) = M - 1 := by simpa [M] using Nat.cast_sub (R := ℝ) h1
      have hcast : ((C.card * (C.card - 1) * d : ℕ) : ℝ) ≤
          ((∑ u ∈ C, ∑ v ∈ C, hammingDist u v : ℕ) : ℝ) := by exact_mod_cast hlb_nat
      rw [Nat.cast_mul, Nat.cast_mul, hsub] at hcast
      exact hcast
    have hcomb : M * (M - 1) * (d : ℝ) ≤ (n : ℝ) * (M ^ 2 / 2) := le_trans hlb_real hub_real
    have hmain : (2 * (d : ℝ) - (n : ℝ)) * M ≤ 2 * (d : ℝ) := by
      have hcancel : (M - 1) * (d : ℝ) ≤ (n : ℝ) * (M / 2) := by
        nlinarith [hMpos, hcomb]
      linarith
    exact ⟨hmain, (le_div_iff₀ hden).mpr (by linarith)⟩

/-- Abstract packing lemma (not specific to Hamming balls): if sets `B u` (`u ∈ C`) are pairwise
disjoint, each of size at least `V`, inside a finite type of size `Q`, then `|C| * V ≤ Q`. -/
theorem disjoint_sets_pack {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset α) (B : α → Finset α) (V : ℕ)
    (hdisj : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Disjoint (B u) (B v))
    (hvol : ∀ u ∈ C, V ≤ (B u).card) :
    (C.card * V ≤ Fintype.card α) ∧
    ((C.card : ℝ) * (V : ℝ) ≤ (Fintype.card α : ℝ)) := by
  have h1 : C.card * V ≤ ∑ u ∈ C, (B u).card := by
    have := Finset.sum_le_sum (s := C) (f := fun _ => V) (g := fun u => (B u).card) hvol
    simpa using this
  have h2 : ∑ u ∈ C, (B u).card = (C.biUnion B).card := by
    symm
    exact Finset.card_biUnion (fun u hu v hv hne => hdisj u hu v hv hne)
  have h3 : (C.biUnion B).card ≤ Fintype.card α := Finset.card_le_univ _
  have hnat : C.card * V ≤ Fintype.card α := le_trans h1 (h2 ▸ h3)
  exact ⟨hnat, by exact_mod_cast hnat⟩

/-- Abstract covering lemma (not specific to Hamming balls): if the sets `B u` (`u ∈ C`) cover a
finite type and each has size at most `V`, then `Q ≤ |C| * V`. -/
theorem covering_sets_bound {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset α) (B : α → Finset α) (V : ℕ)
    (hcov : ∀ x : α, ∃ u ∈ C, x ∈ B u)
    (hvol : ∀ u ∈ C, (B u).card ≤ V) :
    (Fintype.card α ≤ C.card * V) ∧
    ((Fintype.card α : ℝ) ≤ (C.card : ℝ) * (V : ℝ)) := by
  have huniv : Finset.univ ⊆ C.biUnion B := by
    intro x _
    rcases hcov x with ⟨u, hu, hxu⟩
    exact Finset.mem_biUnion.mpr ⟨u, hu, hxu⟩
  have h1 : Fintype.card α ≤ (C.biUnion B).card := by
    simpa using Finset.card_le_card huniv
  have h2 : (C.biUnion B).card ≤ ∑ u ∈ C, (B u).card := Finset.card_biUnion_le
  have h3 : ∑ u ∈ C, (B u).card ≤ C.card * V := by
    have := Finset.sum_le_sum (s := C) (f := fun u => (B u).card) (g := fun _ => V) hvol
    simpa using this
  have hnat : Fintype.card α ≤ C.card * V := le_trans h1 (le_trans h2 h3)
  exact ⟨hnat, by exact_mod_cast hnat⟩

/-! ### Hamming balls over `Fin n → Fin q` -/

/-- Hamming distance is symmetric. -/
theorem hammingDist_comm {n : ℕ} {A : Type*} [DecidableEq A] (u v : Fin n → A) :
    hammingDist u v = hammingDist v u := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

/-- Hamming distance obeys the triangle inequality. -/
theorem hammingDist_triangle {n : ℕ} {A : Type*} [DecidableEq A] (u v w : Fin n → A) :
    hammingDist u w ≤ hammingDist u v + hammingDist v w := by
  unfold hammingDist
  calc (Finset.univ.filter (fun i : Fin n => u i ≠ w i)).card
      ≤ (Finset.univ.filter (fun i : Fin n => u i ≠ v i) ∪
          Finset.univ.filter (fun i : Fin n => v i ≠ w i)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_contra h
        push Not at h
        exact hi (h.1.trans h.2)
    _ ≤ _ := Finset.card_union_le _ _

/-- Hamming ball of radius `r` around `u` in `Fin n → Fin q`. -/
def hammingBall {n q : ℕ} (u : Fin n → Fin q) (r : ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter (fun v => hammingDist u v ≤ r)

/-- The `q`-ary Hamming ball volume `∑_{i ≤ r} C(n, i) (q - 1)^i`. -/
def ballVol (q n r : ℕ) : ℕ := ∑ i ∈ Finset.range (r + 1), n.choose i * (q - 1) ^ i

/-- Words whose set of differing coordinates from `u` is exactly `S`: there are `(q - 1)^|S|`. -/
theorem card_diff_fiber {n q : ℕ} (u : Fin n → Fin q) (S : Finset (Fin n)) :
    (Finset.univ.filter (fun v : Fin n → Fin q =>
        Finset.univ.filter (fun i : Fin n => u i ≠ v i) = S)).card = (q - 1) ^ S.card := by
  have h : Finset.univ.filter (fun v : Fin n → Fin q =>
        Finset.univ.filter (fun i : Fin n => u i ≠ v i) = S) =
      Fintype.piFinset (fun j => if j ∈ S then Finset.univ.erase (u j) else {u j}) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.ext_iff]
    constructor
    · intro h j
      have hj := h j
      by_cases hS : j ∈ S
      · simp only [hS, if_true, Finset.mem_erase, Finset.mem_univ, and_true]
        simp only [hS, iff_true, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact fun e => hj e.symm
      · simp only [hS, if_false, Finset.mem_singleton]
        simp only [hS, iff_false, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        exact hj.symm
    · intro h j
      have hj := h j
      by_cases hS : j ∈ S
      · simp only [hS, if_true, Finset.mem_erase, Finset.mem_univ, and_true] at hj
        simp only [hS, iff_true, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun e => hj e.symm
      · simp only [hS, if_false, Finset.mem_singleton] at hj
        simp only [hS, iff_false, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        exact hj.symm
  rw [h, Fintype.card_piFinset]
  have hc : ∀ j : Fin n, (if j ∈ S then Finset.univ.erase (u j) else {u j} :
      Finset (Fin q)).card = if j ∈ S then q - 1 else 1 := by
    intro j
    by_cases hS : j ∈ S
    · simp [hS, Finset.card_erase_of_mem]
    · simp [hS]
  simp_rw [hc]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  simp [Finset.filter_mem_eq_inter]

/-- The Hamming ball has exactly `∑_{i ≤ r} C(n, i) (q - 1)^i` words. -/
theorem card_hammingBall {n q : ℕ} (u : Fin n → Fin q) (r : ℕ) :
    (hammingBall u r).card = ballVol q n r := by
  classical
  set T : Finset (Finset (Fin n)) := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => S.card ≤ r) with hT
  have hmaps : ∀ v ∈ hammingBall u r,
      (Finset.univ.filter (fun i : Fin n => u i ≠ v i)) ∈ T := by
    intro v hv
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hv
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ S ∈ T, ((hammingBall u r).filter (fun v =>
        Finset.univ.filter (fun i : Fin n => u i ≠ v i) = S)).card = (q - 1) ^ S.card := by
    intro S hS
    rw [← card_diff_fiber u S]
    congr 1
    ext v
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have hSr : S.card ≤ r := by simpa [hT] using hS
      have : hammingDist u v = S.card := by rw [hammingDist, h]
      omega
  rw [Finset.sum_congr rfl hfib]
  have hsplit := Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.range (r + 1))
    (g := Finset.card) (f := fun S : Finset (Fin n) => (q - 1) ^ S.card) (by
      intro S hS
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.mem_range.mpr (by omega))
  rw [← hsplit]
  unfold ballVol
  refine Finset.sum_congr rfl fun i hi => ?_
  have hir : i ≤ r := by simpa [Nat.lt_succ_iff] using hi
  have : (T.filter (fun S => S.card = i)) = Finset.powersetCard i (Finset.univ : Finset (Fin n)) := by
    ext S
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2]), this]
  simp

/-- Hamming (sphere-packing) bound, 1950: a `q`-ary code of length `n` with minimum distance
`d > 2t` satisfies `|C| * ∑_{i ≤ t} C(n, i) (q - 1)^i ≤ q^n`. -/
theorem hamming_bound {n q d t : ℕ} (C : Finset (Fin n → Fin q)) (ht : 2 * t < d)
    (hdist : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v) :
    C.card * ballVol q n t ≤ q ^ n := by
  have hdisj : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Disjoint (hammingBall u t) (hammingBall v t) := by
    intro u hu v hv hne
    rw [Finset.disjoint_left]
    intro w hwu hwv
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hwu hwv
    have h1 := hammingDist_triangle u w v
    have h2 := hdist u hu v hv hne
    rw [hammingDist_comm w v] at h1
    omega
  have := (disjoint_sets_pack C (fun u => hammingBall u t) (ballVol q n t) hdisj
    (fun u _ => (card_hammingBall u t).ge)).1
  simpa using this

/-- Gilbert-Varshamov bound, 1952/1957: for `d ≥ 1` there is a `q`-ary code of length `n` and
minimum distance at least `d` with `q^n ≤ |C| * ∑_{i ≤ d-1} C(n, i) (q - 1)^i`. The code `C` is
chosen of maximum cardinality among codes with pairwise distances `≥ d`; non-extendability makes the radius-`d-1` balls
cover the space. -/
theorem gilbert_varshamov {n q d : ℕ} (hd : 1 ≤ d) :
    ∃ C : Finset (Fin n → Fin q),
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v) ∧
      q ^ n ≤ C.card * ballVol q n (d - 1) := by
  classical
  let good : Finset (Fin n → Fin q) → Prop :=
    fun C => ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v
  obtain ⟨C, hCmem, hCmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Fin n → Fin q))).filter good) Finset.card
    ⟨∅, by simp [good]⟩
  have hC : good C := (Finset.mem_filter.mp hCmem).2
  refine ⟨C, hC, ?_⟩
  have hcov : ∀ x : Fin n → Fin q, ∃ u ∈ C, x ∈ hammingBall u (d - 1) := by
    intro x
    by_contra hno
    push Not at hno
    have hfar : ∀ c ∈ C, d ≤ hammingDist c x := by
      intro c hc
      have := hno c hc
      simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at this
      omega
    have hxC : x ∉ C := by
      intro hx
      have := hfar x hx
      simp [hammingDist] at this
      omega
    have hgood : good (insert x C) := by
      intro u hu v hv hne
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact absurd rfl hne
      · rw [hammingDist_comm]; exact hfar v hv
      · exact hfar u hu
      · exact hC u hu v hv hne
    have := hCmax (insert x C) (by simpa using hgood)
    rw [Finset.card_insert_of_notMem hxC] at this
    omega
  have := (covering_sets_bound C (fun u => hammingBall u (d - 1)) (ballVol q n (d - 1)) hcov
    (fun u _ => (card_hammingBall u (d - 1)).le)).1
  simpa using this

/-- Theorem 5 (Unique Error-Correction Radius 2t < d):
In any symmetric metric obeying the triangle inequality, if distinct codewords
`c1, c2` satisfy `d ≤ dist c1 c2` and `2 t < d`, no received word `y` can lie
within radius `t` of both `c1` and `c2`. -/
theorem unique_decode_radius {α : Type*} (dist : α → α → ℝ)
    (hsym : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (c1 c2 y : α) (d t : ℝ)
    (hsep : d ≤ dist c1 c2) (hrad : 2 * t < d)
    (h1 : dist y c1 ≤ t) (h2 : dist y c2 ≤ t) :
    False := by
  have hle : dist c1 c2 ≤ dist c1 y + dist y c2 := htri c1 y c2
  rw [hsym c1 y] at hle
  linarith

/-- Instance of Theorem 5 for Hamming distance (symmetric, triangle inequality): a word `y` cannot
be within Hamming distance `t` of two distinct codewords at distance `≥ d > 2t`. -/
theorem hamming_unique_decode {n : ℕ} {A : Type*} [DecidableEq A] (c1 c2 y : Fin n → A)
    (d t : ℕ) (hsep : d ≤ hammingDist c1 c2) (hrad : 2 * t < d)
    (h1 : hammingDist y c1 ≤ t) (h2 : hammingDist y c2 ≤ t) : False := by
  have := hammingDist_triangle c1 y c2
  rw [hammingDist_comm c1 y] at this
  omega

end Formal.Stats.CodingBounds
