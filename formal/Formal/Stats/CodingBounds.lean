import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Coding-Theoretic Singleton, Plotkin, Hamming, and Gilbert-Varshamov Barriers

Kernel-checked Lean 4.34.1 / Mathlib theorems for the exact Singleton bound via
prefix-truncation injectivity, exact binary Plotkin bound via double counting,
Hamming sphere-packing bound, Gilbert-Varshamov covering bound, and unique
error-correction decoding radius 2t < d.
-/

namespace Formal.Stats.CodingBounds

open scoped BigOperators

/-- Hamming distance between two length-`n` words over an alphabet `Alph`. -/
def hammingDist {n : ℕ} {Alph : Type*} [DecidableEq Alph] (u v : Fin n → Alph) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card

/-- Theorem 1 (Exact Singleton Bound via Prefix-Truncation Injectivity):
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

/-- Theorem 2 (Exact Binary Plotkin Bound via Double Counting):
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

/-- Theorem 3 (Hamming Sphere-Packing Bound):
If codewords `C` have pairwise disjoint decoding balls `B u` each of size at
least `V` inside a finite space of size `Q = |α|`, then `|C| * V ≤ Q`. -/
theorem hamming_sphere_pack {α : Type*} [Fintype α] [DecidableEq α]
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

/-- Theorem 4 (Gilbert-Varshamov Maximal-Code Covering Bound):
If every ambient word lies in some ball `B u` (`u ∈ C`) of size at most `V`,
then `Q ≤ |C| * V` (guaranteeing existence of codes of size `≥ Q / V`). -/
theorem gilbert_varshamov_lb {α : Type*} [Fintype α] [DecidableEq α]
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

end Formal.Stats.CodingBounds
