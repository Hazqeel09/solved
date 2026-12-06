import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Register need of binary expression trees (Ershov / Sethi-Ullman / Strahler number)

Kernel-checked Lean 4.34.1 / Mathlib development. The main result
`Formal.Geometry.TapePebble.BTree.pebble_number_eq_label` shows that on a binary tree the
minimum peak number of pebbles over all runs of the black pebble game with sliding that
pebble the root (recomputation allowed) equals the Ershov/Strahler number of the tree.
Corollaries cover complete trees (`h + 1`) and left combs (`2`). The file also contains
three elementary accounting lemmas (live-buffer floor, splicing, slot counting) and an AM-GM
lemma for the two-level checkpoint cost; these are not deep and are labelled as such.
-/

namespace Formal.Geometry.TapePebble

open scoped BigOperators

/-! ## Register need of binary expression trees (Ershov / Sethi-Ullman / Strahler)

Model. `BTree` is a binary expression tree: a leaf is an operand that must be loaded into a
register; an internal node is a binary operation. A configuration `Cfg T` records which nodes
currently hold a pebble (a register). One `Step` is a move of the black pebble game with
sliding on the tree: place a pebble on a leaf; place a pebble on an internal node whose two
children both hold pebbles, optionally sliding (removing) one child's pebble in the same
move; remove any one pebble; or stay. Recomputation is allowed (a node may be pebbled
again after its pebble was removed). The cost of a run is the largest number of pebbles in
any configuration along the run. -/

/-- Binary expression trees. -/
inductive BTree : Type
  | leaf : BTree
  | node : BTree → BTree → BTree

namespace BTree

/-- Ershov / Strahler number: leaves have value `1`; an internal node has the common value
`a + 1` if both children have value `a`, and the maximum of the children values otherwise. -/
def label : BTree → ℕ
  | leaf => 1
  | node l r => if label l = label r then label l + 1 else max (label l) (label r)

theorem label_pos : ∀ T : BTree, 1 ≤ label T
  | leaf => le_refl _
  | node l r => by
      unfold label
      split_ifs
      · omega
      · exact le_trans (label_pos l) (le_max_left _ _)

/-- Complete binary tree of height `h` (`2^h` leaves). -/
def complete : ℕ → BTree
  | 0 => leaf
  | h + 1 => node (complete h) (complete h)

theorem label_complete (h : ℕ) : label (complete h) = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [complete, label, ih]

/-- Left comb (caterpillar) with `k + 1` leaves. -/
def comb : ℕ → BTree
  | 0 => leaf
  | k + 1 => node (comb k) leaf

theorem label_comb (k : ℕ) : label (comb (k + 1)) = 2 := by
  induction k with
  | zero => simp [comb, label]
  | succ k ih =>
    show label (node (comb (k + 1)) leaf) = 2
    simp [label, ih]

/-- Pebble configurations: a Boolean per node, stored recursively. -/
abbrev Cfg : BTree → Type
  | leaf => Bool
  | node l r => Cfg l × Cfg r × Bool

/-- Number of pebbles. -/
def size : (T : BTree) → Cfg T → ℕ
  | leaf, c => if c then 1 else 0
  | node l r, c => size l c.1 + size r c.2.1 + (if c.2.2 then 1 else 0)

/-- Does the root hold a pebble? -/
def root : (T : BTree) → Cfg T → Bool
  | leaf, c => c
  | node _ _, c => c.2.2

/-- The configuration without pebbles. -/
def empty : (T : BTree) → Cfg T
  | leaf => false
  | node l r => (empty l, empty r, false)

/-- The configuration holding only the root pebble. -/
def single : (T : BTree) → Cfg T
  | leaf => true
  | node l r => (empty l, empty r, true)

/-- Remove the root pebble. -/
def dropRoot : (T : BTree) → Cfg T → Cfg T
  | leaf, _ => false
  | node _ _, c => (c.1, c.2.1, false)

/-- One move of the black pebble game with sliding (see the module comment). -/
def Step : (T : BTree) → Cfg T → Cfg T → Prop
  | leaf, c, c' => c' = c ∨ (c = false ∧ c' = true) ∨ (c = true ∧ c' = false)
  | node l r, c, c' =>
      (c' = c) ∨
      (Step l c.1 c'.1 ∧ c'.2.1 = c.2.1 ∧ c'.2.2 = c.2.2) ∨
      (c'.1 = c.1 ∧ Step r c.2.1 c'.2.1 ∧ c'.2.2 = c.2.2) ∨
      (c'.1 = c.1 ∧ c'.2.1 = c.2.1 ∧ c.2.2 = true ∧ c'.2.2 = false) ∨
      (root l c.1 = true ∧ root r c.2.1 = true ∧ c.2.2 = false ∧ c'.2.2 = true ∧
        ((c'.1 = c.1 ∧ c'.2.1 = c.2.1) ∨
         (c'.1 = dropRoot l c.1 ∧ c'.2.1 = c.2.1) ∨
         (c'.1 = c.1 ∧ c'.2.1 = dropRoot r c.2.1)))

theorem step_refl : ∀ (T : BTree) (c : Cfg T), Step T c c
  | leaf, _ => Or.inl rfl
  | node _ _, _ => Or.inl rfl

theorem step_dropRoot : ∀ (T : BTree) (c : Cfg T), root T c = true → Step T c (dropRoot T c)
  | leaf, c, h => by
      right; right
      exact ⟨by simpa [root] using h, rfl⟩
  | node l r, c, h => by
      right; right; right; left
      exact ⟨rfl, rfl, by simpa [root] using h, rfl⟩

theorem dropRoot_single (T : BTree) : dropRoot T (single T) = empty T := by
  cases T <;> rfl

theorem size_empty : ∀ T : BTree, size T (empty T) = 0
  | leaf => rfl
  | node l r => by simp [size, empty, size_empty l, size_empty r]

theorem size_single : ∀ T : BTree, size T (single T) = 1
  | leaf => rfl
  | node l r => by simp [size, single, size_empty l, size_empty r]

theorem eq_empty_of_size_zero : ∀ (T : BTree) (c : Cfg T), size T c = 0 → c = empty T
  | leaf, c, h => by
      cases c <;> simp_all [size, empty]
  | node l r, c, h => by
      obtain ⟨cl, cr, b⟩ := c
      simp only [size] at h
      have h1 : size l cl = 0 := by omega
      have h2 : size r cr = 0 := by omega
      have h3 : b = false := by
        cases b <;> simp_all
      simp [empty, eq_empty_of_size_zero l cl h1, eq_empty_of_size_zero r cr h2, h3]

theorem root_empty : ∀ T : BTree, root T (empty T) = false
  | leaf => rfl
  | node _ _ => rfl

theorem size_node_ge (l r : BTree) (c : Cfg (node l r)) :
    size l c.1 ≤ size (node l r) c ∧ size r c.2.1 ≤ size (node l r) c := by
  simp only [size]
  omega

theorem one_le_size_of_root : ∀ (T : BTree) (c : Cfg T), root T c = true → 1 ≤ size T c
  | leaf, c, h => by simp_all [root, size]
  | node l r, c, h => by simp_all [root, size]

end BTree

namespace BTree

/-- A run of length `n`: it starts from the empty configuration and every consecutive pair
of configurations is related by one `Step`. -/
structure IsRun (T : BTree) (n : ℕ) (s : ℕ → Cfg T) : Prop where
  start : s 0 = empty T
  step : ∀ i, i < n → Step T (s i) (s (i + 1))

theorem IsRun.mono {T : BTree} {n n' : ℕ} {s : ℕ → Cfg T} (h : IsRun T n s) (hn : n' ≤ n) :
    IsRun T n' s :=
  ⟨h.start, fun i hi => h.step i (lt_of_lt_of_le hi hn)⟩

theorem step_left (l r : BTree) (c c' : Cfg (node l r)) (h : Step (node l r) c c') :
    Step l c.1 c'.1 := by
  rcases h with h | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -, -⟩ | ⟨hl, -, -, -, h | h | h⟩
  · rw [h]; exact step_refl _ _
  · exact h
  · rw [h]; exact step_refl _ _
  · rw [h]; exact step_refl _ _
  · rw [h.1]; exact step_refl _ _
  · rw [h.1]; exact step_dropRoot _ _ hl
  · rw [h.1]; exact step_refl _ _

theorem step_right (l r : BTree) (c c' : Cfg (node l r)) (h : Step (node l r) c c') :
    Step r c.2.1 c'.2.1 := by
  rcases h with h | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -, -⟩ | ⟨-, hr, -, -, h | h | h⟩
  · rw [h]; exact step_refl _ _
  · rw [h]; exact step_refl _ _
  · exact h
  · rw [h]; exact step_refl _ _
  · rw [h.2]; exact step_refl _ _
  · rw [h.2]; exact step_refl _ _
  · rw [h.2]; exact step_dropRoot _ _ hr

theorem run_left {l r : BTree} {n : ℕ} {s : ℕ → Cfg (node l r)} (h : IsRun (node l r) n s)
    (a : ℕ) (ha : a ≤ n) (hz : size l (s a).1 = 0) :
    IsRun l (n - a) (fun j => (s (a + j)).1) := by
  refine ⟨?_, fun j hj => ?_⟩
  · simpa using eq_empty_of_size_zero l _ hz
  · exact step_left l r _ _ (h.step (a + j) (by omega))

theorem run_right {l r : BTree} {n : ℕ} {s : ℕ → Cfg (node l r)} (h : IsRun (node l r) n s)
    (a : ℕ) (ha : a ≤ n) (hz : size r (s a).2.1 = 0) :
    IsRun r (n - a) (fun j => (s (a + j)).2.1) := by
  refine ⟨?_, fun j hj => ?_⟩
  · simpa using eq_empty_of_size_zero r _ hz
  · exact step_right l r _ _ (h.step (a + j) (by omega))

/-- Pure counting step of the lower bound. If, from every time at which a side is empty, that
side reaches `a` pebbles later (before `m`), then at some time `i ≤ m` the two sides together
hold `a + 1` pebbles. The side that was empty last restarts from scratch and reaches `a`;
the other side is non-empty from then on. -/
theorem combine_peaks (m a : ℕ) (ha : 1 ≤ a) (szA szB : ℕ → ℕ)
    (hA0 : szA 0 = 0) (hB0 : szB 0 = 0)
    (HA : ∀ t, t ≤ m → szA t = 0 → ∃ i, t ≤ i ∧ i ≤ m ∧ a ≤ szA i)
    (HB : ∀ t, t ≤ m → szB t = 0 → ∃ i, t ≤ i ∧ i ≤ m ∧ a ≤ szB i) :
    ∃ i, i ≤ m ∧ a + 1 ≤ szA i + szB i := by
  classical
  set sL := Nat.findGreatest (fun i => szA i = 0) m with hsLdef
  set sR := Nat.findGreatest (fun i => szB i = 0) m with hsRdef
  have hsL : szA sL = 0 := Nat.findGreatest_spec (P := fun i => szA i = 0) (Nat.zero_le m) hA0
  have hsR : szB sR = 0 := Nat.findGreatest_spec (P := fun i => szB i = 0) (Nat.zero_le m) hB0
  have hLm : sL ≤ m := Nat.findGreatest_le m
  have hRm : sR ≤ m := Nat.findGreatest_le m
  have hgL : ∀ k, sL < k → k ≤ m → szA k ≠ 0 := fun k hk hkm =>
    Nat.findGreatest_is_greatest (P := fun i => szA i = 0) hk hkm
  have hgR : ∀ k, sR < k → k ≤ m → szB k ≠ 0 := fun k hk hkm =>
    Nat.findGreatest_is_greatest (P := fun i => szB i = 0) hk hkm
  rcases le_total sL sR with h | h
  · obtain ⟨i, hi1, hi2, hi3⟩ := HB sR hRm hsR
    have : szA i ≠ 0 := by
      by_cases hlt : sL < i
      · exact hgL i hlt hi2
      · exfalso
        have : i = sR := by omega
        subst this
        omega
    exact ⟨i, hi2, by omega⟩
  · obtain ⟨i, hi1, hi2, hi3⟩ := HA sL hLm hsL
    have : szB i ≠ 0 := by
      by_cases hlt : sR < i
      · exact hgR i hlt hi2
      · exfalso
        have : i = sL := by omega
        subst this
        omega
    exact ⟨i, hi2, by omega⟩

/-- Lower bound: any run (recomputation allowed) that ever pebbles the root passes through
a configuration with at least `label T` pebbles. -/
theorem peak_lower : ∀ (T : BTree) (n : ℕ) (s : ℕ → Cfg T), IsRun T n s →
    root T (s n) = true → ∃ i, i ≤ n ∧ label T ≤ size T (s i)
  | leaf, n, s, h, hr => by
      have h1 : s n = true := hr
      exact ⟨n, le_rfl, by simp [label, size, h1]⟩
  | node l r, n, s, h, hr => by
      classical
      have hex : ∃ i, (s i).2.2 = true := ⟨n, hr⟩
      have hi0 : (s (Nat.find hex)).2.2 = true := Nat.find_spec hex
      have hi0n : Nat.find hex ≤ n := Nat.find_min' hex hr
      have hi0pos : 0 < Nat.find hex := by
        rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
        · exfalso
          rw [h0, h.start] at hi0
          simp [empty] at hi0
        · exact h0
      obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
      rw [hm] at hi0 hi0n
      have hmf : (s m).2.2 ≠ true := Nat.find_min hex (by omega)
      have hmn : m ≤ n := by omega
      have hstep := h.step m (by omega)
      -- the step at `m` is the placement of the root
      have hkids : root l (s m).1 = true ∧ root r (s m).2.1 = true := by
        rcases hstep with h1 | ⟨-, -, h1⟩ | ⟨-, -, h1⟩ | ⟨-, -, h1, -⟩ | ⟨hl, hr', -, -, -⟩
        · rw [h1] at hi0; exact absurd hi0 hmf
        · rw [h1] at hi0; exact absurd hi0 hmf
        · rw [h1] at hi0; exact absurd hi0 hmf
        · exact absurd h1 hmf
        · exact ⟨hl, hr'⟩
      -- peaks of the two sides, restarted from any time at which the side is empty
      have HA : ∀ t, t ≤ m → size l (s t).1 = 0 →
          ∃ i, t ≤ i ∧ i ≤ m ∧ label l ≤ size l (s i).1 := by
        intro t ht hz
        have hrun := (run_left h t (by omega) hz).mono (show m - t ≤ n - t by omega)
        obtain ⟨j, hj, hlab⟩ := peak_lower l (m - t) _ hrun (by
          show root l (s (t + (m - t))).1 = true
          rw [Nat.add_sub_cancel' ht]; exact hkids.1)
        exact ⟨t + j, by omega, by omega, hlab⟩
      have HB : ∀ t, t ≤ m → size r (s t).2.1 = 0 →
          ∃ i, t ≤ i ∧ i ≤ m ∧ label r ≤ size r (s i).2.1 := by
        intro t ht hz
        have hrun := (run_right h t (by omega) hz).mono (show m - t ≤ n - t by omega)
        obtain ⟨j, hj, hlab⟩ := peak_lower r (m - t) _ hrun (by
          show root r (s (t + (m - t))).2.1 = true
          rw [Nat.add_sub_cancel' ht]; exact hkids.2)
        exact ⟨t + j, by omega, by omega, hlab⟩
      have hA0 : size l (s 0).1 = 0 := by rw [h.start]; exact size_empty l
      have hB0 : size r (s 0).2.1 = 0 := by rw [h.start]; exact size_empty r
      by_cases heq : label l = label r
      · have hlab : label (node l r) = label l + 1 := by simp [label, heq]
        obtain ⟨i, hi, hlt⟩ := combine_peaks m (label l) (label_pos l)
          (fun t => size l (s t).1) (fun t => size r (s t).2.1) hA0 hB0
          (fun t ht hz => HA t ht hz)
          (fun t ht hz => by
            obtain ⟨i, h1, h2, h3⟩ := HB t ht hz
            exact ⟨i, h1, h2, by omega⟩)
        refine ⟨i, by omega, ?_⟩
        have := size_node_ge l r (s i)
        simp only [size] at hlt ⊢
        omega
      · have hlab : label (node l r) = max (label l) (label r) := by simp [label, heq]
        obtain ⟨iA, -, hiA, hA⟩ := HA 0 (Nat.zero_le _) hA0
        obtain ⟨iB, -, hiB, hB⟩ := HB 0 (Nat.zero_le _) hB0
        have gA := size_node_ge l r (s iA)
        have gB := size_node_ge l r (s iB)
        rcases le_total (label l) (label r) with hle | hle
        · refine ⟨iB, by omega, ?_⟩
          rw [hlab, max_eq_right hle]; omega
        · refine ⟨iA, by omega, ?_⟩
          rw [hlab, max_eq_left hle]; omega

end BTree

namespace BTree

theorem root_single : ∀ T : BTree, root T (single T) = true
  | leaf => rfl
  | node _ _ => rfl

/-- Reachability by `Step`s, every configuration after the start satisfying `ok`. -/
def ReachB (T : BTree) (ok : Cfg T → Prop) (C D : Cfg T) : Prop :=
  Relation.ReflTransGen (fun x y => Step T x y ∧ ok y) C D

theorem reachB_left {l r : BTree} {ok : Cfg l → Prop} {ok' : Cfg (node l r) → Prop}
    (X : Cfg r) (y : Bool) (hok : ∀ E, ok E → ok' (E, X, y)) {C D : Cfg l}
    (h : ReachB l ok C D) : ReachB (node l r) ok' (C, X, y) (D, X, y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨Or.inr (Or.inl ⟨hbc.1, rfl, rfl⟩), hok _ hbc.2⟩

theorem reachB_right {l r : BTree} {ok : Cfg r → Prop} {ok' : Cfg (node l r) → Prop}
    (X : Cfg l) (y : Bool) (hok : ∀ E, ok E → ok' (X, E, y)) {C D : Cfg r}
    (h : ReachB r ok C D) : ReachB (node l r) ok' (X, C, y) (X, D, y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨Or.inr (Or.inr (Or.inl ⟨rfl, hbc.1, rfl⟩)), hok _ hbc.2⟩

theorem step_slide_left (l r : BTree) :
    Step (node l r) (single l, single r, false) (empty l, single r, true) := by
  right; right; right; right
  exact ⟨root_single l, root_single r, rfl, rfl, Or.inr (Or.inl ⟨(dropRoot_single l).symm, rfl⟩)⟩

theorem step_slide_right (l r : BTree) :
    Step (node l r) (single l, single r, false) (single l, empty r, true) := by
  right; right; right; right
  exact ⟨root_single l, root_single r, rfl, rfl, Or.inr (Or.inr ⟨rfl, (dropRoot_single r).symm⟩)⟩

theorem step_drop_right (l r : BTree) :
    Step (node l r) (empty l, single r, true) (empty l, empty r, true) := by
  right; right; left
  refine ⟨rfl, ?_, rfl⟩
  have := step_dropRoot r (single r) (root_single r)
  rwa [dropRoot_single] at this

theorem step_drop_left (l r : BTree) :
    Step (node l r) (single l, empty r, true) (empty l, empty r, true) := by
  right; left
  refine ⟨?_, rfl, rfl⟩
  have := step_dropRoot l (single l) (root_single l)
  rwa [dropRoot_single] at this

/-- Upper bound: the root of any tree can be pebbled, ending with only the root pebbled,
without ever holding more than `label T` pebbles. -/
theorem reach_single :
    ∀ T : BTree, ReachB T (fun c => size T c ≤ label T) (empty T) (single T)
  | leaf => Relation.ReflTransGen.single
      ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by simp [size, single, label]⟩
  | node l r => by
      have IHl := reach_single l
      have IHr := reach_single r
      have hl := label_pos l
      have hr := label_pos r
      by_cases hba : label r ≤ label l
      · have hk : label l ≤ label (node l r) ∧ label r + 1 ≤ label (node l r) ∧
            2 ≤ label (node l r) := by
          rw [show label (node l r) = (if label l = label r then label l + 1 else max (label l) (label r)) from rfl]
          split_ifs <;> omega
        have p1 := reachB_left (ok' := fun c => size (node l r) c ≤ label (node l r))
          (empty r) false (fun E hE => by simp [size, size_empty]; omega) IHl
        have p2 := reachB_right (ok' := fun c => size (node l r) c ≤ label (node l r))
          (single l) false (fun E hE => by simp [size, size_single]; omega) IHr
        have p3 := Relation.ReflTransGen.single (r := fun x y =>
            Step (node l r) x y ∧ size (node l r) y ≤ label (node l r))
          (a := (single l, single r, false)) (b := (empty l, single r, true))
          ⟨step_slide_left l r, by simp [size, size_empty, size_single]; omega⟩
        have p4 := Relation.ReflTransGen.single (r := fun x y =>
            Step (node l r) x y ∧ size (node l r) y ≤ label (node l r))
          (a := (empty l, single r, true)) (b := (empty l, empty r, true))
          ⟨step_drop_right l r, by simp [size, size_empty]; omega⟩
        exact (p1.trans (p2.trans (p3.trans p4)))
      · push Not at hba
        have hk : label r ≤ label (node l r) ∧ label l + 1 ≤ label (node l r) ∧
            2 ≤ label (node l r) := by
          rw [show label (node l r) = (if label l = label r then label l + 1 else max (label l) (label r)) from rfl]
          split_ifs <;> omega
        have p1 := reachB_right (ok' := fun c => size (node l r) c ≤ label (node l r))
          (empty l) false (fun E hE => by simp [size, size_empty]; omega) IHr
        have p2 := reachB_left (ok' := fun c => size (node l r) c ≤ label (node l r))
          (single r) false (fun E hE => by simp [size, size_single]; omega) IHl
        have p3 := Relation.ReflTransGen.single (r := fun x y =>
            Step (node l r) x y ∧ size (node l r) y ≤ label (node l r))
          (a := (single l, single r, false)) (b := (single l, empty r, true))
          ⟨step_slide_right l r, by simp [size, size_empty, size_single]; omega⟩
        have p4 := Relation.ReflTransGen.single (r := fun x y =>
            Step (node l r) x y ∧ size (node l r) y ≤ label (node l r))
          (a := (single l, empty r, true)) (b := (empty l, empty r, true))
          ⟨step_drop_left l r, by simp [size, size_empty]; omega⟩
        exact (p1.trans (p2.trans (p3.trans p4)))

theorem reachB_run {T : BTree} {ok : Cfg T → Prop} {D : Cfg T} (hok0 : ok (empty T))
    (h : ReachB T ok (empty T) D) :
    ∃ n s, IsRun T n s ∧ s n = D ∧ ∀ i, i ≤ n → ok (s i) := by
  induction h with
  | refl =>
    refine ⟨0, fun _ => empty T, ⟨rfl, fun i hi => absurd hi (by omega)⟩, rfl, fun i hi => ?_⟩
    exact hok0
  | @tail b c _ hbc ih =>
    obtain ⟨n, s, hrun, hsn, hs⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then s i else c, ⟨?_, ?_⟩, ?_, ?_⟩
    · simpa using hrun.start
    · intro i hi
      by_cases h1 : i < n
      · have h2 : i ≤ n := h1.le
        have h3 : i + 1 ≤ n := h1
        simp only [h2, h3, ite_true]
        exact hrun.step i h1
      · have : i = n := by omega
        subst this
        simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false]
        rw [hsn]; exact hbc.1
    · simp
    · intro i hi
      by_cases h1 : i ≤ n
      · simp only [h1, ite_true]; exact hs i h1
      · simp only [h1, ite_false]; exact hbc.2

/-- Sethi-Ullman / Ershov / Strahler theorem on binary trees, in the black pebble game with
sliding (recomputation allowed): the least `k` such that some run pebbles the root while
never holding more than `k` pebbles is exactly `label T`. -/
theorem pebble_number_eq_label (T : BTree) :
    (∃ n s, IsRun T n s ∧ root T (s n) = true ∧ ∀ i, i ≤ n → size T (s i) ≤ label T) ∧
    (∀ (k n : ℕ) (s : ℕ → Cfg T), IsRun T n s → root T (s n) = true →
      (∀ i, i ≤ n → size T (s i) ≤ k) → label T ≤ k) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨n, s, hrun, hsn, hs⟩ := reachB_run (T := T)
      (ok := fun c => size T c ≤ label T) (D := single T)
      (by simp [size_empty]) (reach_single T)
    exact ⟨n, s, hrun, by rw [hsn]; exact root_single T, hs⟩
  · intro k n s hrun hroot hk
    obtain ⟨i, hi, hlab⟩ := peak_lower T n s hrun hroot
    exact le_trans hlab (hk i hi)

end BTree

/-! ### Corollaries for complete trees and combs, and elementary accounting lemmas -/

namespace BTree

/-- Complete binary tree of height `h`: the least peak pebble count over all runs that
pebble the root is `h + 1` (attained, and no run does better). -/
theorem complete_tree_pebble_number (h : ℕ) :
    (∃ n s, IsRun (complete h) n s ∧ root (complete h) (s n) = true ∧
      ∀ i, i ≤ n → size (complete h) (s i) ≤ h + 1) ∧
    (∀ (k n : ℕ) (s : ℕ → Cfg (complete h)), IsRun (complete h) n s →
      root (complete h) (s n) = true → (∀ i, i ≤ n → size (complete h) (s i) ≤ k) →
      h + 1 ≤ k) := by
  have := pebble_number_eq_label (complete h)
  rw [label_complete] at this
  exact this

/-- Left comb with `k + 2` leaves needs exactly `2` pebbles. -/
theorem comb_pebble_number (k : ℕ) :
    (∃ n s, IsRun (comb (k + 1)) n s ∧ root (comb (k + 1)) (s n) = true ∧
      ∀ i, i ≤ n → size (comb (k + 1)) (s i) ≤ 2) ∧
    (∀ (j n : ℕ) (s : ℕ → Cfg (comb (k + 1))), IsRun (comb (k + 1)) n s →
      root (comb (k + 1)) (s n) = true →
      (∀ i, i ≤ n → size (comb (k + 1)) (s i) ≤ j) → 2 ≤ j) := by
  have := pebble_number_eq_label (comb (k + 1))
  rw [label_comb] at this
  exact this

end BTree

/-- Elementary lemma (live-buffer memory floor):
If a schedule holds all live values in a cut `S` simultaneously (`∑ i ∈ S, w i ≤ Mpeak`)
and each live value occupies at least `wmin` bytes, then `Mpeak ≥ |S| * wmin`. -/
theorem cut_live_mem_floor {ι : Type*} (S : Finset ι) (w : ι → ℝ) (wmin Mpeak : ℝ)
    (hw : ∀ i ∈ S, wmin ≤ w i) (hpeak : ∑ i ∈ S, w i ≤ Mpeak) :
    (S.card : ℝ) * wmin ≤ Mpeak := by
  have hsum : ∑ _i ∈ S, wmin ≤ ∑ i ∈ S, w i := Finset.sum_le_sum hw
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  exact le_trans hsum hpeak

/-- Elementary lemma (splicing at a cut): sequential composition is associative (`(h ∘ g) ∘ f = h ∘ (g ∘ f)`), replacing
a middle segment `g` with any `g'` agreeing on the cut digest `f x` preserves
exact end-to-end output `h (g' (f x)) = h (g (f x))`, and real-valued execution
costs add associatively (real-number associativity). -/
theorem splice_congruence {α β γ δ : Type*}
    (f : α → β) (g g' : β → γ) (h : γ → δ) (x : α)
    (c1 c2 c3 : ℝ) (hcut : g' (f x) = g (f x)) :
    ((h ∘ g) ∘ f) x = (h ∘ (g ∘ f)) x ∧
    h (g' (f x)) = h (g (f x)) ∧
    (c1 + c2) + c3 = c1 + (c2 + c3) := by
  exact ⟨rfl, congrArg h hcut, by ring⟩

/-- Elementary lemma (AM-GM for the two-level checkpoint cost model): for `T > 0` and
`M > 0` the cost `M + T / M` (checkpoint memory plus recomputed steps) satisfies
`2 √T ≤ M + T / M`, with equality at `M = √T` and strict inequality for every `M ≠ √T`.
This is the square-root checkpointing model, not Griewank's binomial reversal schedule
(which is not formalized here). -/
theorem checkpoint_cost_amgm (T M : ℝ) (hT : 0 < T) (hM : 0 < M) :
    (2 * Real.sqrt T ≤ M + T / M) ∧
    (Real.sqrt T + T / Real.sqrt T = 2 * Real.sqrt T) ∧
    (M ≠ Real.sqrt T → 2 * Real.sqrt T < M + T / M) := by
  have hs_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hs_sq : Real.sqrt T ^ 2 = T := Real.sq_sqrt (le_of_lt hT)
  have hid : M + T / M - 2 * Real.sqrt T = (M - Real.sqrt T) ^ 2 / M := by
    field_simp [ne_of_gt hM]
    nlinarith [hs_sq]
  have hle : 2 * Real.sqrt T ≤ M + T / M := by
    have hnn : 0 ≤ (M - Real.sqrt T) ^ 2 / M := div_nonneg (sq_nonneg _) (le_of_lt hM)
    linarith
  have hatt : Real.sqrt T + T / Real.sqrt T = 2 * Real.sqrt T := by
    field_simp [ne_of_gt hs_pos]
    nlinarith [hs_sq]
  have hstrict : M ≠ Real.sqrt T → 2 * Real.sqrt T < M + T / M := by
    intro hne
    have hpos : 0 < (M - Real.sqrt T) ^ 2 / M :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hM
    linarith
  exact ⟨hle, hatt, hstrict⟩

/-- Elementary lemma (slot counting):
Starting with `L0` live tape slots and performing `nAlloc` allocations, `nCopy`
copies, and `nDisc` discards yields net occupancy `L0 + nAlloc + nCopy - nDisc`,
which stays at or below `L0` iff `nAlloc + nCopy ≤ nDisc`. -/
theorem copy_discard_slots (L0 nAlloc nCopy nDisc : ℤ) :
    (L0 + nAlloc + nCopy - nDisc ≤ L0 ↔ nAlloc + nCopy ≤ nDisc) ∧
    (nCopy = 0 → L0 + nAlloc + nCopy - nDisc = L0 + nAlloc - nDisc) := by
  refine ⟨by omega, ?_⟩
  intro hc
  omega

end Formal.Geometry.TapePebble
