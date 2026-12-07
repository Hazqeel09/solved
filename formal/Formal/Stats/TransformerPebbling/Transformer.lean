import Formal.Stats.TransformerPebbling.Restrict

/-!
# The stacked transformer DAG `T(L, H)` and the lower bounds of Result 4

Vertex naming. `inp n` is `x_n` (`x_0` is the input; the manuscript's block `b` is the block
with index `b - 1` here, reading `inp (b-1)` and producing `inp b`). In block `b`: `ln b` is
`h = LN(x)`, `qq b j, kk b j, vv b j, aa b j` are `q_j, k_j, v_j, a_j` (heads `j < H`), `oo b`
is `o`, `yy b` is `y = x + o`, `hh b, uu b, gg b, dd b` is the path `h2 > u > g > d`.
The predecessor map `tpred H` does not depend on `L`; `T(L, H)` is the vertex set
`InV L H` with sink `inp L`.
-/

namespace Formal.Stats.TransformerPebbling


/-- Vertices of all stacked transformer DAGs. -/
inductive TV : Type
  | inp (n : ℕ)
  | ln (b : ℕ)
  | qq (b j : ℕ)
  | kk (b j : ℕ)
  | vv (b j : ℕ)
  | aa (b j : ℕ)
  | oo (b : ℕ)
  | yy (b : ℕ)
  | hh (b : ℕ)
  | uu (b : ℕ)
  | gg (b : ℕ)
  | dd (b : ℕ)
  deriving DecidableEq

open TV

/-- Immediate predecessors in the stacked transformer DAG with `H` heads. -/
def tpred (H : ℕ) : TV → Finset TV
  | inp 0 => ∅
  | inp (n + 1) => {yy n, dd n}
  | ln b => {inp b}
  | qq b _ => {ln b}
  | kk b _ => {ln b}
  | vv b _ => {ln b}
  | aa b j => {qq b j, kk b j, vv b j}
  | oo b => (Finset.range H).image (aa b)
  | yy b => {inp b, oo b}
  | hh b => {yy b}
  | uu b => {hh b}
  | gg b => {uu b}
  | dd b => {gg b}

/-- Vertex membership in `T(L, H)`. -/
def InV (L H : ℕ) : TV → Prop
  | inp n => n ≤ L
  | ln b => b < L
  | qq b j => b < L ∧ j < H
  | kk b j => b < L ∧ j < H
  | vv b j => b < L ∧ j < H
  | aa b j => b < L ∧ j < H
  | oo b => b < L
  | yy b => b < L
  | hh b => b < L
  | uu b => b < L
  | gg b => b < L
  | dd b => b < L

/-- The stacked transformer DAG `T(L, H)` (`|T(L,H)| = 1 + L (4H + 8)`), sink `x_L`. -/
def transformerDag (L H : ℕ) : Dag TV := ⟨{v | InV L H v}, tpred H, inp L⟩

open Dag

theorem tv_verts {L H : ℕ} {v : TV} : v ∈ (transformerDag L H).verts ↔ InV L H v := Iff.rfl
theorem tv_pred {L H : ℕ} {v : TV} : (transformerDag L H).pred v = tpred H v := rfl

theorem transformer_restr (L L' H : ℕ) :
    IsRestr (transformerDag L H) (transformerDag L' H) {v | InV L' H v} := by
  refine ⟨rfl, fun w _ => Finset.Subset.refl _, ?_, fun w _ u hu => Or.inl hu⟩
  intro w hw u hu
  change InV L' H w at hw
  change u ∈ tpred H w at hu
  show InV L' H u
  cases w with
  | inp n =>
    cases n with
    | zero => simp [tpred] at hu
    | succ n =>
      simp only [tpred, Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [InV] at hw
      rcases hu with rfl | rfl <;> simp only [InV] <;> omega
  | ln b => simp only [tpred, Finset.mem_singleton] at hu; subst hu; simp only [InV] at hw ⊢; omega
  | qq b j => simp only [tpred, Finset.mem_singleton] at hu; subst hu; simp only [InV] at hw ⊢; omega
  | kk b j => simp only [tpred, Finset.mem_singleton] at hu; subst hu; simp only [InV] at hw ⊢; omega
  | vv b j => simp only [tpred, Finset.mem_singleton] at hu; subst hu; simp only [InV] at hw ⊢; omega
  | aa b j =>
    simp only [tpred, Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [InV] at hw
    rcases hu with rfl | rfl | rfl <;> simp only [InV] <;> omega
  | oo b =>
    simp only [tpred, Finset.mem_image, Finset.mem_range] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    simp only [InV] at hw ⊢; omega
  | yy b =>
    simp only [tpred, Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [InV] at hw
    rcases hu with rfl | rfl <;> simp only [InV] <;> omega
  | hh b => simp only [tpred, Finset.mem_singleton] at hu; subst hu; simp only [InV] at hw ⊢; omega
  | uu b => simp only [tpred, Finset.mem_singleton] at hu; subst hu; simp only [InV] at hw ⊢; omega
  | gg b => simp only [tpred, Finset.mem_singleton] at hu; subst hu; simp only [InV] at hw ⊢; omega
  | dd b => simp only [tpred, Finset.mem_singleton] at hu; subst hu; simp only [InV] at hw ⊢; omega

/-- The last time a predicate becomes true and stays true. -/
theorem last_put (p : ℕ → Prop) {t0 t1 : ℕ} (h0 : ¬ p t0) (h1 : p t1) (hlt : t0 < t1) :
    ∃ u, t0 ≤ u ∧ u < t1 ∧ ¬ p u ∧ p (u + 1) ∧ ∀ t, u + 1 ≤ t → t ≤ t1 → p t := by
  induction t1, hlt using Nat.le_induction with
  | base =>
    exact ⟨t0, le_rfl, by omega, h0, h1, fun t h1' h2' => by
      have : t = t0 + 1 := by omega
      subst this; exact h1⟩
  | succ t1 hlt ih =>
    by_cases hp : p t1
    · obtain ⟨u, hu0, hu1, hu2, hu3, hu4⟩ := ih hp
      refine ⟨u, hu0, by omega, hu2, hu3, fun t ht1 ht2 => ?_⟩
      by_cases h : t ≤ t1
      · exact hu4 t ht1 h
      · have : t = t1 + 1 := by omega
        subst this; exact h1
    · refine ⟨t1, by omega, by omega, hp, h1, fun t ht1 ht2 => ?_⟩
      have : t = t1 + 1 := by omega
      subst this; exact h1

/-- The `H + 2` vertices `S = {q, k, v of head j} ∪ {a_i : i ≠ j}` of block `b`. -/
def headSet (H b j : ℕ) : Finset TV :=
  insert (qq b j) (insert (kk b j) (insert (vv b j) (((Finset.range H).erase j).image (aa b))))

theorem aa_inj (b : ℕ) : Function.Injective (aa b) := by
  intro i j h; simpa using h

theorem card_headSet {H b j : ℕ} (hj : j < H) : (headSet H b j).card = H + 2 := by
  have h1 : (((Finset.range H).erase j).image (aa b)).card = H - 1 := by
    rw [Finset.card_image_of_injective _ (aa_inj b), Finset.card_erase_of_mem (by simpa using hj)]
    simp
  unfold headSet
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, h1]
  · omega
  · simp
  · simp
  · simp

/-- Head lemma of the manuscript (indices: move `t` turns `f t` into `f (t+1)`). -/
theorem head_lemma {L H : ℕ} (hH : 1 ≤ H) {sl : Bool} {keep : Finset TV} {f : ℕ → Finset TV}
    {Tm : ℕ} (hf0 : f 0 = ∅)
    (hst : ∀ t < Tm, Step (transformerDag L H) sl keep (f t) (f (t + 1)))
    {b T : ℕ} (hT : T < Tm) (hy0 : yy b ∉ f T) (hy1 : yy b ∈ f (T + 1)) :
    ∃ V j, j < H ∧ V < T ∧ headSet H b j ⊆ f V ∧ aa b j ∉ f V ∧ aa b j ∈ f (V + 1) ∧
      ∃ _ : inp b ∈ f T, ∀ t, V + 1 ≤ t → t ≤ T → (aa b j ∈ f t ∨ oo b ∈ f t) := by
  obtain ⟨_, hpT, _⟩ := (hst T hT).put hy0 hy1
  have hx : inp b ∈ f T := hpT (by simp [transformerDag, tpred])
  have ho : oo b ∈ f T := hpT (by simp [transformerDag, tpred])
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · subst h; rw [hf0] at ho; simp at ho
    · exact h
  obtain ⟨U, -, hUT, hU0, hU1, hU2⟩ := last_put (fun t => oo b ∈ f t)
    (by simp [hf0]) ho hT0
  have hUm : U < Tm := by omega
  obtain ⟨_, hpU, _⟩ := (hst U hUm).put hU0 hU1
  have haU : ∀ j < H, aa b j ∈ f U := fun j hj =>
    hpU (show aa b j ∈ (transformerDag L H).pred (oo b) from Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  have hU0' : 0 < U := by
    rcases Nat.eq_zero_or_pos U with h | h
    · subst h; have := haU 0 hH; rw [hf0] at this; simp at this
    · exact h
  have hV : ∀ j ∈ Finset.range H, ∃ V, V < U ∧ aa b j ∉ f V ∧ aa b j ∈ f (V + 1) ∧
      ∀ t, V + 1 ≤ t → t ≤ U → aa b j ∈ f t := by
    intro j hj
    obtain ⟨V, -, h1, h2, h3, h4⟩ := last_put (fun t => aa b j ∈ f t) (by simp [hf0])
      (haU j (by simpa using hj)) hU0'
    exact ⟨V, h1, h2, h3, h4⟩
  choose Vf hVf using hV
  obtain ⟨js, hjs, hmax⟩ := Finset.exists_max_image (Finset.range H)
    (fun j => if h : j ∈ Finset.range H then Vf j h else 0)
    ⟨0, Finset.mem_range.mpr hH⟩
  have hjsH : js < H := by simpa using hjs
  set V := Vf js hjs with hVdef
  obtain ⟨hV1, hV2, hV3, hV4⟩ := hVf js hjs
  have hVm : V < Tm := by omega
  obtain ⟨_, hpV, _⟩ := (hst V hVm).put hV2 hV3
  refine ⟨V, js, hjsH, by omega, ?_, hV2, hV3, ?_, ?_⟩
  · intro x hx
    unfold headSet at hx
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_range] at hx
    rcases hx with rfl | rfl | rfl | ⟨j, ⟨hjne, hj⟩, rfl⟩
    · exact hpV (by simp [transformerDag, tpred])
    · exact hpV (by simp [transformerDag, tpred])
    · exact hpV (by simp [transformerDag, tpred])
    · obtain ⟨W1, W2, W3, W4⟩ := hVf j (by simpa using hj)
      have hle := hmax j (by simpa using hj)
      simp only [show j ∈ Finset.range H by simpa using hj, hjs, ↓reduceDIte] at hle
      have hne : Vf j (by simpa using hj) ≠ V := by
        intro heq
        have := (hst V hVm).new_unique (x := aa b j) (y := aa b js) (by rw [← heq]; exact W2)
          (by rw [← heq]; exact W3) hV2 hV3
        exact hjne (aa_inj b this)
      exact W4 V (by omega) (by omega)
  · exact hx
  · intro t h1 h2
    by_cases htU : t ≤ U
    · exact Or.inl (hV4 t h1 htU)
    · exact Or.inr (hU2 t (by omega) h2)

/-- If `inp (b + d + 1)` is pebbled at the end of a run from `∅`, then `yy b` was pebbled at some
configuration of the run. -/
theorem ever_yy {L H : ℕ} {sl : Bool} {keep : Finset TV} {P : Finset TV → Prop} :
    ∀ (d b : ℕ) (D : Finset TV), Reach (transformerDag L H) sl keep P ∅ D →
      inp (b + d + 1) ∈ D → ∃ E, yy b ∈ E ∧ Reach (transformerDag L H) sl keep P ∅ E := by
  intro d
  induction d with
  | zero =>
    intro b D h hD
    exact h.ever_pred hD (Finset.notMem_empty _)
      (show yy b ∈ tpred H (inp (b + 0 + 1)) by simp [tpred])
  | succ d ih =>
    intro b D h hD
    obtain ⟨E, hE, hr⟩ := h.ever_pred hD (Finset.notMem_empty _)
      (show yy (b + d + 1) ∈ tpred H (inp ((b + d + 1) + 1)) by simp [tpred])
    obtain ⟨E', hE', hr'⟩ := hr.ever_pred hE (Finset.notMem_empty _)
      (show inp (b + d + 1) ∈ tpred H (yy (b + d + 1)) by simp [tpred])
    exact ih b E' hr' hE'

/-- Extraction of the head lemma from a `Reach`. -/
theorem exists_head {L H : ℕ} (hH : 1 ≤ H) {sl : Bool} {keep : Finset TV}
    {P : Finset TV → Prop} {D : Finset TV}
    (h : Reach (transformerDag L H) sl keep P ∅ D) {b d : ℕ} (hD : inp (b + d + 1) ∈ D) :
    ∃ (f : ℕ → Finset TV) (Tm T V j : ℕ), f 0 = ∅ ∧
      (∀ t < Tm, Step (transformerDag L H) sl keep (f t) (f (t + 1))) ∧
      (∀ t ≤ Tm, P (f t)) ∧ T < Tm ∧ yy b ∉ f T ∧ yy b ∈ f (T + 1) ∧ j < H ∧ V < T ∧
      headSet H b j ⊆ f V ∧ aa b j ∉ f V ∧ aa b j ∈ f (V + 1) ∧ inp b ∈ f T ∧
      (∀ t, V + 1 ≤ t → t ≤ T → (aa b j ∈ f t ∨ oo b ∈ f t)) := by
  obtain ⟨E, hE, hr⟩ := ever_yy d b D h hD
  obtain ⟨f, Tm, h0, hT, hst, hP⟩ := hr.toRun
  have hpos : 0 < Tm := by
    rcases Nat.eq_zero_or_pos Tm with h' | h'
    · subst h'; have : E = ∅ := hT.symm.trans h0; rw [this] at hE; simp at hE
    · exact h'
  rw [← hT] at hE
  obtain ⟨T, -, hTlt, hT0, hT1, -⟩ := last_put (fun t => yy b ∈ f t) (by simp [h0]) hE hpos
  obtain ⟨V, j, hj, hVT, hS, ha0, ha1, hx, hc⟩ := head_lemma hH h0 hst hTlt hT0 hT1
  exact ⟨f, Tm, T, V, j, h0, hst, hP, hTlt, hT0, hT1, hj, hVT, hS, ha0, ha1, hx, hc⟩

/-- Lower bound for `T(L, H)`, `L ≥ 1`: `p_s ≥ H + 2` and `p ≥ H + 3` (for any run from `∅`
that pebbles the sink). -/
theorem lb_one {L H : ℕ} (hH : 1 ≤ H) (hL : 1 ≤ L) {sl : Bool} {k : ℕ} {D : Finset TV}
    (h : Reach (transformerDag L H) sl ∅ (fun C => C.card ≤ k) ∅ D) (hD : inp L ∈ D) :
    H + 2 ≤ k ∧ (sl = false → H + 3 ≤ k) := by
  obtain ⟨f, Tm, T, V, j, h0, hst, hP, hTm, hy0, hy1, hj, hVT, hS, ha0, ha1, hx, hc⟩ :=
    exists_head hH h (b := 0) (d := L - 1) (by rw [show 0 + (L - 1) + 1 = L by omega]; exact hD)
  have hVm : V < Tm := by omega
  have hc1 : (headSet H 0 j).card ≤ (f V).card := Finset.card_le_card hS
  rw [card_headSet hj] at hc1
  have hk1 : (f V).card ≤ k := hP V (by omega)
  refine ⟨by omega, fun hsl => ?_⟩
  obtain ⟨-, -, hput⟩ := (hst V hVm).put ha0 ha1
  rcases hput with e | ⟨hs, _⟩
  · have hk2 := hP (V + 1) (by omega)
    rw [e, Finset.card_insert_of_notMem ha0] at hk2
    omega
  · simp [hsl] at hs

open Classical in
/-- Lower bound for `T(L, H)`, `L ≥ 2`: `p_s ≥ H + 3` and `p ≥ H + 4`. -/
theorem lb_two {L H : ℕ} (hH : 1 ≤ H) (hL : 2 ≤ L) {sl : Bool} {k : ℕ} {D : Finset TV}
    (h : Reach (transformerDag L H) sl ∅ (fun C => C.card ≤ k) ∅ D) (hD : inp L ∈ D) :
    H + 3 ≤ k ∧ (sl = false → H + 4 ≤ k) := by
  obtain ⟨f, Tm, T, V, j, h0, hst, hP, hTm, hy0, hy1, hj, hVT, hS, ha0, ha1, hx, hc⟩ :=
    exists_head hH h (b := 1) (d := L - 2) (by rw [show 1 + (L - 2) + 1 = L by omega]; exact hD)
  have hVm : V < Tm := by omega
  have hcS : (headSet H 1 j).card ≤ (f V).card := Finset.card_le_card hS
  rw [card_headSet hj] at hcS
  have hk1 : (f V).card ≤ k := hP V (by omega)
  have hk2 : (f (V + 1)).card ≤ k := hP (V + 1) (by omega)
  obtain ⟨-, hpV, hput⟩ := (hst V hVm).put ha0 ha1
  -- core: if the move at `V` leaves only block-1 vertices, we get a smaller run of `T(1,H)`
  have core : f (V + 1) ⊆ insert (aa 1 j) (headSet H 1 j) →
      H + 2 + 1 ≤ k ∧ (sl = false → H + 3 + 1 ≤ k) := by
    intro hsub
    have hnotA : ∀ z ∈ insert (aa 1 j) (headSet H 1 j), z ∉ {v | InV 1 H v} := by
      intro z hz
      simp only [headSet, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
        Finset.mem_range] at hz
      rcases hz with rfl | rfl | rfl | rfl | ⟨i, _, rfl⟩ <;> simp [InV]
    have hVA : rs {v | InV 1 H v} (f (V + 1)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx'
      exact hnotA x (hsub hx')
    have hx1 : inp 1 ∈ f T := hx
    have hnot1 : inp 1 ∉ f (V + 1) := fun hin =>
      hnotA _ (hsub hin) (show InV 1 H (inp 1) by simp [InV])
    have hVT' : V + 1 < T := by
      rcases Nat.lt_or_ge (V + 1) T with h' | h'
      · exact h'
      · have : V + 1 = T := by omega
        rw [this] at hnot1; exact absurd hx1 hnot1
    obtain ⟨Wm, hW0, hWT, -, hW1, -⟩ := last_put (fun t => inp 1 ∈ f t) hnot1 hx1 hVT'
    have hreach := run_reach (G := transformerDag L H) (sl := sl) (keep := ∅) (f := f) (s := V + 1)
      (P := fun E => ∃ t, V + 1 ≤ t ∧ t ≤ Wm + 1 ∧ E = f t) (Wm + 1) (by omega)
      (fun t h1 h2 => hst t (by omega)) (fun t h1 h2 => ⟨t, h1, h2, rfl⟩)
    have hres := Reach.restrict (transformer_restr L 1 H) hreach
      (P' := fun E : Finset TV => E.card ≤ k - 1) (by
        rintro E ⟨t, ht1, ht2, rfl⟩
        have hkt : (f t).card ≤ k := hP t (by omega)
        obtain ⟨z, hz, hzA⟩ : ∃ z ∈ f t, z ∉ {v | InV 1 H v} := by
          rcases hc t ht1 (by omega) with hz | hz
          · exact ⟨_, hz, by simp [InV]⟩
          · exact ⟨_, hz, by simp [InV]⟩
        have : (rs {v | InV 1 H v} (f t)).card < (f t).card :=
          Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub' => hzA (mem_rs.mp (hsub' hz)).2⟩
        show _ ≤ k - 1
        omega)
    rw [hVA] at hres
    have hD1 : inp 1 ∈ rs {v | InV 1 H v} (f (Wm + 1)) :=
      mem_rs.mpr ⟨hW1, show InV 1 H (inp 1) by simp [InV]⟩
    have := lb_one (L := 1) hH le_rfl (sl := sl) (k := k - 1) hres hD1
    exact ⟨by omega, fun hsl => by have := this.2 hsl; omega⟩
  -- the subset claim, under the hypothesis that the peak is small
  have hsubl : (k ≤ H + 2 ∨ (sl = false ∧ k ≤ H + 3)) →
      f (V + 1) ⊆ insert (aa 1 j) (headSet H 1 j) := by
    intro hkk
    rcases hput with e | ⟨hs, u, hu, hku, e⟩
    · rw [e, Finset.card_insert_of_notMem ha0] at hk2
      have hfV : headSet H 1 j = f V := Finset.eq_of_subset_of_card_le hS (by
        rw [card_headSet hj]
        rcases hkk with hkk | ⟨_, hkk⟩ <;> omega)
      rw [e, ← hfV]
    · have hkk' : k ≤ H + 2 := by
        rcases hkk with hkk | ⟨hf, _⟩
        · exact hkk
        · simp [hs] at hf
      have hfV : headSet H 1 j = f V := Finset.eq_of_subset_of_card_le hS (by rw [card_headSet hj]; omega)
      rw [e, ← hfV]
      exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)
  have hbase : H + 2 ≤ k ∧ (sl = false → H + 3 ≤ k) := by
    refine ⟨by omega, fun hsl => ?_⟩
    rcases hput with e | ⟨hs, _⟩
    · rw [e, Finset.card_insert_of_notMem ha0] at hk2
      omega
    · simp [hsl] at hs
  refine ⟨?_, fun hsl => ?_⟩
  · by_contra hcon
    have := core (hsubl (Or.inl (by omega)))
    omega
  · by_contra hcon
    have := (core (hsubl (Or.inr ⟨hsl, by omega⟩))).2 hsl
    omega

end Formal.Stats.TransformerPebbling
