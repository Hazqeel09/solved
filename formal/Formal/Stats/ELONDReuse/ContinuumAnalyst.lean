import Formal.Stats.ELONDReuse.ContinuumBellman
import Formal.Stats.ELONDReuse.ContinuumMeas

/-!
# Explicit analysts attain the grid values, on any space with an equal-mass partition

* `gg_attained`: for real levels and free integer caps, the grid Bellman value `GG` is attained by an
  explicit analyst on `N` equally likely outcomes (the construction of
  `ELONDReuse.worst_case_attained` for real levels and arbitrary caps).
* `exists_analyst_of_partition`: on any probability space with a measurable map `π : Ω → Fin N`
  whose fibres have mass `1/N`, the same analyst composed with `π` has FDR exactly `GG / (L N)`.
-/

namespace Formal.Stats.ELONDReuse.Continuum

open Finset MeasureTheory

lemma GG_zero_card (cn ca : ℕ → ℕ → ℕ) (L : ℕ) : ∀ m t r v, GG cn ca L m t r v 0 = 0 := by
  intro m
  induction m with
  | zero => intro t r v; simp [GG]
  | succ m ih => intro t r v; simp [GG, ih]

lemma GG_choice (cn ca : ℕ → ℕ → ℕ) (L m t r v c : ℕ) :
    ∃ (isNull : Bool) (k : ℕ), k ≤ c ∧ k ≤ (if isNull then cn t r else ca t r) ∧
      GG cn ca L (m + 1) t r v c =
        GG cn ca L m (t + 1) (r + 1) (v + if isNull then 1 else 0) k +
          GG cn ca L m (t + 1) r v (c - k) := by
  simp only [GG]
  rcases le_total ((range (min c (cn t r) + 1)).sup
          (fun k => GG cn ca L m (t + 1) (r + 1) (v + 1) k + GG cn ca L m (t + 1) r v (c - k)))
      ((range (min c (ca t r) + 1)).sup
          (fun k => GG cn ca L m (t + 1) (r + 1) v k + GG cn ca L m (t + 1) r v (c - k))) with h | h
  · obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup (range (min c (ca t r) + 1))
      ⟨0, by simp⟩ (fun k => GG cn ca L m (t + 1) (r + 1) v k + GG cn ca L m (t + 1) r v (c - k))
    have hk' := Finset.mem_range.mp hk
    refine ⟨false, k, by omega, by simp only [Bool.false_eq_true, ite_false]; omega, ?_⟩
    simp only [Bool.false_eq_true, ite_false, add_zero]
    rw [max_eq_right h, hkeq]
  · obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup (range (min c (cn t r) + 1))
      ⟨0, by simp⟩ (fun k => GG cn ca L m (t + 1) (r + 1) (v + 1) k + GG cn ca L m (t + 1) r v (c - k))
    have hk' := Finset.mem_range.mp hk
    refine ⟨true, k, by omega, by simp only [ite_true]; omega, ?_⟩
    simp only [ite_true]
    rw [max_eq_left h, hkeq]

/-- The grid value is attained by an explicit analyst on `N` equally likely outcomes. -/
theorem gg_attained (N K L : ℕ) (α : ℝ) (γ : ℕ → ℝ) (cn ca : ℕ → ℕ → ℕ)
    (hL : ∀ i, 1 ≤ i → i ≤ K → i ∣ L) (hlev : ∀ t r, 0 < lev α r (γ (t + 1)))
    (hcn : ∀ t r, (cn t r : ℝ) ≤ lev α r (γ (t + 1)) * N) :
    ∀ (m t r v : ℕ), r + m ≤ K → ∀ S : Finset (Fin N),
      ∃ (e : List Bool → Fin N → ℝ) (nl : List Bool → Bool), (∀ u ω, 0 ≤ e u ω) ∧
        (∀ u, nl u = true → ∑ ω, e u ω ≤ N) ∧
        (L : ℝ) * ∑ ω ∈ S,
            pay (r + commits (runFrom (fun _ => true) (cmt α γ t r e ω) nl m [] v).1)
              (runFrom (fun _ => true) (cmt α γ t r e ω) nl m [] v).2 =
          (GG cn ca L m t r v S.card : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro t r v hrm S
    refine ⟨fun _ _ => 0, fun _ => false, fun _ _ => le_rfl, by simp, ?_⟩
    have hdvd : max r 1 ∣ L := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp
      · rw [max_eq_left h]; exact hL r h (by omega)
    have hmax : (0 : ℝ) < max (r : ℝ) 1 := lt_max_of_lt_right one_pos
    simp only [runFrom, commits_nil, add_zero, pay, GG]
    rw [Finset.sum_const, nsmul_eq_mul]
    push_cast [Nat.cast_div hdvd (by positivity : ((max r 1 : ℕ) : ℝ) ≠ 0)]
    ring
  | succ m ih =>
    intro t r v hrm S
    obtain ⟨isNull, k, hkS, hkcap, hGG⟩ := GG_choice cn ca L m t r v S.card
    obtain ⟨A, hAS, hAk⟩ := Finset.exists_subset_card_eq (s := S) hkS
    set a : ℝ := lev α r (γ (t + 1)) with ha
    have hapos : 0 < a := hlev t r
    let e0 : Fin N → ℝ := fun ω =>
      if ω ∈ A then (if isNull then (N : ℝ) / k else 1 / a) else 0
    have hApos : ∀ ω ∈ A, 1 ≤ k ∧ (isNull = true → (k : ℝ) ≤ a * N) := by
      intro ω hω
      have hk1 : 1 ≤ k := by
        rw [← hAk]; exact Finset.card_pos.mpr ⟨ω, hω⟩
      refine ⟨hk1, fun hn => ?_⟩
      simp only [hn, ite_true] at hkcap
      have := hcn t r
      have h2 : (k : ℝ) ≤ cn t r := by exact_mod_cast hkcap
      linarith
    have he0 : ∀ ω, 0 ≤ e0 ω := by
      intro ω
      simp only [e0]
      split_ifs with h1 h2
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact div_nonneg zero_le_one hapos.le
      · exact le_rfl
    have hsum0 : isNull = true → ∑ ω, e0 ω ≤ N := by
      intro hnull
      by_cases hAe : A = ∅
      · simp [e0, hAe]
      · obtain ⟨ω0, hω0⟩ := Finset.nonempty_iff_ne_empty.mpr hAe
        have hk1 := (hApos ω0 hω0).1
        have : ∑ ω, e0 ω = N := by
          simp only [e0, hnull, ite_true]
          rw [← Finset.sum_filter_add_sum_filter_not univ (fun ω => ω ∈ A)]
          simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [Finset.sum_congr rfl (fun ω hω => if_pos hω), Finset.sum_const, hAk]
          rw [Finset.sum_congr rfl (fun ω hω => if_neg (Finset.mem_filter.mp hω).2)]
          simp only [Finset.sum_const_zero, add_zero, nsmul_eq_mul]
          have : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          field_simp
        exact this.le
    have hc0 : ∀ ω, commitB a (e0 ω) = true ↔ ω ∈ A := by
      intro ω
      constructor
      · intro h
        by_contra hω
        have h2 := (commitB_spec h).2
        have h0 : e0 ω = 0 := by simp [e0, hω]
        rw [h0, mul_zero] at h2
        exact absurd h2 (by norm_num)
      · intro hω
        obtain ⟨hk1, hnull⟩ := hApos ω hω
        simp only [e0, hω, ite_true]
        unfold commitB
        apply decide_eq_true
        refine ⟨hapos, ?_⟩
        by_cases hn : isNull = true
        · simp only [hn, ite_true]
          have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
          rw [div_le_div_iff₀ hapos hk']
          have := hnull hn
          linarith
        · simp only [hn, Bool.false_eq_true, ite_false]
          exact le_rfl
    obtain ⟨e1, nl1, he1, hn1, heq1⟩ :=
      ih (t + 1) (r + 1) (v + if isNull then 1 else 0) (by omega) A
    obtain ⟨e2, nl2, he2, hn2, heq2⟩ := ih (t + 1) r v (by omega) (S \ A)
    have hBcard : (S \ A).card = S.card - k := by
      rw [Finset.card_sdiff_of_subset hAS, hAk]
    refine ⟨glueG e0 e1 e2, glueG isNull nl1 nl2, ?_, ?_, ?_⟩
    · intro u ω
      rcases List.eq_nil_or_concat' u with rfl | ⟨w, b, rfl⟩
      · exact he0 ω
      · rw [glueG_snoc]; split_ifs
        · exact he1 w ω
        · exact he2 w ω
    · intro u hu
      rcases List.eq_nil_or_concat' u with rfl | ⟨w, b, rfl⟩
      · rw [glueG_nil] at hu; simpa [glueG_nil] using hsum0 hu
      · rw [glueG_snoc] at hu ⊢
        cases b
        · simp only [Bool.false_eq_true, ite_false] at hu ⊢
          exact hn2 w hu
        · simp only [ite_true] at hu ⊢
          exact hn1 w hu
    · have hroot : ∀ ω, cmt α γ t r (glueG e0 e1 e2) ω [] = true ↔ ω ∈ A := by
        intro ω
        have : cmt α γ t r (glueG e0 e1 e2) ω [] = commitB a (e0 ω) := by
          simp only [cmt, commits_nil, add_zero, List.length_nil, glueG_nil, ha]
        rw [this]; exact hc0 ω
      have hA : ∀ ω ∈ A,
          pay (r + commits (runFrom (fun _ => true) (cmt α γ t r (glueG e0 e1 e2) ω)
            (glueG isNull nl1 nl2) (m + 1) [] v).1)
            (runFrom (fun _ => true) (cmt α γ t r (glueG e0 e1 e2) ω)
            (glueG isNull nl1 nl2) (m + 1) [] v).2 =
          pay (r + 1 + commits (runFrom (fun _ => true) (cmt α γ (t + 1) (r + 1) e1 ω) nl1
              m [] (v + if isNull = true then 1 else 0)).1)
            (runFrom (fun _ => true) (cmt α γ (t + 1) (r + 1) e1 ω) nl1 m []
              (v + if isNull = true then 1 else 0)).2 := by
        intro ω hω
        rw [pay_run_succ, (hroot ω).mpr hω]
        have h1 : (fun x => glueG e0 e1 e2 (x ++ [true])) = e1 := by
          funext x; simp [glueG_snoc]
        have h2 : (fun x => glueG isNull nl1 nl2 (x ++ [true])) = nl1 := by
          funext x; simp [glueG_snoc]
        simp only [tailRun, h1, h2, glueG_nil, ite_true, Bool.true_and]
      have hB : ∀ ω ∈ S \ A,
          pay (r + commits (runFrom (fun _ => true) (cmt α γ t r (glueG e0 e1 e2) ω)
            (glueG isNull nl1 nl2) (m + 1) [] v).1)
            (runFrom (fun _ => true) (cmt α γ t r (glueG e0 e1 e2) ω)
            (glueG isNull nl1 nl2) (m + 1) [] v).2 =
          pay (r + commits (runFrom (fun _ => true) (cmt α γ (t + 1) r e2 ω) nl2 m [] v).1)
            (runFrom (fun _ => true) (cmt α γ (t + 1) r e2 ω) nl2 m [] v).2 := by
        intro ω hω
        have hωA : ω ∉ A := (Finset.mem_sdiff.mp hω).2
        have hfalse : cmt α γ t r (glueG e0 e1 e2) ω [] = false := by
          by_contra hne
          exact hωA ((hroot ω).mp (by simpa using hne))
        rw [pay_run_succ, hfalse]
        have h1 : (fun x => glueG e0 e1 e2 (x ++ [false])) = e2 := by
          funext x; simp [glueG_snoc]
        have h2 : (fun x => glueG isNull nl1 nl2 (x ++ [false])) = nl2 := by
          funext x; simp [glueG_snoc]
        simp only [tailRun, h1, h2, glueG_nil, Bool.false_eq_true, ite_false, Bool.false_and,
          add_zero]
      rw [← Finset.sum_sdiff hAS, Finset.sum_congr rfl hB, Finset.sum_congr rfl hA, mul_add,
        heq2, heq1, hGG, hBcard, hAk]
      push_cast
      ring

lemma GG_ge_term (cn ca : ℕ → ℕ → ℕ) (L : ℕ) :
    ∀ m t r v c, c * (v * (L / max r 1)) ≤ GG cn ca L m t r v c := by
  intro m
  induction m with
  | zero => intro t r v c; simp [GG]
  | succ m ih =>
    intro t r v c
    have h1 := ih (t + 1) r v c
    have h2 := GG_ge_null cn ca L m t r v c 0 (Nat.zero_le _) (Nat.zero_le _)
    rw [GG_zero_card] at h2
    simp only [Nat.sub_zero, zero_add] at h2
    omega

/-- Any policy that respects the caps is dominated by the grid value. -/
lemma pv_le_GG (cn ca : ℕ → ℕ → ℕ) (L : ℕ) :
    ∀ (m : ℕ) (pol : Pol) (t r v c : ℕ), polOkG cn ca pol m t r c = true →
      pv L pol m r v c ≤ GG cn ca L m t r v c := by
  intro m
  induction m with
  | zero => intro pol t r v c _; cases pol <;> simp [pv, GG]
  | succ m ih =>
    intro pol t r v c hok
    cases pol with
    | leaf => simpa [pv] using GG_ge_term cn ca L (m + 1) t r v c
    | node isN k y n =>
      simp only [polOkG, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨hkc, hkcap⟩, hy⟩, hn⟩ := hok
      have h1 := ih y (t + 1) (r + 1) (v + if isN then 1 else 0) k hy
      have h2 := ih n (t + 1) r v (c - k) hn
      simp only [pv]
      refine le_trans (add_le_add h1 h2) ?_
      cases isN
      · simp only [Bool.false_eq_true, ite_false, add_zero] at hkcap ⊢
        exact GG_ge_any cn ca L m t r v c k hkc hkcap
      · simp only [ite_true] at hkcap ⊢
        exact GG_ge_null cn ca L m t r v c k hkc hkcap

lemma lintegral_comp_fin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (π : Ω → Fin N) (hπ : Measurable π) (hpart : ∀ i, μ (π ⁻¹' {i}) = (N : ENNReal)⁻¹)
    (g : Fin N → ENNReal) : ∫⁻ ω, g (π ω) ∂μ = ∑ i, g i * (N : ENNReal)⁻¹ := by
  have hg : Measurable g := measurable_of_finite g
  rw [← lintegral_map hg hπ, lintegral_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_apply hπ (measurableSet_singleton i), hpart i]

lemma lintegral_comp_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ} (hN : 0 < N)
    (π : Ω → Fin N) (hπ : Measurable π) (hpart : ∀ i, μ (π ⁻¹' {i}) = (N : ENNReal)⁻¹)
    (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∫⁻ ω, ENNReal.ofReal (f (π ω)) ∂μ = ENNReal.ofReal ((∑ i, f i) / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [lintegral_comp_fin μ π hπ hpart (fun i => ENNReal.ofReal (f i))]
  have hinv : (N : ENNReal)⁻¹ = ENNReal.ofReal (1 / (N : ℝ)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hNr, ENNReal.ofReal_natCast]
  rw [hinv]
  have : ∀ i, ENNReal.ofReal (f i) * ENNReal.ofReal (1 / (N : ℝ)) =
      ENNReal.ofReal (f i * (1 / N)) := fun i => (ENNReal.ofReal_mul (hf i)).symm
  rw [Finset.sum_congr rfl fun i _ => this i,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := hf i; positivity)]
  congr 1
  rw [← Finset.sum_mul]; ring

/-- **An explicit analyst on a space with an equal-mass partition attains the grid value.** -/
theorem exists_analyst_of_partition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N K L : ℕ) (hN : 0 < N) (hL0 : 0 < L) (α : ℝ) (γ : ℕ → ℝ) (cn ca : ℕ → ℕ → ℕ)
    (hL : ∀ i, 1 ≤ i → i ≤ K → i ∣ L) (hlev : ∀ t r, 0 < lev α r (γ (t + 1)))
    (hcn : ∀ t r, (cn t r : ℝ) ≤ lev α r (γ (t + 1)) * N)
    (π : Ω → Fin N) (hπ : Measurable π) (hpart : ∀ i, μ (π ⁻¹' {i}) = (N : ENNReal)⁻¹) :
    ∃ (e : List Bool → Ω → ℝ) (nl : List Bool → Bool), (∀ u, Measurable (e u)) ∧
      (∀ u ω, 0 ≤ e u ω) ∧ (∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) ∧
      ∫⁻ ω, ENNReal.ofReal (panelFdp α (fun u => γ (u.length + 1)) K (fun _ => true) nl e ω) ∂μ =
        ENNReal.ofReal ((GG cn ca L K 0 0 0 N : ℝ) / (L * N)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  obtain ⟨e0, nl, he0, hn0, heq⟩ := gg_attained N K L α γ cn ca hL hlev hcn K 0 0 0 (by omega)
    Finset.univ
  refine ⟨fun u ω => e0 u (π ω), nl, fun u => (measurable_of_finite (e0 u)).comp hπ,
    fun u ω => he0 u _, fun u hu => ?_, ?_⟩
  · rw [lintegral_comp_real μ hN π hπ hpart (e0 u) (fun i => he0 u i)]
    have := hn0 u hu
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one hNr).mpr this)
  · have h1 : ∀ ω, panelFdp α (fun u => γ (u.length + 1)) K (fun _ => true) nl
        (fun u ω => e0 u (π ω)) ω =
        panelFdp α (fun u => γ (u.length + 1)) K (fun _ => true) nl e0 (π ω) := fun ω => rfl
    simp_rw [h1]
    rw [lintegral_comp_real μ hN π hπ hpart
      (fun i => panelFdp α (fun u => γ (u.length + 1)) K (fun _ => true) nl e0 i)]
    · congr 1
      simp only [Finset.card_univ, Fintype.card_fin] at heq
      have h2 : ∀ i, panelFdp α (fun u => γ (u.length + 1)) K (fun _ => true) nl e0 i =
          pay (0 + commits (runFrom (fun _ => true) (cmt α γ 0 0 e0 i) nl K [] 0).1)
            (runFrom (fun _ => true) (cmt α γ 0 0 e0 i) nl K [] 0).2 :=
        fun i => panelFdp_eq_pay α γ K nl e0 i
      simp_rw [h2]
      rw [div_eq_div_iff hNr.ne' (by positivity), ← heq]
      ring
    · intro i
      rw [panelFdp_eq_pay]
      exact pay_nonneg _ _

end Formal.Stats.ELONDReuse.Continuum
