import Formal.Stats.ELONDReuse.ContinuumAnalyst

/-!
# Convergence of the grid bounds and refinement monotonicity

* `GG_ach`: every grid value is achieved by the mass-flow problem with levels at least the caps.
* `ach_extend`, `ach_restrict`, `ach_levels`: adding mass never hurts, removing mass `e` costs at most
  `e`, and lowering all levels by `δ` costs at most `(2^m - 1) δ`.
* `floor_conv`: for `N` atoms with floor caps, `GG/(L N) ≤ contValue ≤ GG/(L N) + (2^K - 1)/N`.
* `floor_mono`, `ceil_anti`: refinement `N → kN` raises the floor value and lowers the ceil value.
-/

namespace Formal.Stats.ELONDReuse.Continuum

open Finset

lemma ach_mono_lv {lv lv' : ℕ → ℕ → ℝ} (h : ∀ t r, lv t r ≤ lv' t r) :
    ∀ (m t r v : ℕ) (x y : ℝ), Ach lv m t r v x y → Ach lv' m t r v x y := by
  intro m
  induction m with
  | zero => intro t r v x y hy; exact hy
  | succ m ih =>
    intro t r v x y hy
    obtain ⟨c, y1, y0, hc0, hcx, h1, h0, rfl⟩ := hy
    refine ⟨c, y1, y0, hc0, hcx, ?_, ih _ _ _ _ _ h0, rfl⟩
    rcases h1 with ⟨hl, h1⟩ | h1
    · exact Or.inl ⟨hl.trans (h t r), ih _ _ _ _ _ h1⟩
    · exact Or.inr (ih _ _ _ _ _ h1)

lemma ach_extend (lv : ℕ → ℕ → ℝ) : ∀ (m t r v : ℕ) (x y d : ℝ), 0 ≤ d →
    Ach lv m t r v x y → ∃ y', y ≤ y' ∧ Ach lv m t r v (x + d) y' := by
  intro m
  induction m with
  | zero =>
    intro t r v x y d hd hy
    simp only [Ach] at hy
    subst hy
    exact ⟨(x + d) * pay r v, by nlinarith [pay_nonneg r v], rfl⟩
  | succ m ih =>
    intro t r v x y d hd hy
    obtain ⟨c, y1, y0, hc0, hcx, h1, h0, rfl⟩ := hy
    obtain ⟨y0', hy0, h0'⟩ := ih (t + 1) r v (x - c) y0 d hd h0
    refine ⟨y1 + y0', by linarith, c, y1, y0', hc0, by linarith, h1, ?_, rfl⟩
    have : x + d - c = x - c + d := by ring
    rw [this]; exact h0'

lemma ach_restrict (lv : ℕ → ℕ → ℝ) : ∀ (m t r v : ℕ) (x y x' : ℝ), v ≤ r → 0 ≤ x' → x' ≤ x →
    Ach lv m t r v x y → ∃ y', y - (x - x') ≤ y' ∧ Ach lv m t r v x' y' := by
  intro m
  induction m with
  | zero =>
    intro t r v x y x' hv hx' hxx hy
    simp only [Ach] at hy
    subst hy
    refine ⟨x' * pay r v, ?_, rfl⟩
    nlinarith [pay_le_one hv, pay_nonneg r v]
  | succ m ih =>
    intro t r v x y x' hv hx' hxx hy
    obtain ⟨c, y1, y0, hc0, hcx, h1, h0, rfl⟩ := hy
    have hv1 : v ≤ r + 1 := by omega
    by_cases hc : c ≤ x'
    · obtain ⟨y0', hy0, h0'⟩ := ih (t + 1) r v (x - c) y0 (x' - c) hv (by linarith) (by linarith) h0
      refine ⟨y1 + y0', by linarith, c, y1, y0', hc0, hc, h1, ?_, rfl⟩
      exact h0'
    · push_neg at hc
      have hb1 : ∀ vv, vv ≤ r + 1 → ∀ yy, Ach lv m (t + 1) (r + 1) vv c yy →
          ∃ y', yy - (c - x') ≤ y' ∧ Ach lv m (t + 1) (r + 1) vv x' y' :=
        fun vv hvv yy hyy => ih (t + 1) (r + 1) vv c yy x' hvv hx' hc.le hyy
      obtain ⟨y0', hy0, h0'⟩ := ih (t + 1) r v (x - c) y0 0 hv le_rfl (by linarith) h0
      have h0'' : Ach lv m (t + 1) r v (x' - x') y0' := by simpa using h0'
      rcases h1 with ⟨hl, h1⟩ | h1
      · obtain ⟨y1', hy1, h1'⟩ := hb1 (v + 1) (by omega) y1 h1
        refine ⟨y1' + y0', by linarith, x', y1', y0', hx', le_rfl,
          Or.inl ⟨by linarith, h1'⟩, h0'', rfl⟩
      · obtain ⟨y1', hy1, h1'⟩ := hb1 v hv1 y1 h1
        refine ⟨y1' + y0', by linarith, x', y1', y0', hx', le_rfl, Or.inr h1', h0'', rfl⟩

/-- Lowering every level by at most `δ` costs at most `(2^m - 1) δ`. -/
lemma ach_levels (lv lv' : ℕ → ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hnn : ∀ t r, 0 ≤ lv' t r)
    (hle : ∀ t r, lv t r - δ ≤ lv' t r) :
    ∀ (m t r v : ℕ) (x y : ℝ), v ≤ r → 0 ≤ x → Ach lv m t r v x y →
      ∃ y', y - (2 ^ m - 1) * δ ≤ y' ∧ Ach lv' m t r v x y' := by
  intro m
  induction m with
  | zero =>
    intro t r v x y hv hx hy
    exact ⟨y, by simp, hy⟩
  | succ m ih =>
    intro t r v x y hv hx hy
    obtain ⟨c, y1, y0, hc0, hcx, h1, h0, rfl⟩ := hy
    obtain ⟨y0', hy0, h0'⟩ := ih (t + 1) r v (x - c) y0 hv (by linarith) h0
    have hp : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
    have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    rcases h1 with ⟨hl, h1⟩ | h1
    · obtain ⟨y1', hy1, h1'⟩ := ih (t + 1) (r + 1) (v + 1) c y1 (by omega) hc0 h1
      by_cases hc' : c ≤ lv' t r
      · refine ⟨y1' + y0', ?_, c, y1', y0', hc0, hcx, Or.inl ⟨hc', h1'⟩, h0', rfl⟩
        rw [hp]; nlinarith
      · push_neg at hc'
        have hc'0 := hnn t r
        have hcl := hle t r
        obtain ⟨y1'', hy1', h1''⟩ := ach_restrict lv' m (t + 1) (r + 1) (v + 1) c y1' (lv' t r)
          (by omega) hc'0 hc'.le h1'
        obtain ⟨y0'', hy0', h0''⟩ := ach_extend lv' m (t + 1) r v (x - c) y0' (c - lv' t r)
          (by linarith) h0'
        refine ⟨y1'' + y0'', ?_, lv' t r, y1'', y0'', hc'0, by linarith,
          Or.inl ⟨le_rfl, h1''⟩, ?_, rfl⟩
        · rw [hp]; nlinarith
        · have : x - c + (c - lv' t r) = x - lv' t r := by ring
          rw [this] at h0''; exact h0''
    · obtain ⟨y1', hy1, h1'⟩ := ih (t + 1) (r + 1) v c y1 (by omega) hc0 h1
      refine ⟨y1' + y0', ?_, c, y1', y0', hc0, hcx, Or.inr h1', h0', rfl⟩
      rw [hp]; nlinarith

lemma gg_base {L r N : ℕ} (hN : 0 < N) (hL : 0 < L) (hd : max r 1 ∣ L) (v c : ℕ) :
    ((c * (v * (L / max r 1)) : ℕ) : ℝ) / (L * N) = (c : ℝ) / N * pay r v := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have := pay_cast hd hL v
  push_cast
  rw [this]
  field_simp

/-- Every grid value is achieved in the mass-flow problem. -/
theorem GG_ach (N L K : ℕ) (hN : 0 < N) (hL : 0 < L) (hLK : ∀ i, 1 ≤ i → i ≤ K → i ∣ L)
    (lv : ℕ → ℕ → ℝ) (cn ca : ℕ → ℕ → ℕ) (hcn : ∀ t r, (cn t r : ℝ) ≤ lv t r * N) :
    ∀ (m t r v c : ℕ), r + m ≤ K →
      ∃ y, Ach lv m t r v ((c : ℝ) / N) y ∧ (GG cn ca L m t r v c : ℝ) / (L * N) ≤ y := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  intro m
  induction m with
  | zero =>
    intro t r v c hrm
    have hd : max r 1 ∣ L := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp
      · rw [max_eq_left h]; exact hLK r h (by omega)
    refine ⟨(c : ℝ) / N * pay r v, rfl, ?_⟩
    simp only [GG]
    exact le_of_eq (gg_base hN hL hd v c)
  | succ m ih =>
    intro t r v c hrm
    obtain ⟨isNull, k, hkc, hkcap, hGG⟩ := GG_choice cn ca L m t r v c
    obtain ⟨y1, hy1, hb1⟩ := ih (t + 1) (r + 1) (v + if isNull then 1 else 0) k (by omega)
    obtain ⟨y0, hy0, hb0⟩ := ih (t + 1) r v (c - k) (by omega)
    have hkr : (k : ℝ) ≤ c := by exact_mod_cast hkc
    refine ⟨y1 + y0, ⟨(k : ℝ) / N, y1, y0, by positivity,
      div_le_div_of_nonneg_right hkr hNr.le, ?_, ?_, rfl⟩, ?_⟩
    · cases isNull
      · exact Or.inr hy1
      · refine Or.inl ⟨?_, hy1⟩
        simp only [ite_true] at hkcap
        rw [div_le_iff₀ hNr]
        exact (by exact_mod_cast hkcap : (k : ℝ) ≤ cn t r).trans (hcn t r)
    · have : ((c : ℝ) / N) - (k : ℝ) / N = ((c - k : ℕ) : ℝ) / N := by
        rw [Nat.cast_sub hkc]; ring
      rw [this]; exact hy0
    · rw [hGG]; push_cast
      rw [add_div]
      exact add_le_add hb1 hb0

/-- Floor caps: the grid value is within `(2^K - 1)/N` below the continuum value. -/
theorem floor_conv (N L K : ℕ) (hN : 0 < N) (hL : 0 < L) (hLK : ∀ i, 1 ≤ i → i ≤ K → i ∣ L)
    (lv : ℕ → ℕ → ℝ) (hlv : ∀ t r, 0 ≤ lv t r) :
    (GG (fun t r => ⌊lv t r * N⌋₊) (fun _ _ => N) L K 0 0 0 N : ℝ) / (L * N) ≤ contValue lv K ∧
    contValue lv K ≤ (GG (fun t r => ⌊lv t r * N⌋₊) (fun _ _ => N) L K 0 0 0 N : ℝ) / (L * N) +
      (2 ^ K - 1) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcn : ∀ t r, ((⌊lv t r * N⌋₊ : ℕ) : ℝ) ≤ lv t r * N := fun t r =>
    Nat.floor_le (mul_nonneg (hlv t r) hNr.le)
  constructor
  · obtain ⟨y, hy, hb⟩ := GG_ach N L K hN hL hLK lv _ (fun _ _ => N) hcn K 0 0 0 N (by omega)
    rw [div_self hNr.ne'] at hy
    exact hb.trans (le_contValue lv hy)
  · refine contValue_le lv K fun y hy => ?_
    set lv' : ℕ → ℕ → ℝ := fun t r => ((⌊lv t r * N⌋₊ : ℕ) : ℝ) / N with hlv'
    have hnn : ∀ t r, 0 ≤ lv' t r := fun t r => by simp only [hlv']; positivity
    have hle : ∀ t r, lv t r - 1 / N ≤ lv' t r := by
      intro t r
      simp only [hlv']
      rw [le_div_iff₀ hNr, sub_mul, one_div, inv_mul_cancel₀ hNr.ne']
      have := Nat.lt_floor_add_one (lv t r * N)
      linarith
    obtain ⟨y', hy', h'⟩ := ach_levels lv lv' (1 / N) (by positivity) hnn hle K 0 0 0 1 y le_rfl
      zero_le_one hy
    have hup := ceil_bound N L K hN hL hLK lv' (fun t r => ⌊lv t r * N⌋₊) (fun _ _ => N)
      (fun t r _ _ => by
        simp only [hlv']
        rw [div_mul_cancel₀ _ hNr.ne']) (fun _ _ => le_rfl)
    have := (le_contValue lv' h').trans hup
    have e : (2 ^ K - 1 : ℝ) / N = (2 ^ K - 1) * (1 / N) := by ring
    rw [e]
    linarith

/-- Refinement `N → kN` raises the floor-cap grid value. -/
theorem floor_mono (N k L K : ℕ) (hN : 0 < N) (hk : 0 < k) (hL : 0 < L)
    (hLK : ∀ i, 1 ≤ i → i ≤ K → i ∣ L) (lv : ℕ → ℕ → ℝ) (hlv : ∀ t r, 0 ≤ lv t r) :
    (GG (fun t r => ⌊lv t r * N⌋₊) (fun _ _ => N) L K 0 0 0 N : ℝ) / (L * N) ≤
      (GG (fun t r => ⌊lv t r * ((k * N : ℕ) : ℝ)⌋₊) (fun _ _ => k * N) L K 0 0 0 (k * N) : ℝ) /
        (L * ((k * N : ℕ) : ℝ)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hkN : 0 < k * N := Nat.mul_pos hk hN
  have hkNr : (0 : ℝ) < ((k * N : ℕ) : ℝ) := by exact_mod_cast hkN
  set lvN : ℕ → ℕ → ℝ := fun t r => ((⌊lv t r * N⌋₊ : ℕ) : ℝ) / N with hlvN
  set lvk : ℕ → ℕ → ℝ := fun t r => ((⌊lv t r * ((k * N : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) / ((k * N : ℕ) : ℝ)
    with hlvk
  have hle : ∀ t r, lvN t r ≤ lvk t r := by
    intro t r
    simp only [hlvN, hlvk]
    rw [div_le_div_iff₀ hNr hkNr]
    have h1 : ((k * ⌊lv t r * N⌋₊ : ℕ) : ℝ) ≤ lv t r * ((k * N : ℕ) : ℝ) := by
      push_cast
      have := Nat.floor_le (mul_nonneg (hlv t r) hNr.le)
      nlinarith
    have h2 : k * ⌊lv t r * N⌋₊ ≤ ⌊lv t r * ((k * N : ℕ) : ℝ)⌋₊ := Nat.le_floor h1
    have h3 : ((k * ⌊lv t r * N⌋₊ : ℕ) : ℝ) ≤ ((⌊lv t r * ((k * N : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3 ⊢
    nlinarith
  have hcn : ∀ t r, ((⌊lv t r * N⌋₊ : ℕ) : ℝ) ≤ lvN t r * N := fun t r => by
    simp only [hlvN]; rw [div_mul_cancel₀ _ hNr.ne']
  obtain ⟨y, hy, hb⟩ := GG_ach N L K hN hL hLK lvN _ (fun _ _ => N) hcn K 0 0 0 N (by omega)
  rw [div_self hNr.ne'] at hy
  have hy2 := ach_mono_lv hle K 0 0 0 1 y hy
  have hup := ceil_bound (k * N) L K hkN hL hLK lvk (fun t r => ⌊lv t r * ((k * N : ℕ) : ℝ)⌋₊)
    (fun _ _ => k * N) (fun t r _ _ => by
      simp only [hlvk]; rw [div_mul_cancel₀ _ hkNr.ne']) (fun _ _ => le_rfl)
  exact hb.trans ((le_contValue lvk hy2).trans hup)

/-- Refinement `N → kN` lowers the ceil-cap grid value. -/
theorem ceil_anti (N k L K : ℕ) (hN : 0 < N) (hk : 0 < k) (hL : 0 < L)
    (hLK : ∀ i, 1 ≤ i → i ≤ K → i ∣ L) (lv : ℕ → ℕ → ℝ) :
    (GG (fun t r => ⌈lv t r * ((k * N : ℕ) : ℝ)⌉₊) (fun _ _ => k * N) L K 0 0 0 (k * N) : ℝ) /
        (L * ((k * N : ℕ) : ℝ)) ≤
      (GG (fun t r => ⌈lv t r * N⌉₊) (fun _ _ => N) L K 0 0 0 N : ℝ) / (L * N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hkN : 0 < k * N := Nat.mul_pos hk hN
  have hkNr : (0 : ℝ) < ((k * N : ℕ) : ℝ) := by exact_mod_cast hkN
  set lvk : ℕ → ℕ → ℝ := fun t r => ((⌈lv t r * ((k * N : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) / ((k * N : ℕ) : ℝ)
    with hlvk
  set lvN : ℕ → ℕ → ℝ := fun t r => ((⌈lv t r * N⌉₊ : ℕ) : ℝ) / N with hlvN
  have hle : ∀ t r, lvk t r ≤ lvN t r := by
    intro t r
    simp only [hlvN, hlvk]
    rw [div_le_div_iff₀ hkNr hNr]
    have h1 : lv t r * ((k * N : ℕ) : ℝ) ≤ ((k * ⌈lv t r * N⌉₊ : ℕ) : ℝ) := by
      push_cast
      have := Nat.le_ceil (lv t r * N)
      nlinarith
    have h2 : ⌈lv t r * ((k * N : ℕ) : ℝ)⌉₊ ≤ k * ⌈lv t r * N⌉₊ := Nat.ceil_le.mpr h1
    have h3 : ((⌈lv t r * ((k * N : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) ≤ ((k * ⌈lv t r * N⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3 ⊢
    nlinarith
  have hcn : ∀ t r, ((⌈lv t r * ((k * N : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) ≤ lvk t r * ((k * N : ℕ) : ℝ) :=
    fun t r => by simp only [hlvk]; rw [div_mul_cancel₀ _ hkNr.ne']
  obtain ⟨y, hy, hb⟩ := GG_ach (k * N) L K hkN hL hLK lvk _ (fun _ _ => k * N) hcn K 0 0 0 (k * N)
    (by omega)
  rw [div_self hkNr.ne'] at hy
  have hy2 := ach_mono_lv hle K 0 0 0 1 y hy
  have hup := ceil_bound N L K hN hL hLK lvN (fun t r => ⌈lv t r * N⌉₊) (fun _ _ => N)
    (fun t r _ _ => by simp only [hlvN]; rw [div_mul_cancel₀ _ hNr.ne']) (fun _ _ => le_rfl)
  exact hb.trans ((le_contValue lvN hy2).trans hup)

end Formal.Stats.ELONDReuse.Continuum
