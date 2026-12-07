import Formal.Stats.ELONDReuse
import Mathlib.Algebra.Order.Floor.BigOperators

/-!
# The continuum worst case of plain e-LOND on a reused panel: mass-flow problem and sandwich

Only the masses of the cells matter. A cell of mass `x` at the node `(t, r, v)` (`t` earlier
queries, `r` commits, `v` null commits) commits a part `c ≤ x` which continues at
`(t+1, r+1, v+1)` (null node, `c ≤ lv t r`, the Markov bound) or at `(t+1, r+1, v)` (any node); the
rest continues at `(t+1, r, v)`; at the end a mass `x` pays `x · pay r v`.

* `Ach lv m t r v x y`: the payoff `y` is achieved by a real-valued strategy for a cell of mass `x`
  with `m` queries left. `contValue lv K` is the supremum for the root cell of mass `1`.
* `GG cn ca L`: the grid Bellman recursion on `N` atoms with integer null caps `cn`, any-node caps
  `ca` (scale `L`), the recursion of `Fv` of `ELONDReuse.lean` with free caps.
* `pol_lower` (floor caps): an explicit grid policy within the caps `cn ≤ lv N` gives a lower bound.
* `ceil_bound` (ceil caps): `contValue ≤ GG / (L N)` when `lv N ≤ cn`, by the shifted-rounding
  argument (Hermite's identity), no linear programming.
-/

namespace Formal.Stats.ELONDReuse.Continuum

open Finset

/-- Achievable payoffs of the mass-flow problem. -/
def Ach (lv : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → Prop
  | 0, _, r, v, x, y => y = x * pay r v
  | m + 1, t, r, v, x, y => ∃ c y1 y0 : ℝ, 0 ≤ c ∧ c ≤ x ∧
      ((c ≤ lv t r ∧ Ach lv m (t + 1) (r + 1) (v + 1) c y1) ∨ Ach lv m (t + 1) (r + 1) v c y1) ∧
      Ach lv m (t + 1) r v (x - c) y0 ∧ y = y1 + y0

/-- The continuum value: the supremum of the achievable payoffs of a cell of mass `1`. -/
noncomputable def contValue (lv : ℕ → ℕ → ℝ) (K : ℕ) : ℝ := sSup {y | Ach lv K 0 0 0 1 y}

lemma pay_nonneg (r v : ℕ) : 0 ≤ pay r v := by
  unfold pay; positivity

lemma pay_le_one {r v : ℕ} (h : v ≤ r) : pay r v ≤ 1 := by
  unfold pay
  rw [div_le_one (lt_max_of_lt_right one_pos)]
  exact le_max_of_le_left (by exact_mod_cast h)

lemma ach_bounds (lv : ℕ → ℕ → ℝ) : ∀ (m t r v : ℕ) (x y : ℝ), v ≤ r → 0 ≤ x →
    Ach lv m t r v x y → 0 ≤ y ∧ y ≤ x := by
  intro m
  induction m with
  | zero =>
    intro t r v x y hv hx h
    simp only [Ach] at h
    subst h
    exact ⟨mul_nonneg hx (pay_nonneg _ _), by nlinarith [pay_le_one hv, pay_nonneg r v]⟩
  | succ m ih =>
    intro t r v x y hv hx h
    obtain ⟨c, y1, y0, hc0, hcx, h1, h0, rfl⟩ := h
    have a0 := ih _ _ _ _ _ hv (by linarith) h0
    have a1 : 0 ≤ y1 ∧ y1 ≤ c := by
      rcases h1 with ⟨_, h1⟩ | h1
      · exact ih _ _ _ _ _ (by omega) hc0 h1
      · exact ih _ _ _ _ _ (by omega) hc0 h1
    constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]

/-- The strategy that never commits. -/
lemma ach_idle (lv : ℕ → ℕ → ℝ) : ∀ (m t r v : ℕ) (x : ℝ), 0 ≤ x →
    Ach lv m t r v x (x * pay r v) := by
  intro m
  induction m with
  | zero => intro t r v x _; rfl
  | succ m ih =>
    intro t r v x hx
    refine ⟨0, 0 * pay (r + 1) v, x * pay r v, le_rfl, hx, Or.inr (ih _ _ _ _ le_rfl), ?_, ?_⟩
    · simpa using ih (t + 1) r v x hx
    · ring

/-- Allowing one more query never hurts (the extra query commits nothing). -/
lemma ach_succ (lv : ℕ → ℕ → ℝ) : ∀ (m t r v : ℕ) (x y : ℝ), 0 ≤ x →
    Ach lv m t r v x y → Ach lv (m + 1) t r v x y := by
  intro m
  induction m with
  | zero =>
    intro t r v x y hx h
    simp only [Ach] at h
    subst h
    refine ⟨0, 0 * pay (r + 1) v, x * pay r v, le_rfl, hx, Or.inr (by simp [Ach]), ?_, ?_⟩
    · simp [Ach]
    · ring
  | succ m ih =>
    intro t r v x y hx h
    obtain ⟨c, y1, y0, hc0, hcx, h1, h0, rfl⟩ := h
    refine ⟨c, y1, y0, hc0, hcx, ?_, ih _ _ _ _ _ (by linarith) h0, rfl⟩
    rcases h1 with ⟨hl, h1⟩ | h1
    · exact Or.inl ⟨hl, ih _ _ _ _ _ hc0 h1⟩
    · exact Or.inr (ih _ _ _ _ _ hc0 h1)

lemma ach_mono (lv : ℕ → ℕ → ℝ) {K K' : ℕ} (h : K ≤ K') {y : ℝ} (hy : Ach lv K 0 0 0 1 y) :
    Ach lv K' 0 0 0 1 y := by
  induction h with
  | refl => exact hy
  | step _ ih => exact ach_succ lv _ _ _ _ _ _ zero_le_one ih

lemma bddAbove_ach (lv : ℕ → ℕ → ℝ) (K : ℕ) : BddAbove {y | Ach lv K 0 0 0 1 y} :=
  ⟨1, fun _ hy => (ach_bounds lv K 0 0 0 1 _ le_rfl zero_le_one hy).2⟩

lemma le_contValue (lv : ℕ → ℕ → ℝ) {K : ℕ} {y : ℝ} (hy : Ach lv K 0 0 0 1 y) :
    y ≤ contValue lv K :=
  le_csSup (bddAbove_ach lv K) hy

lemma contValue_le (lv : ℕ → ℕ → ℝ) (K : ℕ) {b : ℝ} (hb : ∀ y, Ach lv K 0 0 0 1 y → y ≤ b) :
    contValue lv K ≤ b :=
  csSup_le ⟨_, ach_idle lv K 0 0 0 1 zero_le_one⟩ hb

lemma contValue_mono (lv : ℕ → ℕ → ℝ) {K K' : ℕ} (h : K ≤ K') :
    contValue lv K ≤ contValue lv K' :=
  contValue_le lv K fun _ hy => le_contValue lv (ach_mono lv h hy)

/-! ## The grid problem with free caps -/

/-- Scaled Bellman value of the grid problem (scale `L`): `m` queries left, `t` earlier queries,
`r` commits, `v` null commits, a cell of `c` atoms; null caps `cn`, any-node caps `ca`. -/
def GG (cn ca : ℕ → ℕ → ℕ) (L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, r, v, c => c * (v * (L / max r 1))
  | m + 1, t, r, v, c =>
    max ((range (min c (cn t r) + 1)).sup
          (fun k => GG cn ca L m (t + 1) (r + 1) (v + 1) k + GG cn ca L m (t + 1) r v (c - k)))
      ((range (min c (ca t r) + 1)).sup
          (fun k => GG cn ca L m (t + 1) (r + 1) v k + GG cn ca L m (t + 1) r v (c - k)))

lemma GG_ge_null (cn ca : ℕ → ℕ → ℕ) (L m t r v c k : ℕ) (hkc : k ≤ c) (hk : k ≤ cn t r) :
    GG cn ca L m (t + 1) (r + 1) (v + 1) k + GG cn ca L m (t + 1) r v (c - k) ≤
      GG cn ca L (m + 1) t r v c := by
  rw [GG]
  refine le_trans ?_ (le_max_left _ _)
  exact Finset.le_sup (f := fun k => GG cn ca L m (t + 1) (r + 1) (v + 1) k +
    GG cn ca L m (t + 1) r v (c - k)) (Finset.mem_range.mpr (by omega))

lemma GG_ge_any (cn ca : ℕ → ℕ → ℕ) (L m t r v c k : ℕ) (hkc : k ≤ c) (hk : k ≤ ca t r) :
    GG cn ca L m (t + 1) (r + 1) v k + GG cn ca L m (t + 1) r v (c - k) ≤
      GG cn ca L (m + 1) t r v c := by
  rw [GG]
  refine le_trans ?_ (le_max_right _ _)
  exact Finset.le_sup (f := fun k => GG cn ca L m (t + 1) (r + 1) v k +
    GG cn ca L m (t + 1) r v (c - k)) (Finset.mem_range.mpr (by omega))

/-- A policy tree respects the free caps. -/
def polOkG (cn ca : ℕ → ℕ → ℕ) : Pol → ℕ → ℕ → ℕ → ℕ → Bool
  | Pol.leaf, _, _, _, _ => true
  | _, 0, _, _, _ => true
  | Pol.node isN k y n, m + 1, t, r, c =>
      decide (k ≤ c) &&
        decide (k ≤ if isN then cn t r else ca t r) &&
        polOkG cn ca y m (t + 1) (r + 1) k && polOkG cn ca n m (t + 1) r (c - k)

lemma pay_cast {L r : ℕ} (hd : max r 1 ∣ L) (hL : 0 < L) (v : ℕ) :
    (v : ℝ) * ((L / max r 1 : ℕ) : ℝ) = L * pay r v := by
  have hm : ((max r 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_div hd hm]
  unfold pay
  push_cast
  field_simp

/-- **Lower bound.** An explicit grid policy whose null commits respect `cn ≤ lv N` achieves the
payoff `pv / (L N)` in the continuum problem. -/
theorem pol_ach (N L K : ℕ) (hN : 0 < N) (hL : 0 < L) (lv : ℕ → ℕ → ℝ) (cn ca : ℕ → ℕ → ℕ)
    (hcn : ∀ t r, t < K → r ≤ t → (cn t r : ℝ) ≤ lv t r * N) :
    ∀ (m : ℕ) (pol : Pol) (t r v c : ℕ), polOkG cn ca pol m t r c = true →
      t + m ≤ K → r ≤ t → (∀ i, 1 ≤ i → i ≤ r + m → i ∣ L) →
      Ach lv m t r v ((c : ℝ) / N) ((pv L pol m r v c : ℝ) / (L * N)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hdv : ∀ r m, (∀ i, 1 ≤ i → i ≤ r + m → i ∣ L) → max r 1 ∣ L := by
    intro r m h
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; simp
    · rw [max_eq_left h0]; exact h r h0 (by omega)
  have base : ∀ r v c : ℕ, max r 1 ∣ L →
      ((c * (v * (L / max r 1)) : ℕ) : ℝ) / (L * N) = (c : ℝ) / N * pay r v := by
    intro r v c hd
    have := pay_cast hd hL v
    push_cast
    rw [this]
    field_simp
  intro m
  induction m with
  | zero =>
    intro pol t r v c _ _ _ hdiv
    simp only [Ach]
    cases pol <;> simp only [pv] <;> exact base r v c (hdv r 0 hdiv)
  | succ m ih =>
    intro pol t r v c hok htm hrt hdiv
    cases pol with
    | leaf =>
      simp only [pv]
      rw [base r v c (hdv r (m + 1) hdiv)]
      exact ach_idle lv (m + 1) t r v _ (by positivity)
    | node isN k y n =>
      simp only [polOkG, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨hkc, hkcap⟩, hy⟩, hn⟩ := hok
      have hdiv' : ∀ i, 1 ≤ i → i ≤ r + 1 + m → i ∣ L := fun i h1 h2 => hdiv i h1 (by omega)
      have hdiv'' : ∀ i, 1 ≤ i → i ≤ r + m → i ∣ L := fun i h1 h2 => hdiv i h1 (by omega)
      have hkr : (k : ℝ) ≤ c := by exact_mod_cast hkc
      have h2 := ih n (t + 1) r v (c - k) hn (by omega) (by omega) hdiv''
      have h1 := ih y (t + 1) (r + 1) (v + if isN then 1 else 0) k hy (by omega) (by omega) hdiv'
      refine ⟨(k : ℝ) / N, (pv L y m (r + 1) (v + if isN then 1 else 0) k : ℝ) / (L * N),
        (pv L n m r v (c - k) : ℝ) / (L * N), by positivity, ?_, ?_, ?_, ?_⟩
      · exact div_le_div_of_nonneg_right hkr hNr.le
      · cases isN
        · exact Or.inr h1
        · refine Or.inl ⟨?_, h1⟩
          simp only [ite_true] at hkcap
          rw [div_le_iff₀ hNr]
          exact (by exact_mod_cast hkcap : (k : ℝ) ≤ cn t r).trans (hcn t r (by omega) hrt)
      · have : ((c : ℝ) / N) - (k : ℝ) / N = ((c - k : ℕ) : ℝ) / N := by
          rw [Nat.cast_sub hkc]; ring
        rw [this]; exact h2
      · simp only [pv]; push_cast; ring

/-- The explicit policy bounds the continuum value from below. -/
theorem pol_lower (N L K : ℕ) (hN : 0 < N) (hL : 0 < L) (hLK : ∀ i, 1 ≤ i → i ≤ K → i ∣ L)
    (lv : ℕ → ℕ → ℝ) (cn ca : ℕ → ℕ → ℕ)
    (hcn : ∀ t r, t < K → r ≤ t → (cn t r : ℝ) ≤ lv t r * N) (pol : Pol) (hok : polOkG cn ca pol K 0 0 N = true) :
    (pv L pol K 0 0 N : ℝ) / (L * N) ≤ contValue lv K := by
  have h := pol_ach N L K hN hL lv cn ca hcn K pol 0 0 0 N hok (by omega) le_rfl (by simpa using hLK)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_self hNr.ne'] at h
  exact le_contValue lv h

/-! ## Shifted rounding -/

/-- Number of atoms of the interval `[z, z + w)` of the lattice shifted by `θ`. -/
noncomputable def Dd (θ z w : ℝ) : ℕ := (⌊z + w + θ⌋ - ⌊z + θ⌋).toNat

lemma Dd_cast {θ z w : ℝ} (hw : 0 ≤ w) :
    ((Dd θ z w : ℕ) : ℝ) = (⌊z + w + θ⌋ : ℝ) - ⌊z + θ⌋ := by
  have h : ⌊z + θ⌋ ≤ ⌊z + w + θ⌋ := Int.floor_mono (by linarith)
  unfold Dd
  have := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  have h2 : (((⌊z + w + θ⌋ - ⌊z + θ⌋).toNat : ℤ) : ℝ) = ((⌊z + w + θ⌋ - ⌊z + θ⌋ : ℤ) : ℝ) := by
    rw [this]
  push_cast at h2
  exact_mod_cast h2

lemma Dd_add {θ z w w' : ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ w') :
    Dd θ z w + Dd θ (z + w) w' = Dd θ z (w + w') := by
  have e : z + w + w' + θ = z + (w + w') + θ := by ring
  apply Nat.cast_injective (R := ℝ)
  push_cast
  rw [Dd_cast hw, Dd_cast hw', Dd_cast (by linarith), e]
  ring

lemma Dd_lt {θ z w : ℝ} (hw : 0 ≤ w) : ((Dd θ z w : ℕ) : ℝ) < w + 1 := by
  rw [Dd_cast hw]
  have h1 := Int.floor_le (z + w + θ)
  have h2 := Int.lt_floor_add_one (z + θ)
  linarith

lemma Dd_le {θ z w : ℝ} {n : ℕ} (hw : 0 ≤ w) (h : w ≤ n) : Dd θ z w ≤ n := by
  have := Dd_lt (θ := θ) (z := z) hw
  have h3 : ((Dd θ z w : ℕ) : ℝ) < (n : ℝ) + 1 := by linarith
  have : Dd θ z w < n + 1 := by exact_mod_cast h3
  omega

lemma Dd_sum_ge {z w : ℝ} (hw : 0 ≤ w) (M : ℕ) (hM : 0 < M) :
    (M : ℝ) * w - 1 ≤ ∑ j ∈ range M, ((Dd ((j : ℝ) / M) z w : ℕ) : ℝ) := by
  have hs : ∑ j ∈ range M, ((Dd ((j : ℝ) / M) z w : ℕ) : ℝ) =
      ((∑ j ∈ range M, ⌊z + w + (j : ℝ) / M⌋ : ℤ) : ℝ) -
        ((∑ j ∈ range M, ⌊z + (j : ℝ) / M⌋ : ℤ) : ℝ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => Dd_cast hw
  rw [hs, Int.sum_floor_add_div, Int.sum_floor_add_div]
  have h1 := Int.sub_one_lt_floor ((M : ℝ) * (z + w))
  have h2 := Int.floor_le ((M : ℝ) * z)
  push_cast
  nlinarith

lemma Dd_top {θ : ℝ} (N : ℕ) (h0 : 0 ≤ θ) (h1 : θ < 1) : Dd θ 0 (N : ℝ) = N := by
  unfold Dd
  simp only [zero_add]
  have a : ⌊(N : ℝ) + θ⌋ = N := by
    rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  have b : ⌊θ⌋ = 0 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  rw [a, b]; simp

/-- One step of the rounding induction. For every shift position `z`, `M` shifts of the lattice
and every achievable payoff `y` of a cell of mass `x ≤ 1` (in atoms: `x N`), `M L N y` is at most
the sum over the shifts of the grid values of the rounded cells, up to the error `L 2^m`. -/
theorem round_step (N L K M : ℕ) (hN : 0 < N) (hM : 0 < M) (hL : 0 < L)
    (hLK : ∀ i, 1 ≤ i → i ≤ K → i ∣ L) (lv : ℕ → ℕ → ℝ) (cn ca : ℕ → ℕ → ℕ)
    (hcn : ∀ t r, t < K → r ≤ t → lv t r * N ≤ cn t r) (hca : ∀ t r, N ≤ ca t r) :
    ∀ (m t r v : ℕ), t + m ≤ K → r ≤ t → v ≤ r → ∀ (x y z : ℝ), 0 ≤ x → x ≤ 1 →
      Ach lv m t r v x y →
      (M : ℝ) * L * N * y ≤
        ∑ j ∈ range M, ((GG cn ca L m t r v (Dd ((j : ℝ) / M) z (x * N)) : ℕ) : ℝ) + L * 2 ^ m := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  intro m
  induction m with
  | zero =>
    intro t r v htm hrt hvr x y z hx hx1 h
    simp only [Ach] at h
    subst h
    have hd : max r 1 ∣ L := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0; simp
      · rw [max_eq_left h0]; exact hLK r h0 (by omega)
    have hq := pay_cast hd hL v
    have hsum := Dd_sum_ge (z := z) (w := x * N) (by positivity) M hM
    have hq0 : 0 ≤ (v : ℝ) * ((L / max r 1 : ℕ) : ℝ) := by positivity
    have hq1 : (v : ℝ) * ((L / max r 1 : ℕ) : ℝ) ≤ L := by
      rw [hq]
      have := pay_le_one hvr
      nlinarith
    have hG : ∀ j ∈ range M, ((GG cn ca L 0 t r v (Dd ((j : ℝ) / M) z (x * N)) : ℕ) : ℝ) =
        ((Dd ((j : ℝ) / M) z (x * N) : ℕ) : ℝ) * ((v : ℝ) * ((L / max r 1 : ℕ) : ℝ)) := by
      intro j _
      simp only [GG]; push_cast; ring
    rw [Finset.sum_congr rfl hG, ← Finset.sum_mul]
    have e : (M : ℝ) * L * N * (x * pay r v) =
        (M * (x * N)) * ((v : ℝ) * ((L / max r 1 : ℕ) : ℝ)) := by
      rw [hq]; ring
    rw [e]
    simp only [pow_zero, mul_one]
    nlinarith
  | succ m ih =>
    intro t r v htm hrt hvr x y z hx hx1 h
    obtain ⟨c, y1, y0, hc0, hcx, h1, h0, rfl⟩ := h
    have hcN : 0 ≤ c * (N : ℝ) := by positivity
    have hxcN : 0 ≤ (x - c) * (N : ℝ) := mul_nonneg (by linarith) hNr.le
    have hsplit : x * (N : ℝ) = c * N + (x - c) * N := by ring
    have hk0 : ∀ j : ℕ, Dd ((j : ℝ) / M) z (x * N) =
        Dd ((j : ℝ) / M) z (c * N) + Dd ((j : ℝ) / M) (z + c * N) ((x - c) * N) := by
      intro j; rw [hsplit, Dd_add hcN hxcN]
    have hDtop : ∀ j : ℕ, Dd ((j : ℝ) / M) z (x * N) ≤ N := by
      intro j
      refine Dd_le (by positivity) ?_
      nlinarith
    have hIH0 := ih (t + 1) r v (by omega) (by omega) hvr (x - c) y0 (z + c * N)
      (by linarith) (by linarith) h0
    rcases h1 with ⟨hcl, h1⟩ | h1
    · have hIH1 := ih (t + 1) (r + 1) (v + 1) (by omega) (by omega) (by omega) c y1 z hc0
        (by linarith) h1
      have hcap : (c * (N : ℝ)) ≤ cn t r :=
        (mul_le_mul_of_nonneg_right hcl hNr.le).trans (hcn t r (by omega) hrt)
      have hge : ∀ j ∈ range M,
          ((GG cn ca L (m + 1) t r v (Dd ((j : ℝ) / M) z (x * N)) : ℕ) : ℝ) ≥
          ((GG cn ca L m (t + 1) (r + 1) (v + 1) (Dd ((j : ℝ) / M) z (c * N)) : ℕ) : ℝ) +
          ((GG cn ca L m (t + 1) r v (Dd ((j : ℝ) / M) (z + c * N) ((x - c) * N)) : ℕ) : ℝ) := by
        intro j _
        have hk := hk0 j
        have := GG_ge_null cn ca L m t r v (Dd ((j : ℝ) / M) z (x * N))
          (Dd ((j : ℝ) / M) z (c * N)) (by omega) (by exact_mod_cast Dd_le hcN hcap)
        have e : Dd ((j : ℝ) / M) z (x * N) - Dd ((j : ℝ) / M) z (c * N) =
            Dd ((j : ℝ) / M) (z + c * N) ((x - c) * N) := by omega
        rw [e] at this
        exact_mod_cast this
      have := Finset.sum_le_sum hge
      rw [Finset.sum_add_distrib] at this
      push_cast [pow_succ]
      nlinarith
    · have hIH1 := ih (t + 1) (r + 1) v (by omega) (by omega) (by omega) c y1 z hc0
        (by linarith) h1
      have hge : ∀ j ∈ range M,
          ((GG cn ca L (m + 1) t r v (Dd ((j : ℝ) / M) z (x * N)) : ℕ) : ℝ) ≥
          ((GG cn ca L m (t + 1) (r + 1) v (Dd ((j : ℝ) / M) z (c * N)) : ℕ) : ℝ) +
          ((GG cn ca L m (t + 1) r v (Dd ((j : ℝ) / M) (z + c * N) ((x - c) * N)) : ℕ) : ℝ) := by
        intro j _
        have hk := hk0 j
        have hd := hDtop j
        have := GG_ge_any cn ca L m t r v (Dd ((j : ℝ) / M) z (x * N))
          (Dd ((j : ℝ) / M) z (c * N)) (by omega)
          (le_trans (by omega : Dd ((j : ℝ) / M) z (c * N) ≤ N) (hca t r))
        have e : Dd ((j : ℝ) / M) z (x * N) - Dd ((j : ℝ) / M) z (c * N) =
            Dd ((j : ℝ) / M) (z + c * N) ((x - c) * N) := by omega
        rw [e] at this
        exact_mod_cast this
      have := Finset.sum_le_sum hge
      rw [Finset.sum_add_distrib] at this
      push_cast [pow_succ]
      nlinarith

/-- **Upper bound.** If `lv N ≤ cn` on the reachable nodes and `N ≤ ca`, every achievable payoff of
the continuum problem is at most the grid value `GG / (L N)`. -/
theorem ceil_bound (N L K : ℕ) (hN : 0 < N) (hL : 0 < L) (hLK : ∀ i, 1 ≤ i → i ≤ K → i ∣ L)
    (lv : ℕ → ℕ → ℝ) (cn ca : ℕ → ℕ → ℕ)
    (hcn : ∀ t r, t < K → r ≤ t → lv t r * N ≤ cn t r) (hca : ∀ t r, N ≤ ca t r) :
    contValue lv K ≤ (GG cn ca L K 0 0 0 N : ℝ) / (L * N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  refine contValue_le lv K fun y hy => ?_
  by_contra hcon
  push_neg at hcon
  set G : ℝ := (GG cn ca L K 0 0 0 N : ℝ) / (L * N) with hG
  obtain ⟨M, hM⟩ := exists_nat_gt ((L * 2 ^ K) / (L * N * (y - G)))
  have hMpos : 0 < M := by
    have : (0 : ℝ) < (L * 2 ^ K) / (L * N * (y - G)) := by
      have : 0 < y - G := by linarith
      positivity
    exact_mod_cast this.trans hM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have h := round_step N L K M hN hMpos hL hLK lv cn ca hcn hca K 0 0 0 (by omega) le_rfl le_rfl
    1 y 0 zero_le_one le_rfl hy
  have hD : ∀ j ∈ range M, ((GG cn ca L K 0 0 0 (Dd ((j : ℝ) / M) 0 (1 * N)) : ℕ) : ℝ) =
      (GG cn ca L K 0 0 0 N : ℝ) := by
    intro j hj
    have hj' : (j : ℝ) / M < 1 := by
      rw [div_lt_one hMr]; exact_mod_cast Finset.mem_range.mp hj
    rw [one_mul, Dd_top N (by positivity) hj']
  rw [Finset.sum_congr rfl hD, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have hy' : y - G > 0 := by linarith
  have h2 : (L * 2 ^ K : ℝ) < M * (L * N * (y - G)) := by
    rw [div_lt_iff₀ (by positivity)] at hM
    linarith
  have h3 : (M : ℝ) * L * N * y = M * (L * N * (y - G)) + M * (GG cn ca L K 0 0 0 N : ℝ) := by
    rw [hG]; field_simp; ring
  nlinarith

end Formal.Stats.ELONDReuse.Continuum
