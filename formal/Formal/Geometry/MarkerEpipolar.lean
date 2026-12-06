import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Marker-constellation identifiability and epipolar ghost statistics

Contents (see `results/marker-constellation-epipolar-barriers/PROOF.md`):
* `edge_length_perturb`, `constellation_ident`, `altitude_orient_wall`, `third_view_reproj_lb`:
  elementary deterministic bounds (with existence statements where a swap or collapse is claimed).
* `card_coord_mem`, `expected_ghosts_eq`, `no_ghost_count`, `some_ghost_le`,
  `epipolar_expected_ghosts`, `epipolar_expected_ghosts_avg`: the expected number of ghost
  candidates in an epipolar band, DERIVED by linearity of expectation on the finite model of
  independent uniform rows (`Fin m → Fin H`), with the exact no-ghost probability.
-/

namespace Formal.Geometry.MarkerEpipolar

/-- **Theorem 1 (Pairwise Edge-Length Perturbation Sandwich).**
In any normed additive group, if `‖p̂ᵢ - pᵢ‖ ≤ ε` and `‖p̂ⱼ - pⱼ‖ ≤ ε`, then
`|‖p̂ᵢ - p̂ⱼ‖ - ‖pᵢ - pⱼ‖| ≤ 2 * ε`. -/
theorem edge_length_perturb {E : Type*} [SeminormedAddCommGroup E]
    (pᵢ pⱼ qᵢ qⱼ : E) {ε : ℝ} (hi : ‖qᵢ - pᵢ‖ ≤ ε) (hj : ‖qⱼ - pⱼ‖ ≤ ε) :
    |‖qᵢ - qⱼ‖ - ‖pᵢ - pⱼ‖| ≤ 2 * ε := by
  have hdiff : ‖(qᵢ - qⱼ) - (pᵢ - pⱼ)‖ ≤ 2 * ε := by
    have heq : (qᵢ - qⱼ) - (pᵢ - pⱼ) = (qᵢ - pᵢ) - (qⱼ - pⱼ) := by abel
    calc ‖(qᵢ - qⱼ) - (pᵢ - pⱼ)‖ = ‖(qᵢ - pᵢ) - (qⱼ - pⱼ)‖ := by rw [heq]
      _ ≤ ‖qᵢ - pᵢ‖ + ‖qⱼ - pⱼ‖ := norm_sub_le _ _
      _ ≤ 2 * ε := by linarith
  exact le_trans (abs_norm_sub_norm_le _ _) hdiff

/-- **Theorem 2 (Order preservation of two scalar edge lengths under a `4 ε` gap; scalar swap existence).**
(a) If `4 * ε < d₂ - d₁` (`ε ≥ 0`), then ANY noisy measurements `|e₁ - d₁| ≤ 2 ε`,
    `|e₂ - d₂| ≤ 2 ε` preserve strict ordering `e₁ < e₂`.
(b) Conversely, if `d₂ - d₁ ≤ 4 * ε`, there exist admissible noisy measurements `e₁, e₂`
    within `2 ε` of `d₁, d₂` satisfying `e₂ ≤ e₁` (existence of a swap for two scalars; no claim that points realize it, e.g. edges sharing a vertex). -/
theorem constellation_ident {d₁ d₂ ε : ℝ} (hε : 0 ≤ ε) :
    (4 * ε < d₂ - d₁ → ∀ e₁ e₂ : ℝ, |e₁ - d₁| ≤ 2 * ε → |e₂ - d₂| ≤ 2 * ε → e₁ < e₂) ∧
    (d₂ - d₁ ≤ 4 * ε → ∃ e₁ e₂ : ℝ, |e₁ - d₁| ≤ 2 * ε ∧ |e₂ - d₂| ≤ 2 * ε ∧ e₂ ≤ e₁) := by
  constructor
  · intro hgap e₁ e₂ h1 h2
    rcases abs_le.mp h1 with ⟨_, h1u⟩
    rcases abs_le.mp h2 with ⟨h2l, _⟩
    linarith
  · intro hle
    refine ⟨d₁ + 2 * ε, d₂ - 2 * ε, ?_, ?_, ?_⟩
    · have : d₁ + 2 * ε - d₁ = 2 * ε := by ring
      rw [this, abs_of_nonneg (by linarith)]
    · have : d₂ - 2 * ε - d₂ = -(2 * ε) := by ring
      rw [this, abs_neg, abs_of_nonneg (by linarith)]
    · linarith

/-- **Theorem 3 (Triangle Altitude Signed-Orientation Preservation Wall).**
For a triangle with signed altitude `h > 0` above base edge `(p₁, p₂)` at convex foot `t ∈ [0, 1]`:
(a) If `2 * ε < h`, then for ALL bounded normal perturbations `|δ₁|, |δ₂|, |δ₃| ≤ ε`,
    the perturbed signed altitude `(h + δ₃) - ((1 - t) * δ₁ + t * δ₂)` stays strictly `> 0`.
(b) Conversely, if `h ≤ 2 * ε`, there exist admissible perturbations `|δ₁|, |δ₂|, |δ₃| ≤ ε`
    collapsing or inverting signed altitude to `≤ 0`. -/
theorem altitude_orient_wall {h t ε : ℝ} (hh : 0 < h) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 * ε < h → ∀ δ₁ δ₂ δ₃ : ℝ, |δ₁| ≤ ε → |δ₂| ≤ ε → |δ₃| ≤ ε →
      0 < (h + δ₃) - ((1 - t) * δ₁ + t * δ₂)) ∧
    (h ≤ 2 * ε → ∃ δ₁ δ₂ δ₃ : ℝ, |δ₁| ≤ ε ∧ |δ₂| ≤ ε ∧ |δ₃| ≤ ε ∧
      (h + δ₃) - ((1 - t) * δ₁ + t * δ₂) ≤ 0) := by
  constructor
  · intro hlt δ₁ δ₂ δ₃ h1 h2 h3
    rcases abs_le.mp h1 with ⟨_, h1u⟩
    rcases abs_le.mp h2 with ⟨_, h2u⟩
    rcases abs_le.mp h3 with ⟨h3l, _⟩
    have hcomb : (1 - t) * δ₁ + t * δ₂ ≤ ε := by nlinarith
    linarith
  · intro hge
    have hε0 : 0 ≤ ε := by linarith
    refine ⟨ε, ε, -ε, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg hε0]
    · rw [abs_of_nonneg hε0]
    · rw [abs_neg, abs_of_nonneg hε0]
    · have : (h + -ε) - ((1 - t) * ε + t * ε) = h - 2 * ε := by ring
      linarith

/-! ### Epipolar ghosts: expectation and probability derived on a finite uniform model

Model (stated, not derived). A rectified image has `H > 0` pixel rows, indexed by `Fin H`.
`m` further targets have rows `f 0, …, f (m-1)` that are independent and uniform on `Fin H`; the
probability space is `Fin m → Fin H` with the uniform measure, so an event of cardinality `c` has
probability `c / H^m`. A target at row `y₀ : ℕ` is a *ghost candidate* for the reference when its
row lies in the epipolar band `band H δ y₀ = {y | |y - y₀| ≤ δ}` (integer half-width `δ`). -/

open Finset in
/-- The epipolar band of integer half-width `δ` around row `y₀`, as a set of rows of an `H`-row
image: `{y : Fin H | |y - y₀| ≤ δ}`. -/
def band (H δ y₀ : ℕ) : Finset (Fin H) :=
  univ.filter fun y => (y : ℕ) ≤ y₀ + δ ∧ y₀ ≤ (y : ℕ) + δ

open Finset in
/-- Counting lemma: among all `H^m` configurations, exactly `|B| H^(m-1)` have coordinate `j` in
`B`. -/
theorem card_coord_mem {m H : ℕ} (B : Finset (Fin H)) (j : Fin m) :
    (univ.filter fun f : Fin m → Fin H => f j ∈ B).card = B.card * H ^ (m - 1) := by
  classical
  have hfil : (univ.filter fun f : Fin m → Fin H => f j ∈ B) =
      Fintype.piFinset (Function.update (fun _ : Fin m => (univ : Finset (Fin H))) j B) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i = j
      · subst hi; simpa using h
      · simp [Function.update_of_ne hi]
    · intro h
      have := h j
      simpa using this
  rw [hfil, Fintype.card_piFinset]
  have hap : ∀ i : Fin m,
      (Function.update (fun _ : Fin m => (univ : Finset (Fin H))) j B i).card =
        Function.update (fun _ : Fin m => Fintype.card (Fin H)) j B.card i := by
    intro i
    have := Function.apply_update (fun _ (s : Finset (Fin H)) => s.card)
      (fun _ : Fin m => (univ : Finset (Fin H))) j B i
    simpa using this
  simp_rw [hap]
  rw [Finset.prod_update_of_mem (mem_univ j), Finset.prod_const]
  have hc : (univ \ {j} : Finset (Fin m)).card = m - 1 := by
    rw [Finset.card_univ_sdiff]; simp
  simp [hc]

open Finset in
/-- **Expected number of ghost candidates (linearity of expectation, derived).**
`m ≥ 1` targets with independent uniform rows on an `H`-row image; `B` a set of rows (the band).
The expected number of targets whose row lies in `B` is exactly `m |B| / H`:
`(Σ_f #{j | f j ∈ B}) / H^m = m |B| / H`. -/
theorem expected_ghosts_eq {m H : ℕ} (hm : 1 ≤ m) (hH : 0 < H) (B : Finset (Fin H)) :
    (∑ f : Fin m → Fin H, ((univ.filter fun j : Fin m => f j ∈ B).card : ℝ)) / (H : ℝ) ^ m
      = (m : ℝ) * B.card / H := by
  classical
  have hsum : (∑ f : Fin m → Fin H, ((univ.filter fun j : Fin m => f j ∈ B).card : ℝ)) =
      (m : ℝ) * (B.card * (H : ℝ) ^ (m - 1)) := by
    have h1 : ∀ f : Fin m → Fin H, ((univ.filter fun j : Fin m => f j ∈ B).card : ℝ) =
        ∑ j : Fin m, (if f j ∈ B then (1 : ℝ) else 0) := by
      intro f
      rw [Finset.card_filter]
      push_cast
      rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin m, (∑ f : Fin m → Fin H, (if f j ∈ B then (1 : ℝ) else 0)) =
        B.card * (H : ℝ) ^ (m - 1) := by
      intro j
      rw [Finset.sum_boole]
      have := card_coord_mem B j
      rw [this]
      push_cast
      rfl
    simp_rw [h2]
    simp
  rw [hsum]
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hpow : (H : ℝ) ^ m = (H : ℝ) ^ (m - 1) * H := by
    rw [← pow_succ]; congr 1; omega
  rw [hpow]
  field_simp

open Finset in
/-- **Exact probability of no ghost candidate.** The number of configurations in which no target
row lies in `B` is `(H - |B|)^m`; equivalently the probability is `(1 - |B| / H)^m`. -/
theorem no_ghost_count {m H : ℕ} (B : Finset (Fin H)) :
    (univ.filter fun f : Fin m → Fin H => ∀ j, f j ∉ B).card = (H - B.card) ^ m := by
  classical
  have : (univ.filter fun f : Fin m → Fin H => ∀ j, f j ∉ B) =
      Fintype.piFinset (fun _ : Fin m => Bᶜ) := by
    ext f; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  simp [Finset.card_compl]

open Finset in
/-- **Union bound from the expectation.** The number of configurations with at least one ghost
candidate is at most `m |B| H^(m-1)`; i.e. `P(some ghost) ≤ m |B| / H`. -/
theorem some_ghost_le {m H : ℕ} (B : Finset (Fin H)) :
    (univ.filter fun f : Fin m → Fin H => ∃ j, f j ∈ B).card ≤ m * (B.card * H ^ (m - 1)) := by
  classical
  have h1 : (univ.filter fun f : Fin m → Fin H => ∃ j, f j ∈ B).card ≤
      ∑ j : Fin m, (univ.filter fun f : Fin m → Fin H => f j ∈ B).card := by
    have : (univ.filter fun f : Fin m → Fin H => ∃ j, f j ∈ B) =
        univ.biUnion (fun j : Fin m => univ.filter fun f : Fin m → Fin H => f j ∈ B) := by
      ext f; simp
    rw [this]
    exact Finset.card_biUnion_le
  refine le_trans h1 ?_
  simp_rw [card_coord_mem]
  simp

/-- The band has at most `2 δ + 1` rows. -/
theorem band_card_le (H δ y₀ : ℕ) : (band H δ y₀).card ≤ 2 * δ + 1 := by
  have hsub : (band H δ y₀).map Fin.valEmbedding ⊆ Finset.Icc (y₀ - δ) (y₀ + δ) := by
    intro n hn
    simp only [Finset.mem_map, band, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hn
    obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := hn
    simp only [Finset.mem_Icc]
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_map, Nat.card_Icc] at this
  omega

/-- Attainment: in the interior (`δ ≤ y₀` and `y₀ + δ < H`) the band has exactly `2 δ + 1` rows. -/
theorem band_card_interior {H δ y₀ : ℕ} (h1 : δ ≤ y₀) (h2 : y₀ + δ < H) :
    (band H δ y₀).card = 2 * δ + 1 := by
  have heq : (band H δ y₀).map Fin.valEmbedding = Finset.Icc (y₀ - δ) (y₀ + δ) := by
    ext n
    simp only [Finset.mem_map, band, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Icc]
    constructor
    · rintro ⟨y, ⟨a, b⟩, rfl⟩
      omega
    · intro ⟨a, b⟩
      exact ⟨⟨n, by omega⟩, ⟨by simpa using b, by simp only; omega⟩, rfl⟩
  have := congrArg Finset.card heq
  rw [Finset.card_map, Nat.card_Icc] at this
  omega

/-- **Epipolar ghost expectation, with bound and attainment.** For `m ≥ 1` independent uniform
targets on an `H`-row image and band half-width `δ` around row `y₀`:
(a) expected number of ghost candidates `= m |band| / H ≤ m (2δ+1) / H`;
(b) equality `= m (2δ+1) / H` holds for every interior reference row (`δ ≤ y₀`, `y₀ + δ < H`). -/
theorem epipolar_expected_ghosts {m H : ℕ} (hm : 1 ≤ m) (hH : 0 < H) (δ y₀ : ℕ) :
    let E : ℝ := (∑ f : Fin m → Fin H,
        ((Finset.univ.filter fun j : Fin m => f j ∈ band H δ y₀).card : ℝ)) / (H : ℝ) ^ m
    E = (m : ℝ) * (band H δ y₀).card / H ∧
    E ≤ (m : ℝ) * (2 * δ + 1) / H ∧
    (δ ≤ y₀ → y₀ + δ < H → E = (m : ℝ) * (2 * δ + 1) / H) := by
  intro E
  have hE : E = (m : ℝ) * (band H δ y₀).card / H := expected_ghosts_eq hm hH _
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  refine ⟨hE, ?_, ?_⟩
  · rw [hE]
    apply div_le_div_of_nonneg_right _ hHr.le
    have : ((band H δ y₀).card : ℝ) ≤ 2 * δ + 1 := by exact_mod_cast band_card_le H δ y₀
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left this hm0
  · intro h1 h2
    rw [hE, band_card_interior h1 h2]
    push_cast
    ring

open Finset in
/-- **Averaged over the reference row.** Make the reference target row `f 0` uniform too
(`m + 1` independent uniform targets). The expected number of ghost candidates of target `0` among
the other `m` is `m N / H^2`, where `N = Σ_{y₀} |band y₀|`; and `N ≤ (2δ + 1) H`. -/
theorem epipolar_expected_ghosts_avg {m H : ℕ} (hm : 1 ≤ m) (hH : 0 < H) (δ : ℕ) :
    (∑ f : Fin (m + 1) → Fin H,
        ((univ.filter fun j : Fin m => f j.succ ∈ band H δ (f 0)).card : ℝ)) / (H : ℝ) ^ (m + 1)
      = (m : ℝ) * (∑ y : Fin H, ((band H δ y).card : ℝ)) / (H : ℝ) ^ 2 ∧
    (∑ y : Fin H, ((band H δ y).card : ℝ)) ≤ (2 * δ + 1) * H := by
  classical
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  refine ⟨?_, ?_⟩
  · have hreindex : (∑ f : Fin (m + 1) → Fin H,
        ((univ.filter fun j : Fin m => f j.succ ∈ band H δ (f 0)).card : ℝ)) =
        ∑ y : Fin H, ∑ g : Fin m → Fin H,
          ((univ.filter fun j : Fin m => g j ∈ band H δ y).card : ℝ) := by
      rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin H)).sum_comp, Fintype.sum_prod_type]
      simp [Fin.consEquiv]
    rw [hreindex]
    have hy : ∀ y : Fin H, (∑ g : Fin m → Fin H,
        ((univ.filter fun j : Fin m => g j ∈ band H δ y).card : ℝ)) =
        (m : ℝ) * (band H δ y).card / H * (H : ℝ) ^ m := by
      intro y
      have h := expected_ghosts_eq hm hH (band H δ y)
      rw [div_eq_iff (by positivity)] at h
      exact h
    simp_rw [hy]
    rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
    generalize (∑ y : Fin H, ((band H δ y).card : ℝ)) = S
    rw [pow_succ]
    field_simp
  · calc (∑ y : Fin H, ((band H δ y).card : ℝ)) ≤ ∑ _y : Fin H, ((2 * δ + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun y _ => by exact_mod_cast band_card_le H δ y
      _ = (2 * δ + 1) * H := by simp; ring

/-- **Theorem 5 (Third-View Epipolar Parallax Ghost-Elimination Lower Bound).**
For focal length `f > 0`, third-view baseline `b₃ > 0`, true depth `z > 0`, and ghost depth
offset `Δz` with `z + Δz > 0`:
(a) Exact third-view disparity residual `|f b₃ / z - f b₃ / (z + Δz)| = f b₃ |Δz| / (z (z + Δz))`;
(b) Universal lower bound `f b₃ |Δz| / (z (z + |Δz|)) ≤ |f b₃ / z - f b₃ / (z + Δz)|`;
(c) Strict separation above `2 σ_u` whenever `2 σ_u * (z * (z + |Δz|)) < f * b₃ * |Δz|`. -/
theorem third_view_reproj_lb {f b₃ z Δz σu : ℝ}
    (hf : 0 < f) (hb : 0 < b₃) (hz : 0 < z) (hzΔ : 0 < z + Δz) :
    let res : ℝ := |f * b₃ / z - f * b₃ / (z + Δz)|
    let lb : ℝ := f * b₃ * |Δz| / (z * (z + |Δz|))
    res = f * b₃ * |Δz| / (z * (z + Δz)) ∧
      lb ≤ res ∧
      (2 * σu * (z * (z + |Δz|)) < f * b₃ * |Δz| → 2 * σu < res) := by
  intro res lb
  have hfb : 0 < f * b₃ := mul_pos hf hb
  have hden1 : 0 < z * (z + Δz) := mul_pos hz hzΔ
  have hden2 : 0 < z * (z + |Δz|) := mul_pos hz (by linarith [abs_nonneg Δz])
  have hdiff : f * b₃ / z - f * b₃ / (z + Δz) = f * b₃ * Δz / (z * (z + Δz)) := by
    field_simp [ne_of_gt hz, ne_of_gt hzΔ]; ring
  have hres_eq : res = f * b₃ * |Δz| / (z * (z + Δz)) := by
    dsimp [res]
    rw [hdiff, abs_div, abs_mul, abs_of_pos hfb, abs_of_pos hden1]
  have hlb_le : lb ≤ res := by
    rw [hres_eq]
    dsimp [lb]
    have hnum : 0 ≤ f * b₃ * |Δz| := by positivity
    have hden_le : z * (z + Δz) ≤ z * (z + |Δz|) := by
      have : Δz ≤ |Δz| := le_abs_self Δz
      nlinarith
    exact div_le_div_of_nonneg_left hnum hden1 hden_le
  refine ⟨hres_eq, hlb_le, ?_⟩
  intro hsep
  have hlt : 2 * σu < lb := by
    dsimp [lb]
    rw [lt_div_iff₀ hden2]
    exact hsep
  linarith

end Formal.Geometry.MarkerEpipolar
