import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Rigid Marker-Constellation Identifiability and Epipolar Ghost Elimination Barriers

Five exact discrete- and projective-geometry theorems for noisy rigid constellations and
multi-view stereo correspondence:
1. `edge_length_perturb`: Under bounded per-point 3D localization noise `‖p̂ᵢ - pᵢ‖ ≤ ε`, every
   measured pairwise distance satisfies `|‖p̂ᵢ - p̂ⱼ‖ - ‖pᵢ - pⱼ‖| ≤ 2 ε`.
2. `constellation_ident`: If distinct pairwise edge lengths separate by `Δ_min = d₂ - d₁ > 4 ε`,
   measured lengths preserve strict order `d̂₁ < d̂₂` (zero permutation/yaw-flip ambiguity);
   conversely, `d₂ - d₁ ≤ 4 ε` admits an exact adversarial swap witness `d̂₁ ≥ d̂₂`.
3. `altitude_orient_wall`: For a triangle of signed altitude `h > 0` above a base edge with foot
   parameter `t ∈ [0, 1]`, bounded vertex perturbations `|δᵢ| ≤ ε` strictly preserve signed
   orientation iff `2 ε < h` (`ε < h / 2`), whereas `h / 2 ≤ ε` admits an exact sign collapse.
4. `epipolar_ghost_ceil`: For `K ≥ 1` targets across rectified image height `H > 0` with
   epipolar band half-width `δ_y > 0`, per-target expected ghost count `(K - 1) * min 1 (2 δ_y / H)`
   is bounded by `2 (K - 1) δ_y / H`, and total expected ghosts scale quadratically as
   `≤ 2 K (K - 1) δ_y / H`.
5. `third_view_reproj_lb`: A depth-offset ghost at `z + Δz > 0` (`Δz ≠ 0`) produces exact
   third-view parallax `|f b₃ / z - f b₃ / (z + Δz)| = f b₃ |Δz| / (z (z + Δz)) ≥ f b₃ |Δz| / (z (z + |Δz|))`,
   strictly separating ghosts above `2 σ_u` whenever `2 σ_u z (z + |Δz|) < f b₃ |Δz|`.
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

/-- **Theorem 2 (Permutation-Free Unique Constellation Identifiability & `4 ε` Sharpness).**
(a) If `4 * ε < d₂ - d₁` (`ε ≥ 0`), then ANY noisy measurements `|e₁ - d₁| ≤ 2 ε`,
    `|e₂ - d₂| ≤ 2 ε` preserve strict ordering `e₁ < e₂`.
(b) Conversely, if `d₂ - d₁ ≤ 4 * ε`, there exist admissible noisy measurements `e₁, e₂`
    within `2 ε` of `d₁, d₂` satisfying `e₂ ≤ e₁` (exact permutation swap witness). -/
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

/-- **Theorem 4 (Rectified Stereo Epipolar Ghost-Pair Quadratic Ceiling).**
For `K ≥ 1` targets over image height `H > 0` with epipolar tolerance `δ_y > 0`:
per-target expected ghosts `g₁ = (K - 1) * min 1 (2 δ_y / H)` and total expected ghost pairs
`G = K * g₁` satisfy `0 ≤ g₁ ≤ 2 * (K - 1) * δ_y / H` and `G ≤ 2 * K * (K - 1) * δ_y / H`. -/
theorem epipolar_ghost_ceil {K : ℕ} (hK : 1 ≤ K) {H δy : ℝ} (hH : 0 < H) (hδ : 0 < δy) :
    let p : ℝ := min 1 (2 * δy / H)
    let g1 : ℝ := ((K - 1 : ℕ) : ℝ) * p
    let G : ℝ := (K : ℝ) * g1
    0 ≤ g1 ∧ g1 ≤ 2 * ((K - 1 : ℕ) : ℝ) * δy / H ∧
      G ≤ 2 * (K : ℝ) * ((K - 1 : ℕ) : ℝ) * δy / H := by
  intro p g1 G
  have hKm1 : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hKpos : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hp0 : 0 ≤ p := le_min (by norm_num) (by positivity)
  have hp_le : p ≤ 2 * δy / H := min_le_right _ _
  have hg1_nn : 0 ≤ g1 := mul_nonneg hKm1 hp0
  have hg1_le : g1 ≤ 2 * ((K - 1 : ℕ) : ℝ) * δy / H := by
    dsimp [g1]
    have h1 := mul_le_mul_of_nonneg_left hp_le hKm1
    have h2 : ((K - 1 : ℕ) : ℝ) * (2 * δy / H) = 2 * ((K - 1 : ℕ) : ℝ) * δy / H := by ring
    linarith
  have hG_le : G ≤ 2 * (K : ℝ) * ((K - 1 : ℕ) : ℝ) * δy / H := by
    dsimp [G]
    have h1 := mul_le_mul_of_nonneg_left hg1_le hKpos
    have h2 : (K : ℝ) * (2 * ((K - 1 : ℕ) : ℝ) * δy / H) =
        2 * (K : ℝ) * ((K - 1 : ℕ) : ℝ) * δy / H := by ring
    linarith
  have _ := hK
  exact ⟨hg1_nn, hg1_le, hG_le⟩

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
