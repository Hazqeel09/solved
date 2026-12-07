import Mathlib
import Formal.Geometry.Kissing.KissingSector
import Formal.Geometry.Kissing.KissingDelsarte

/-!
# Kissing numbers in dimensions 1, 2 and 3

A *kissing set* in a real inner product space is a finite set of unit vectors with pairwise
distances at least `1` (pairwise angles at least `60°`).  This module proves

* `d = 1`: every kissing set has at most `2` elements, and `2` is attained
  (`kissing_le_two`, `kissing_attained_two`, `kissing_number_one`);
* `d = 2`: at most `6`, attained (`kissing_le_six`, `kissing_attained_six`, `kissing_number_two`);
* `d = 3`: `12` is attained (`kissing_attained_twelve`, the cuboctahedron); every kissing set has
  at most `13` elements (`kissing_le_thirteen`, a Delsarte LP bound with the addition theorem for
  degrees `1..5` as generated polynomial identities, `KissingHarmonics` / `KissingDelsarte`) and at
  most `14` (`kissing_le_fourteen`, a solid-angle bound, `KissingSector`).  The sharp upper bound `12`
  (Schütte--van der Waerden) is proved in `KissingTwelve` (`kissing_le_twelve`,
  `kissing_number_three`), which imports this module.

The `kissing_hyp_*` theorems are in the form of the hypothesis `hγ` of
`indeg_le_of_kissing` (`Formal.Stats.NoiseConfounding`); the module
`Formal.Stats.NoiseConfounding.KissingBridge` applies them.
-/

open Module

namespace Formal.Geometry.Kissing

open Classical

section Basic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A finite set of unit vectors with pairwise distances at least `1`. -/
def IsKissingSet (S : Finset E) : Prop :=
  (∀ u ∈ S, ‖u‖ = 1) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖

theorem IsKissingSet.image (e : E ≃ₗᵢ[ℝ] F) {S : Finset E} (h : IsKissingSet S) :
    IsKissingSet (S.image e) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    rw [e.norm_map]; exact h.1 a ha
  · intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    have hab : a ≠ b := fun h' => huv (by rw [h'])
    rw [← map_sub, e.norm_map]; exact h.2 a ha b hb hab

theorem IsKissingSet.card_image (e : E ≃ₗᵢ[ℝ] F) (S : Finset E) :
    (S.image e).card = S.card := Finset.card_image_of_injective _ e.injective

/-- Transfer of the kissing upper bound along a linear isometry. -/
theorem kissing_le_of_isometry (e : E ≃ₗᵢ[ℝ] F) {γ : ℕ}
    (hF : ∀ S : Finset F, IsKissingSet S → S.card ≤ γ) :
    ∀ S : Finset E, IsKissingSet S → S.card ≤ γ := by
  intro S hS
  rw [← IsKissingSet.card_image e S]
  exact hF _ (hS.image e)

/-- Transfer of attainment along a linear isometry. -/
theorem kissing_attained_of_isometry (e : E ≃ₗᵢ[ℝ] F) {γ : ℕ}
    (hE : ∃ S : Finset E, IsKissingSet S ∧ S.card = γ) :
    ∃ S : Finset F, IsKissingSet S ∧ S.card = γ := by
  obtain ⟨S, hS, hc⟩ := hE
  exact ⟨S.image e, hS.image e, by rw [IsKissingSet.card_image, hc]⟩

/-- Any `d`-dimensional real inner product space is linearly isometric to `ℝ^d`. -/
noncomputable def isometryEuclidean [FiniteDimensional ℝ E] {d : ℕ} (hd : finrank ℝ E = d) :
    E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr

end Basic

/-! ### Dimension 1 -/

section One

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem kissing_le_two (hd : finrank ℝ E = 1) (S : Finset E) (hS : IsKissingSet S) :
    S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
  · simp
  have hn : u0 ≠ 0 := by
    intro h; have := hS.1 u0 hu0; rw [h] at this; simp at this
  have hall := (finrank_eq_one_iff_of_nonzero' u0 hn).1 hd
  have hsub : S ⊆ {u0, -u0} := by
    intro w hw
    obtain ⟨c, rfl⟩ := hall w
    have h1 := hS.1 _ hw
    have h0 := hS.1 _ hu0
    rw [norm_smul, h0, mul_one, Real.norm_eq_abs] at h1
    rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem kissing_attained_two (hd : finrank ℝ E = 1) :
    ∃ S : Finset E, IsKissingSet S ∧ S.card = 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hd]; norm_num)
  obtain ⟨u, hu⟩ := exists_norm_eq E (zero_le_one' ℝ)
  have hn : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have hne : u ≠ -u := by
    intro h
    have : (2 : ℝ) • u = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
    exact hn ((smul_eq_zero.1 this).resolve_left (by norm_num))
  refine ⟨{u, -u}, ⟨?_, ?_⟩, Finset.card_pair hne⟩
  · intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hu
    · rw [Finset.mem_singleton] at hw; subst hw; simpa using hu
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · have : a - -a = (2 : ℝ) • a := by rw [two_smul]; abel
      rw [this, norm_smul, hu]; norm_num
    · have : -b - b = (-2 : ℝ) • b := by rw [neg_smul, two_smul]; abel
      rw [this, norm_smul, hu]; norm_num
    · exact absurd rfl hab

end One

/-! ### Dimension 2 -/

section Two

/-- Bucket index of the argument of `z` among six arcs of length `π/3`. -/
noncomputable def argBucket (z : ℂ) : ℕ := ⌈3 * (Complex.arg z + Real.pi) / Real.pi⌉₊ - 1

theorem argBucket_lt (z : ℂ) : argBucket z < 6 := by
  have hpi := Real.pi_pos
  have h1 := Complex.arg_le_pi z
  have h2 : 3 * (Complex.arg z + Real.pi) / Real.pi ≤ 6 := by
    rw [div_le_iff₀ hpi]; nlinarith
  have : ⌈3 * (Complex.arg z + Real.pi) / Real.pi⌉₊ ≤ 6 := by
    have := Nat.ceil_le_ceil h2
    simpa using this
  unfold argBucket; omega

theorem argBucket_close {z w : ℂ} (h : argBucket z = argBucket w) :
    |Complex.arg z - Complex.arg w| < Real.pi / 3 := by
  have hpi := Real.pi_pos
  set x := 3 * (Complex.arg z + Real.pi) / Real.pi with hx
  set y := 3 * (Complex.arg w + Real.pi) / Real.pi with hy
  have hxpos : 0 < x := by
    have := Complex.neg_pi_lt_arg z
    rw [hx]; apply div_pos <;> linarith
  have hypos : 0 < y := by
    have := Complex.neg_pi_lt_arg w
    rw [hy]; apply div_pos <;> linarith
  have hcx : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hxpos
  have hcy : 0 < ⌈y⌉₊ := Nat.ceil_pos.2 hypos
  have h' : ⌈x⌉₊ - 1 = ⌈y⌉₊ - 1 := h
  have hceq : ⌈x⌉₊ = ⌈y⌉₊ := by omega
  have h1 := Nat.ceil_lt_add_one hxpos.le
  have h2 := Nat.ceil_lt_add_one hypos.le
  have h3 := Nat.le_ceil x
  have h4 := Nat.le_ceil y
  rw [hceq] at h1 h3
  have hxy : |x - y| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have : Complex.arg z - Complex.arg w = (x - y) * (Real.pi / 3) := by
    rw [hx, hy]; field_simp; ring
  rw [this, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 3)]
  calc |x - y| * (Real.pi / 3) < 1 * (Real.pi / 3) := by gcongr
    _ = _ := one_mul _

theorem norm_sub_sq_unit {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z - w‖ ^ 2 = 2 - 2 * Real.cos (Complex.arg z - Complex.arg w) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  have c1 := Complex.cos_arg hz0
  have s1 := Complex.sin_arg z
  have c2 := Complex.cos_arg hw0
  have s2 := Complex.sin_arg w
  rw [hz, div_one] at c1 s1
  rw [hw, div_one] at c2 s2
  have n1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply, hz] at this; nlinarith
  have n2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply, hw] at this; nlinarith
  rw [Real.cos_sub, c1, c2, s1, s2, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  nlinarith

theorem kissing_le_six_complex (S : Finset ℂ) (hS : IsKissingSet S) : S.card ≤ 6 := by
  by_contra hlt
  push Not at hlt
  have hmaps : ∀ z ∈ S, argBucket z ∈ Finset.range 6 := fun z _ =>
    Finset.mem_range.2 (argBucket_lt z)
  have hcard : (Finset.range 6).card < S.card := by simpa using hlt
  obtain ⟨z, hz, w, hw, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hclose := argBucket_close heq
  have hd := hS.2 z hz w hw hne
  have hsq := norm_sub_sq_unit (hS.1 z hz) (hS.1 w hw)
  have hcos : (1 : ℝ) / 2 < Real.cos (Complex.arg z - Complex.arg w) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hclose
  nlinarith

/-- The six sixth roots of unity, written in coordinates. -/
noncomputable def hexPts : Finset ℂ :=
  {1, -1, ⟨1 / 2, √3 / 2⟩, ⟨1 / 2, -(√3 / 2)⟩, ⟨-(1 / 2), √3 / 2⟩, ⟨-(1 / 2), -(√3 / 2)⟩}

theorem hexPts_kissing : IsKissingSet hexPts := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have key : ∀ z : ℂ, 1 ≤ z.re ^ 2 + z.im ^ 2 → 1 ≤ ‖z‖ := by
    intro z hz
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  refine ⟨?_, ?_⟩
  · intro u hu
    have : ‖u‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [hexPts, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im] <;> nlinarith
    nlinarith [norm_nonneg u]
  · intro u hu v hv huv
    simp only [hexPts, Finset.mem_insert, Finset.mem_singleton] at hu hv
    apply key
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl huv |
        (simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          Complex.neg_re, Complex.neg_im]; nlinarith)

theorem hexPts_card : hexPts.card = 6 := by
  have h3pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  unfold hexPts
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    repeat' apply And.intro
  all_goals
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im] at h1 h2
    revert h1 h2
    first | (norm_num; done) | (norm_num; linarith)

/-- **Kissing number in dimension 2 (upper bound).** -/
theorem kissing_le_six {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hd : finrank ℝ E = 2) (S : Finset E) (hS : IsKissingSet S) : S.card ≤ 6 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  let e : E ≃ₗᵢ[ℝ] ℂ :=
    (isometryEuclidean hd).trans Complex.orthonormalBasisOneI.repr.symm
  exact kissing_le_of_isometry e (fun S hS => kissing_le_six_complex S hS) S hS

/-- **Kissing number in dimension 2 (attainment).** -/
theorem kissing_attained_six {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hd : finrank ℝ E = 2) : ∃ S : Finset E, IsKissingSet S ∧ S.card = 6 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  let e : E ≃ₗᵢ[ℝ] ℂ :=
    (isometryEuclidean hd).trans Complex.orthonormalBasisOneI.repr.symm
  exact kissing_attained_of_isometry e.symm ⟨hexPts, hexPts_kissing, hexPts_card⟩

end Two

/-! ### Dimension 3: attainment of `12` (the cuboctahedron) -/

section Three

/-- Integer vectors `(a,b,c) ∈ {-1,0,1}³` with `a²+b²+c² = 2` (the `12` vectors `(±1,±1,0)` and
permutations). -/
def cuboInt : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.Icc (-1 : ℤ) 1) ×ˢ (Finset.Icc (-1 : ℤ) 1) ×ˢ (Finset.Icc (-1 : ℤ) 1)).filter
    fun p => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 2

theorem cuboInt_card : cuboInt.card = 12 := by decide +kernel

theorem cuboInt_sep : ∀ p ∈ cuboInt, ∀ q ∈ cuboInt, p ≠ q →
    2 ≤ (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2 := by decide +kernel

/-- The normalized vector `(a,b,c)/√2`. -/
noncomputable def cuboVec (p : ℤ × ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  (√2)⁻¹ • !₂[(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

theorem norm_sq_vec3 (a b c : ℝ) : ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
    a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

theorem cuboVec_injective : Function.Injective cuboVec := by
  intro p q h
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h' := congrArg (fun v => √2 • v) h
  simp only [cuboVec, smul_smul, mul_inv_cancel₀ h2.ne', one_smul] at h'
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
  simp at e0 e1 e2
  exact Prod.ext e0 (Prod.ext e1 e2)

theorem cuboVec_norm_sub_sq (p q : ℤ × ℤ × ℤ) :
    ‖cuboVec p - cuboVec q‖ ^ 2 =
      (((p.1 - q.1 : ℤ) : ℝ) ^ 2 + ((p.2.1 - q.2.1 : ℤ) : ℝ) ^ 2 + ((p.2.2 - q.2.2 : ℤ) : ℝ) ^ 2)
        / 2 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have : cuboVec p - cuboVec q = (√2)⁻¹ • !₂[(((p.1 - q.1 : ℤ)) : ℝ), (((p.2.1 - q.2.1 : ℤ)) : ℝ),
      (((p.2.2 - q.2.2 : ℤ)) : ℝ)] := by
    ext i; fin_cases i <;> simp [cuboVec] <;> ring
  rw [this, norm_smul, mul_pow, norm_sq_vec3, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by norm_num)]
  ring

theorem cubo_kissing : IsKissingSet (cuboInt.image cuboVec) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
    have hp' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 2 := (Finset.mem_filter.1 hp).2
    have h0 := cuboVec_norm_sub_sq p 0
    have h1 : cuboVec (0 : ℤ × ℤ × ℤ) = 0 := by
      ext i; fin_cases i <;> simp [cuboVec]
    rw [h1, sub_zero] at h0
    have hp'' : (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 = 2 := by exact_mod_cast hp'
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h0
    have : ‖cuboVec p‖ ^ 2 = 1 := by rw [h0]; linarith
    nlinarith [norm_nonneg (cuboVec p)]
  · intro u hu v hv huv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
    have hpq : p ≠ q := fun h => huv (by rw [h])
    have h := cuboInt_sep p hp q hq hpq
    have h' : (2 : ℝ) ≤ (((p.1 - q.1 : ℤ) : ℝ) ^ 2 + ((p.2.1 - q.2.1 : ℤ) : ℝ) ^ 2 +
        ((p.2.2 - q.2.2 : ℤ) : ℝ) ^ 2) := by exact_mod_cast h
    have := cuboVec_norm_sub_sq p q
    nlinarith [norm_nonneg (cuboVec p - cuboVec q)]

theorem cubo_card : (cuboInt.image cuboVec).card = 12 := by
  rw [Finset.card_image_of_injective _ cuboVec_injective, cuboInt_card]

/-- **Kissing number in dimension 3 (attainment of `12`).** -/
theorem kissing_attained_twelve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hd : finrank ℝ E = 3) : ∃ S : Finset E, IsKissingSet S ∧ S.card = 12 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  exact kissing_attained_of_isometry (isometryEuclidean hd).symm ⟨_, cubo_kissing, cubo_card⟩

end Three

/-- **Kissing number in dimension 3 (upper bound `14`).** The sharp value is `12`; see the module
docstring. -/
theorem kissing_le_fourteen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hd : finrank ℝ E = 3) (S : Finset E) (hS : IsKissingSet S) : S.card ≤ 14 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  exact kissing_le_of_isometry (isometryEuclidean hd)
    (fun S hS => KissingSector.card_le_fourteen S hS.1 hS.2) S hS

/-- **Kissing number in dimension 3 (Delsarte upper bound `13`).** -/
theorem kissing_le_thirteen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hd : finrank ℝ E = 3) (S : Finset E) (hS : IsKissingSet S) : S.card ≤ 13 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  exact kissing_le_of_isometry (isometryEuclidean hd)
    (fun S hS => KissingDelsarte.card_le_thirteen S hS.1 hS.2) S hS

section Exact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The kissing number of a `1`-dimensional space is exactly `2`. -/
theorem kissing_number_one (hd : finrank ℝ E = 1) :
    IsGreatest {n | ∃ S : Finset E, IsKissingSet S ∧ S.card = n} 2 :=
  ⟨kissing_attained_two hd, by
    rintro n ⟨S, hS, rfl⟩; exact kissing_le_two hd S hS⟩

/-- The kissing number of a `2`-dimensional space is exactly `6`. -/
theorem kissing_number_two (hd : finrank ℝ E = 2) :
    IsGreatest {n | ∃ S : Finset E, IsKissingSet S ∧ S.card = n} 6 :=
  ⟨kissing_attained_six hd, by
    rintro n ⟨S, hS, rfl⟩; exact kissing_le_six hd S hS⟩

/-- In a `3`-dimensional space the kissing number lies in `[12, 13]` (the exact value is `12`,
Schütte--van der Waerden, proved as `kissing_number_three` in `KissingTwelve`; this module proves only `12 ≤ γ₃ ≤ 13`). -/
theorem kissing_number_three_mem_Icc (hd : finrank ℝ E = 3) :
    (∃ S : Finset E, IsKissingSet S ∧ S.card = 12) ∧
      ∀ S : Finset E, IsKissingSet S → S.card ≤ 13 :=
  ⟨kissing_attained_twelve hd, fun S hS => kissing_le_thirteen hd S hS⟩

/-- Hypothesis of `indeg_le_of_kissing` with the sharp constant `γ₁ = 2`. -/
theorem kissing_hyp_1 (hd : finrank ℝ E = 1) :
    ∀ S : Finset E, (∀ u ∈ S, ‖u‖ = 1) → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) →
      S.card ≤ 2 := fun S h1 h2 => kissing_le_two hd S ⟨h1, h2⟩

/-- Hypothesis of `indeg_le_of_kissing` with the sharp constant `γ₂ = 6`. -/
theorem kissing_hyp_2 (hd : finrank ℝ E = 2) :
    ∀ S : Finset E, (∀ u ∈ S, ‖u‖ = 1) → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) →
      S.card ≤ 6 := fun S h1 h2 => kissing_le_six hd S ⟨h1, h2⟩

/-- Hypothesis of `indeg_le_of_kissing` with `γ = 14` in dimension `3` (the sharp constant `12`
is `kissing_hyp_3` in `KissingTwelve`; `14` improves on the volume bound `3^3 = 27`). -/
theorem kissing_hyp_3_fourteen (hd : finrank ℝ E = 3) :
    ∀ S : Finset E, (∀ u ∈ S, ‖u‖ = 1) → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) →
      S.card ≤ 14 := fun S h1 h2 => kissing_le_fourteen hd S ⟨h1, h2⟩

/-- Hypothesis of `indeg_le_of_kissing` with `γ = 13` in dimension `3`. -/
theorem kissing_hyp_3_thirteen (hd : finrank ℝ E = 3) :
    ∀ S : Finset E, (∀ u ∈ S, ‖u‖ = 1) → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) →
      S.card ≤ 13 := fun S h1 h2 => kissing_le_thirteen hd S ⟨h1, h2⟩

end Exact

end Formal.Geometry.Kissing
