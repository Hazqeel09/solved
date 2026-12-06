import Mathlib
import Formal.Physics.OptTransport

/-!
# Strong Kantorovich duality for finite discrete optimal transport, and Sinkhorn scaling

This module complements `Formal.Physics.OptTransport`.

**Part A (strong duality, no duality gap).**  For nonnegative marginals `a : Fin m → ℝ`,
`b : Fin n → ℝ` with `∑ a = ∑ b` and any real cost matrix `C`:
* the transport LP `min {⟨π, C⟩ : π ≥ 0, π 1 = a, πᵀ 1 = b}` attains its minimum `c*`
  (compactness of the transport polytope);
* the supremum of the dual values `∑ a u + ∑ b v` over `u i + v j ≤ C i j` equals `c*`.

The dual supremum is proved by a separating-hyperplane argument (Farkas' lemma): the conic
image `{(π 1, πᵀ 1, ⟨π, C⟩) : π ≥ 0}` is shown closed (the first block of coordinates sums to the
total mass, which bounds `π` on bounded pieces), and Hahn–Banach separation
(`geometric_hahn_banach_closed_point`) yields near-optimal dual potentials.
Mathlib has no general LP duality theorem; none is used.

**Part B (Sinkhorn scaling).**  The Sinkhorn iteration for the entropic problem with Gibbs
kernel `K i j = exp (-C i j / ε)` is defined, and the following is proved: each half-step
enforces one marginal exactly; the plan `diag u * K * diag v` attached to a fixed point of both
half-steps is a coupling of the Gibbs form `a_i b_j exp ((α_i + β_j - C_ij) / ε)`, with
`α_i = ε log (u_i / a_i)`, `β_j = ε log (v_j / b_j)`.  Convergence of the iteration is *not*
formalized.
-/

open scoped BigOperators
open Finset

namespace Formal.Physics.OptTransportDuality

/-- `π` is a transport plan with marginals `a` (rows) and `b` (columns). -/
def IsCoupling {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (π : Fin m → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = a i) ∧ (∀ j, ∑ i, π i j = b j)

/-- Transport cost `⟨π, C⟩`. -/
def cost {m n : ℕ} (C : Fin m → Fin n → ℝ) (π : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, π i j * C i j

/-- Dual value `∑ a_i u_i + ∑ b_j v_j`. -/
def dualVal {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) : ℝ :=
  (∑ i, a i * u i) + ∑ j, b j * v j

/-- Dual feasibility `u i + v j ≤ C i j`. -/
def DualFeasible {m n : ℕ} (C : Fin m → Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) : Prop :=
  ∀ i j, u i + v j ≤ C i j

/-- Weak duality (restated for the definitions above). -/
lemma weak_duality {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ} {C : Fin m → Fin n → ℝ}
    {π : Fin m → Fin n → ℝ} (hπ : IsCoupling a b π) {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hd : DualFeasible C u v) : dualVal a b u v ≤ cost C π := by
  obtain ⟨hnn, hrow, hcol⟩ := hπ
  have h1 : ∑ i, a i * u i = ∑ i, ∑ j, π i j * u i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hrow i, Finset.sum_mul]
  have h2 : ∑ j, b j * v j = ∑ i, ∑ j, π i j * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hcol j, Finset.sum_mul]
  unfold dualVal cost
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by nlinarith [hnn i j, hd i j]

/-! ### Compactness of the transport polytope and attainment of the primal minimum -/

lemma continuous_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    Continuous fun π : Fin m → Fin n → ℝ => π i j :=
  (continuous_apply j).comp (continuous_apply i)

lemma isCompact_coupling {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    IsCompact {π : Fin m → Fin n → ℝ | IsCoupling a b π} := by
  have hclosed : IsClosed {π : Fin m → Fin n → ℝ | IsCoupling a b π} := by
    have e : {π : Fin m → Fin n → ℝ | IsCoupling a b π} =
        (⋂ i, ⋂ j, {π : Fin m → Fin n → ℝ | 0 ≤ π i j}) ∩
          ((⋂ i, {π : Fin m → Fin n → ℝ | ∑ j, π i j = a i}) ∩
            ⋂ j, {π : Fin m → Fin n → ℝ | ∑ i, π i j = b j}) := by
      ext π; simp [IsCoupling]
    rw [e]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
      (IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun j => ?_))
    · exact isClosed_le continuous_const (continuous_entry i j)
    · exact isClosed_eq (continuous_finsetSum _ fun j _ =>
        continuous_entry i j) continuous_const
    · exact isClosed_eq (continuous_finsetSum _ fun i _ =>
        continuous_entry i j) continuous_const
  have hbox : IsCompact (Set.pi Set.univ fun i : Fin m =>
      Set.pi Set.univ fun j : Fin n => Set.Icc (0 : ℝ) (a i)) :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc
  refine hbox.of_isClosed_subset hclosed ?_
  intro π hπ i _ j _
  obtain ⟨hnn, hrow, _⟩ := hπ
  refine ⟨hnn i j, ?_⟩
  rw [← hrow i]
  exact Finset.single_le_sum (f := fun j' => π i j') (fun j' _ => hnn i j') (Finset.mem_univ j)

lemma continuous_cost {m n : ℕ} (C : Fin m → Fin n → ℝ) :
    Continuous (cost C) := by
  unfold cost
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_entry i j).mul continuous_const

/-- A coupling exists when `a, b ≥ 0` and `∑ a = ∑ b`: the product plan `a_i b_j / ∑ b`. -/
lemma exists_coupling {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hs : ∑ i, a i = ∑ j, b j) :
    ∃ π, IsCoupling a b π := by
  by_cases h0 : ∑ j, b j = 0
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun i => ?_, fun j => ?_⟩
    · have : a i = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp (hs.trans h0) i
          (Finset.mem_univ i)
        exact this
      simp [this]
    · have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hb j)).mp h0 j (Finset.mem_univ j)
      simp [this]
  · refine ⟨fun i j => a i * b j / ∑ j', b j',
      fun i j => div_nonneg (mul_nonneg (ha i) (hb j)) (Finset.sum_nonneg fun j _ => hb j),
      fun i => ?_, fun j => ?_⟩
    · rw [← Finset.sum_div, ← Finset.mul_sum]; field_simp
    · rw [← Finset.sum_div, ← Finset.sum_mul, hs]; field_simp

/-- **Primal attainment**: the transport LP has an optimal plan. -/
theorem exists_optimal_coupling {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    (C : Fin m → Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hs : ∑ i, a i = ∑ j, b j) :
    ∃ π, IsCoupling a b π ∧ ∀ π', IsCoupling a b π' → cost C π ≤ cost C π' := by
  obtain ⟨π0, h0⟩ := exists_coupling ha hb hs
  obtain ⟨π, hπ, hmin⟩ := (isCompact_coupling (b := b) ha).exists_isMinOn ⟨π0, h0⟩
    (continuous_cost C).continuousOn
  exact ⟨π, hπ, fun π' h' => hmin h'⟩

/-! ### Separation: the conic image of the nonnegative orthant is closed -/

/-- Index set of the coordinates `(row sums, column sums, cost)`. -/
abbrev Idx (m n : ℕ) := Fin m ⊕ (Fin n ⊕ Unit)

/-- The linear map `π ↦ (π 1, πᵀ 1, ⟨π, C⟩)`. -/
def Tmap {m n : ℕ} (C : Fin m → Fin n → ℝ) (π : Fin m → Fin n → ℝ) : Idx m n → ℝ :=
  Sum.elim (fun i => ∑ j, π i j)
    (Sum.elim (fun j => ∑ i, π i j) (fun _ => ∑ i, ∑ j, π i j * C i j))

lemma continuous_Tmap {m n : ℕ} (C : Fin m → Fin n → ℝ) : Continuous (Tmap C) := by
  refine continuous_pi fun k => ?_
  rcases k with i | j | u
  · show Continuous fun π : Fin m → Fin n → ℝ => ∑ j, π i j
    exact continuous_finsetSum _ fun j _ => continuous_entry i j
  · show Continuous fun π : Fin m → Fin n → ℝ => ∑ i, π i j
    exact continuous_finsetSum _ fun i _ => continuous_entry i j
  · show Continuous fun π : Fin m → Fin n → ℝ => ∑ i, ∑ j, π i j * C i j
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_entry i j).mul continuous_const

lemma Tmap_comb {m n : ℕ} (C : Fin m → Fin n → ℝ) (s t : ℝ) (π₁ π₂ : Fin m → Fin n → ℝ) :
    Tmap C (s • π₁ + t • π₂) = s • Tmap C π₁ + t • Tmap C π₂ := by
  ext k
  rcases k with i | j | u
  · simp [Tmap, Finset.sum_add_distrib, Finset.mul_sum]
  · simp [Tmap, Finset.sum_add_distrib, Finset.mul_sum]
  · simp [Tmap, Finset.sum_add_distrib, Finset.mul_sum, add_mul, mul_assoc]

/-- The conic image `S = {T π : π ≥ 0}`. -/
def coneImage {m n : ℕ} (C : Fin m → Fin n → ℝ) : Set (Idx m n → ℝ) :=
  {z | ∃ π : Fin m → Fin n → ℝ, (∀ i j, 0 ≤ π i j) ∧ Tmap C π = z}

lemma convex_coneImage {m n : ℕ} (C : Fin m → Fin n → ℝ) : Convex ℝ (coneImage C) := by
  rintro _ ⟨π₁, h₁, rfl⟩ _ ⟨π₂, h₂, rfl⟩ s t hs ht _
  refine ⟨s • π₁ + t • π₂, fun i j => ?_, Tmap_comb C s t π₁ π₂⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg hs (h₁ i j)) (mul_nonneg ht (h₂ i j))

lemma Tmap_inl_sum {m n : ℕ} (C : Fin m → Fin n → ℝ) (π : Fin m → Fin n → ℝ) :
    ∑ i, Tmap C π (Sum.inl i) = ∑ i, ∑ j, π i j := rfl

lemma isClosed_coneImage {m n : ℕ} (C : Fin m → Fin n → ℝ) : IsClosed (coneImage C) := by
  -- bounded pieces `T '' {π ≥ 0, mass ≤ r}` are compact
  have hpiece : ∀ r : ℝ, IsCompact (Tmap C '' {π : Fin m → Fin n → ℝ |
      (∀ i j, 0 ≤ π i j) ∧ ∑ i, ∑ j, π i j ≤ r}) := by
    intro r
    refine IsCompact.image ?_ (continuous_Tmap C)
    have hclosed : IsClosed {π : Fin m → Fin n → ℝ |
        (∀ i j, 0 ≤ π i j) ∧ ∑ i, ∑ j, π i j ≤ r} := by
      refine IsClosed.inter ?_ ?_
      · have e : {π : Fin m → Fin n → ℝ | ∀ i j, 0 ≤ π i j} =
            ⋂ i, ⋂ j, {π : Fin m → Fin n → ℝ | 0 ≤ π i j} := by ext π; simp
        change IsClosed {π : Fin m → Fin n → ℝ | ∀ i j, 0 ≤ π i j}
        rw [e]
        exact isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le continuous_const (continuous_entry i j)
      · exact isClosed_le (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_entry i j) continuous_const
    have hbox : IsCompact (Set.pi Set.univ fun i : Fin m =>
        Set.pi Set.univ fun j : Fin n => Set.Icc (0 : ℝ) r) :=
      isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc
    refine hbox.of_isClosed_subset hclosed ?_
    intro π hπ i _ j _
    obtain ⟨hnn, hmass⟩ := hπ
    refine ⟨hnn i j, ?_⟩
    have h1 : π i j ≤ ∑ j', π i j' :=
      Finset.single_le_sum (f := fun j' => π i j') (fun j' _ => hnn i j') (Finset.mem_univ j)
    have h2 : ∑ j', π i j' ≤ ∑ i', ∑ j', π i' j' :=
      Finset.single_le_sum (f := fun i' => ∑ j', π i' j')
        (fun i' _ => Finset.sum_nonneg fun j' _ => hnn i' j') (Finset.mem_univ i)
    linarith
  rw [← closure_subset_iff_isClosed]
  intro y hy
  set σ : (Idx m n → ℝ) → ℝ := fun z => ∑ i, z (Sum.inl i) with hσ
  have hσc : Continuous σ :=
    continuous_finsetSum _ fun i _ => continuous_apply _
  set U : Set (Idx m n → ℝ) := {z | σ z < σ y + 1} with hU
  have hUo : IsOpen U := isOpen_lt hσc continuous_const
  have hyU : y ∈ U := by simp [hU]
  have h1 : y ∈ closure (U ∩ coneImage C) := hUo.inter_closure ⟨hyU, hy⟩
  have h2 : U ∩ coneImage C ⊆ Tmap C '' {π : Fin m → Fin n → ℝ |
      (∀ i j, 0 ≤ π i j) ∧ ∑ i, ∑ j, π i j ≤ σ y + 1} := by
    rintro z ⟨hz, π, hπ, rfl⟩
    exact ⟨π, ⟨hπ, le_of_lt hz⟩, rfl⟩
  have h3 := closure_minimal h2 (hpiece (σ y + 1)).isClosed h1
  obtain ⟨π, ⟨hπ, _⟩, rfl⟩ := h3
  exact ⟨π, hπ, rfl⟩

/-! ### Strong duality -/

/-- A continuous linear functional on `Idx m n → ℝ` is `x ↦ ∑ x k * f (single k 1)`. -/
lemma strongDual_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : StrongDual ℝ (ι → ℝ)) (x : ι → ℝ) :
    f x = ∑ k, x k * f (Pi.single k 1) := by
  have := LinearMap.pi_apply_eq_sum_univ (f : (ι → ℝ) →ₗ[ℝ] ℝ) x
  have e : ∀ k : ι, (fun j => if k = j then (1 : ℝ) else 0) = Pi.single k 1 := by
    intro k; ext j; simp [Pi.single_apply, eq_comm]
  simpa [smul_eq_mul, e] using this

/-- **Strong Kantorovich duality for finite discrete optimal transport (no duality gap).**
Let `a, b ≥ 0` with `∑ a = ∑ b` and let `C` be any real cost matrix.  There is an optimal plan
`π*` (minimal cost among all couplings) and, for every `ε > 0`, dual potentials `u, v` with
`u i + v j ≤ C i j` and dual value `> cost π* - ε`.  Together with weak duality
(`weak_duality`) the dual supremum equals the primal minimum `cost π*`. -/
theorem kantorovich_strong_duality {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    (C : Fin m → Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hs : ∑ i, a i = ∑ j, b j) :
    ∃ πs, IsCoupling a b πs ∧ (∀ π', IsCoupling a b π' → cost C πs ≤ cost C π') ∧
      ∀ ε : ℝ, 0 < ε → ∃ (u : Fin m → ℝ) (v : Fin n → ℝ),
        DualFeasible C u v ∧ cost C πs - ε < dualVal a b u v := by
  classical
  obtain ⟨πs, hπs, hmin⟩ := exists_optimal_coupling C ha hb hs
  refine ⟨πs, hπs, hmin, fun ε hε => ?_⟩
  -- the point `w = (a, b, c* - ε)` is not in the cone image
  set w : Idx m n → ℝ := Sum.elim a (Sum.elim b (fun _ => cost C πs - ε)) with hw
  have hwS : w ∉ coneImage C := by
    rintro ⟨π, hπ, hT⟩
    have hrow : ∀ i, ∑ j, π i j = a i := fun i => by
      have := congr_fun hT (Sum.inl i); simpa [Tmap, hw] using this
    have hcol : ∀ j, ∑ i, π i j = b j := fun j => by
      have := congr_fun hT (Sum.inr (Sum.inl j)); simpa [Tmap, hw] using this
    have hc : cost C π = cost C πs - ε := by
      have := congr_fun hT (Sum.inr (Sum.inr ())); simpa [Tmap, hw, cost] using this
    have := hmin π ⟨hπ, hrow, hcol⟩
    linarith
  obtain ⟨f, u0, hS, hw0⟩ :=
    geometric_hahn_banach_closed_point (convex_coneImage C) (isClosed_coneImage C) hwS
  -- 0 ∈ S, so u0 > 0
  have h0S : (0 : Idx m n → ℝ) ∈ coneImage C :=
    ⟨fun _ _ => 0, fun _ _ => le_rfl, by ext k; rcases k with i | j | u <;> simp [Tmap]⟩
  have hu0 : 0 < u0 := by simpa using hS 0 h0S
  -- f ≤ 0 on the cone image
  have hfle : ∀ z ∈ coneImage C, f z ≤ 0 := by
    intro z hz
    by_contra hpos
    push_neg at hpos
    obtain ⟨π, hπ, rfl⟩ := hz
    have hsc : Tmap C ((2 * u0 / f (Tmap C π)) • π) ∈ coneImage C := by
      refine ⟨_, fun i j => ?_, rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hπ i j)
    have key := hS _ hsc
    have hlin : Tmap C ((2 * u0 / f (Tmap C π)) • π) = (2 * u0 / f (Tmap C π)) • Tmap C π := by
      have := Tmap_comb C (2 * u0 / f (Tmap C π)) 0 π π
      simpa using this
    rw [hlin, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hpos)] at key
    linarith
  -- coefficients
  set g : Idx m n → ℝ := fun k => f (Pi.single k 1) with hg
  have hfT : ∀ π : Fin m → Fin n → ℝ, f (Tmap C π) =
      ∑ i, ∑ j, π i j * (g (Sum.inl i) + g (Sum.inr (Sum.inl j)) +
        g (Sum.inr (Sum.inr ())) * C i j) := by
    intro π
    rw [strongDual_apply f]
    simp only [Fintype.sum_sum_type, Tmap, Sum.elim_inl, Sum.elim_inr, hg,
      Finset.univ_unique, Finset.sum_singleton]
    have h1 : ∑ i, (∑ j, π i j) * f (Pi.single (Sum.inl i) 1 : Idx m n → ℝ) =
        ∑ i, ∑ j, π i j * f (Pi.single (Sum.inl i) 1 : Idx m n → ℝ) := by
      simp_rw [Finset.sum_mul]
    have h2 : ∑ j, (∑ i, π i j) * f (Pi.single (Sum.inr (Sum.inl j)) 1 : Idx m n → ℝ) =
        ∑ i, ∑ j, π i j * f (Pi.single (Sum.inr (Sum.inl j)) 1 : Idx m n → ℝ) := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    have h3 : (∑ i, ∑ j, π i j * C i j) * f (Pi.single (Sum.inr (Sum.inr ())) 1 : Idx m n → ℝ) =
        ∑ i, ∑ j, π i j * (f (Pi.single (Sum.inr (Sum.inr ())) 1 : Idx m n → ℝ) * C i j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  set p : Fin m → ℝ := fun i => g (Sum.inl i) with hp
  set q : Fin n → ℝ := fun j => g (Sum.inr (Sum.inl j)) with hq
  set lam : ℝ := g (Sum.inr (Sum.inr ())) with hlam
  -- local inequality p i + q j + lam * C i j ≤ 0
  have hloc : ∀ i₀ j₀, p i₀ + q j₀ + lam * C i₀ j₀ ≤ 0 := by
    intro i₀ j₀
    let π : Fin m → Fin n → ℝ := fun i j => if i = i₀ then (if j = j₀ then 1 else 0) else 0
    have hπ : ∀ i j, 0 ≤ π i j := fun i j => by
      simp only [π]; split_ifs <;> norm_num
    have := hfle _ ⟨π, hπ, rfl⟩
    rw [hfT] at this
    have e : ∑ i, ∑ j, π i j * (p i + q j + lam * C i j) = p i₀ + q j₀ + lam * C i₀ j₀ := by
      simp [π, Finset.sum_ite_eq]
    linarith
  -- f(w)
  have hfw : f w = (∑ i, a i * p i) + (∑ j, b j * q j) + (cost C πs - ε) * lam := by
    rw [strongDual_apply f]
    simp [Fintype.sum_sum_type, hw, hp, hq, hlam, hg]
    ring
  -- f (T πs) ≤ 0
  have hfs : (∑ i, a i * p i) + (∑ j, b j * q j) + cost C πs * lam ≤ 0 := by
    have h := hfle _ ⟨πs, hπs.1, rfl⟩
    rw [hfT] at h
    obtain ⟨_, hrow, hcol⟩ := hπs
    have e : ∑ i, ∑ j, πs i j * (p i + q j + lam * C i j) =
        (∑ i, a i * p i) + (∑ j, b j * q j) + cost C πs * lam := by
      simp only [mul_add, Finset.sum_add_distrib]
      have e1 : ∑ i, ∑ j, πs i j * p i = ∑ i, a i * p i :=
        Finset.sum_congr rfl fun i _ => by rw [← hrow i, Finset.sum_mul]
      have e2 : ∑ i, ∑ j, πs i j * q j = ∑ j, b j * q j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [← hcol j, Finset.sum_mul]
      have e3 : ∑ i, ∑ j, πs i j * (lam * C i j) = cost C πs * lam := by
        unfold cost; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1, e2, e3]
    linarith
  -- lam < 0
  have hlam_neg : lam < 0 := by
    have : 0 < f w := lt_trans hu0 hw0
    rw [hfw] at this
    nlinarith
  set μ : ℝ := -lam with hμ
  have hμpos : 0 < μ := by simp [hμ]; linarith
  refine ⟨fun i => p i / μ, fun j => q j / μ, ?_, ?_⟩
  · intro i j
    have := hloc i j
    rw [← add_div, div_le_iff₀ hμpos]
    nlinarith
  · have hfwpos : 0 < f w := lt_trans hu0 hw0
    rw [hfw] at hfwpos
    unfold dualVal
    have e : (∑ i, a i * (p i / μ)) + ∑ j, b j * (q j / μ) =
        ((∑ i, a i * p i) + ∑ j, b j * q j) / μ := by
      rw [add_div, Finset.sum_div, Finset.sum_div]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, lt_div_iff₀ hμpos]
    nlinarith


/-- **Strong duality, least-upper-bound form.**  Under the hypotheses of
`kantorovich_strong_duality`, the minimal transport cost of an optimal plan `πs` is the least
upper bound of the set of dual values of feasible potentials (attainment of this supremum is not
claimed). -/
theorem kantorovich_strong_duality_isLUB {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    (C : Fin m → Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hs : ∑ i, a i = ∑ j, b j) :
    ∃ πs, IsCoupling a b πs ∧ (∀ π', IsCoupling a b π' → cost C πs ≤ cost C π') ∧
      IsLUB {d : ℝ | ∃ (u : Fin m → ℝ) (v : Fin n → ℝ), DualFeasible C u v ∧
        d = dualVal a b u v} (cost C πs) := by
  obtain ⟨πs, hπs, hmin, hε⟩ := kantorovich_strong_duality C ha hb hs
  refine ⟨πs, hπs, hmin, ⟨?_, ?_⟩⟩
  · rintro d ⟨u, v, hd, rfl⟩
    exact weak_duality hπs hd
  · intro B hB
    by_contra hlt
    push_neg at hlt
    obtain ⟨u, v, hd, hgt⟩ := hε (cost C πs - B) (by linarith)
    have := hB ⟨u, v, hd, rfl⟩
    linarith

/-! ## Part B. Sinkhorn scaling for entropic optimal transport

Notation: `K i j = exp (-C i j / ε)` is the Gibbs kernel, and a scaling pair `(u, v)` defines the
plan `P u v i j = u i * K i j * v j`.  Sinkhorn's iteration alternates the two half-steps
`v ↦ vUpdate u` (matching the column marginal `b`) and `u ↦ uUpdate v` (matching the row
marginal `a`).  Only the structural facts below are formalized; *convergence* of the iteration
(Sinkhorn 1967; Franklin–Lorenz 1989) is not. -/

/-- Gibbs kernel `K i j = exp (-C i j / ε)`. -/
noncomputable def gibbsK {m n : ℕ} (C : Fin m → Fin n → ℝ) (ε : ℝ) (i : Fin m) (j : Fin n) : ℝ :=
  Real.exp (-C i j / ε)

/-- The plan `diag u * K * diag v`. -/
noncomputable def scalePlan {m n : ℕ} (C : Fin m → Fin n → ℝ) (ε : ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) (i : Fin m) (j : Fin n) : ℝ :=
  u i * gibbsK C ε i j * v j

/-- Sinkhorn half-step matching the column marginal: `v j = b j / ∑ i, K i j * u i`. -/
noncomputable def vUpdate {m n : ℕ} (C : Fin m → Fin n → ℝ) (ε : ℝ) (b : Fin n → ℝ)
    (u : Fin m → ℝ) (j : Fin n) : ℝ :=
  b j / ∑ i, gibbsK C ε i j * u i

/-- Sinkhorn half-step matching the row marginal: `u i = a i / ∑ j, K i j * v j`. -/
noncomputable def uUpdate {m n : ℕ} (C : Fin m → Fin n → ℝ) (ε : ℝ) (a : Fin m → ℝ)
    (v : Fin n → ℝ) (i : Fin m) : ℝ :=
  a i / ∑ j, gibbsK C ε i j * v j

lemma gibbsK_pos {m n : ℕ} (C : Fin m → Fin n → ℝ) (ε : ℝ) (i : Fin m) (j : Fin n) :
    0 < gibbsK C ε i j := Real.exp_pos _

/-- After the column half-step the column marginals of the plan are exactly `b`. -/
theorem vUpdate_col_marginal {m n : ℕ} (hm : 0 < m) (C : Fin m → Fin n → ℝ) (ε : ℝ)
    (b : Fin n → ℝ) (u : Fin m → ℝ) (hu : ∀ i, 0 < u i) (j : Fin n) :
    ∑ i, scalePlan C ε u (vUpdate C ε b u) i j = b j := by
  have hpos : 0 < ∑ i, gibbsK C ε i j * u i :=
    Finset.sum_pos (fun i _ => mul_pos (gibbsK_pos C ε i j) (hu i)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  unfold scalePlan vUpdate
  have : ∀ i, u i * gibbsK C ε i j * (b j / ∑ i', gibbsK C ε i' j * u i') =
      (gibbsK C ε i j * u i) * (b j / ∑ i', gibbsK C ε i' j * u i') := fun i => by ring
  simp_rw [this]
  rw [← Finset.sum_mul]
  field_simp

/-- After the row half-step the row marginals of the plan are exactly `a`. -/
theorem uUpdate_row_marginal {m n : ℕ} (hn : 0 < n) (C : Fin m → Fin n → ℝ) (ε : ℝ)
    (a : Fin m → ℝ) (v : Fin n → ℝ) (hv : ∀ j, 0 < v j) (i : Fin m) :
    ∑ j, scalePlan C ε (uUpdate C ε a v) v i j = a i := by
  have hpos : 0 < ∑ j, gibbsK C ε i j * v j :=
    Finset.sum_pos (fun j _ => mul_pos (gibbsK_pos C ε i j) (hv j)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  unfold scalePlan uUpdate
  have : ∀ j, a i / (∑ j', gibbsK C ε i j' * v j') * gibbsK C ε i j * v j =
      (a i / ∑ j', gibbsK C ε i j' * v j') * (gibbsK C ε i j * v j) := fun j => by ring
  simp_rw [this]
  rw [← Finset.mul_sum]
  field_simp

/-- Entropic objective `F_ε π = ⟨C, π⟩ + ε D_KL(π ‖ a ⊗ b)`. -/
noncomputable def entropicObj {m n : ℕ} (C : Fin m → Fin n → ℝ) (ε : ℝ) (a : Fin m → ℝ)
    (b : Fin n → ℝ) (π : Fin m → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, π i j * C i j) +
    ε * Formal.Physics.OptTransport.klDiv (fun z : Fin m × Fin n => π z.1 z.2)
      (fun z : Fin m × Fin n => a z.1 * b z.2)

/-- **Fixed points of the Sinkhorn iteration are entropic-OT optimal.**
Let `a, b > 0`, `ε > 0`, `∑ a = ∑ b`.  If positive scalings `(u, v)` satisfy both half-step
equations `v = vUpdate u` and `u = uUpdate v` (a fixed point of the Sinkhorn iteration), then
`P = diag u * K * diag v` is a coupling of `(a, b)` of the Gibbs form
`P i j = a i * b j * exp ((α i + β j - C i j) / ε)` with `α i = ε log (u i / a i)`,
`β j = ε log (v j / b j)`; and for every coupling `π`,
`F_ε π - F_ε P = ε * D_KL (π ‖ P)`, where `F_ε π = ⟨C, π⟩ + ε D_KL(π ‖ a ⊗ b)`;
and `F_ε P ≤ F_ε π` (so `P` minimises `F_ε` over couplings).  (Here `D_KL = Formal.Physics.OptTransport.klDiv`.) -/
theorem sinkhorn_fixed_point_optimal {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (C : Fin m → Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) (a : Fin m → ℝ) (b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (u : Fin m → ℝ) (v : Fin n → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hvfix : v = vUpdate C ε b u) (hufix : u = uUpdate C ε a v) :
    IsCoupling a b (scalePlan C ε u v) ∧
    (∀ i j, scalePlan C ε u v i j = a i * b j *
      Real.exp ((ε * Real.log (u i / a i) + ε * Real.log (v j / b j) - C i j) / ε)) ∧
    ∀ π : Fin m → Fin n → ℝ, IsCoupling a b π →
      (entropicObj C ε a b π - entropicObj C ε a b (scalePlan C ε u v) =
        ε * Formal.Physics.OptTransport.klDiv (fun z : Fin m × Fin n => π z.1 z.2)
          (fun z : Fin m × Fin n => scalePlan C ε u v z.1 z.2)) ∧
      entropicObj C ε a b (scalePlan C ε u v) ≤ entropicObj C ε a b π := by
  have hcol : ∀ j, ∑ i, scalePlan C ε u v i j = b j := fun j => by
    have := vUpdate_col_marginal hm C ε b u hu j
    rwa [← hvfix] at this
  have hrow : ∀ i, ∑ j, scalePlan C ε u v i j = a i := fun i => by
    have := uUpdate_row_marginal hn C ε a v hv i
    rwa [← hufix] at this
  have hnn : ∀ i j, 0 ≤ scalePlan C ε u v i j := fun i j =>
    (mul_pos (mul_pos (hu i) (gibbsK_pos C ε i j)) (hv j)).le
  have hgibbs : ∀ i j, scalePlan C ε u v i j = a i * b j *
      Real.exp ((ε * Real.log (u i / a i) + ε * Real.log (v j / b j) - C i j) / ε) := by
    intro i j
    have e : (ε * Real.log (u i / a i) + ε * Real.log (v j / b j) - C i j) / ε =
        Real.log (u i / a i) + Real.log (v j / b j) + (-C i j / ε) := by
      field_simp
      ring
    rw [e, Real.exp_add, Real.exp_add, Real.exp_log (div_pos (hu i) (ha i)),
      Real.exp_log (div_pos (hv j) (hb j))]
    have hai := (ha i).ne'
    have hbj := (hb j).ne'
    unfold scalePlan gibbsK
    field_simp
  refine ⟨⟨hnn, hrow, hcol⟩, hgibbs, fun π hπ => ?_⟩
  obtain ⟨hπnn, hπrow, hπcol⟩ := hπ
  have key := (Formal.Physics.OptTransport.sinkhorn_gibbs_optimality a b C
    (fun i => ε * Real.log (u i / a i)) (fun j => ε * Real.log (v j / b j)) hε ha hb
    (scalePlan C ε u v) π hgibbs hπnn hrow hcol hπrow hπcol)
  simpa [entropicObj] using key

end Formal.Physics.OptTransportDuality
