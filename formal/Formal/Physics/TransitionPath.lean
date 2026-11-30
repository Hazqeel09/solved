import Mathlib

/-!
# Discrete Transition Path Theory, Thomson Flux Duality, and Replica-Exchange Barriers

Formalizes the discrete Dirichlet variational principle for the forward committor `q*` on
a reversible Markov network, the Thomson dual variational lower bound on reactive current
via divergence-free unit flows, the cut-set conductance upper bound, the discrete maximum
principle, and the exact Bhattacharyya/Gaussian acceptance ceiling for replica-exchange
(parallel tempering) swaps across temperature gaps.
-/

open scoped BigOperators
open Finset

namespace Formal.Physics.TransitionPath

/-- Discrete Dirichlet energy `E(q) = (1 / 2) ∑_{i,j} c i j * (q i - q j)²`. -/
noncomputable def dirichletEnergy {V : Type*} [Fintype V]
    (c : V → V → ℝ) (q : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, c i j * (q i - q j) ^ 2

/-- Discrete bilinear Dirichlet form `B(f, g) = (1 / 2) ∑_{i,j} c i j * (f i - f j) * (g i - g j)`. -/
noncomputable def dirichletBilin {V : Type*} [Fintype V]
    (c : V → V → ℝ) (f g : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, c i j * (f i - f j) * (g i - g j)

/-- Helper: discrete Green's first identity for symmetric conductances `c i j = c j i`.
`B(f, g) = ∑_i f i * (∑_j c i j * (g i - g j))`. -/
lemma dirichletBilin_eq_sum_laplacian {V : Type*} [Fintype V]
    (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (f g : V → ℝ) :
    dirichletBilin c f g = ∑ i : V, f i * (∑ j : V, c i j * (g i - g j)) := by
  unfold dirichletBilin
  have h1 : ∑ i : V, ∑ j : V, c i j * (f i - f j) * (g i - g j) =
      (∑ i : V, ∑ j : V, c i j * f i * (g i - g j)) -
      (∑ i : V, ∑ j : V, c i j * f j * (g i - g j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ i : V, ∑ j : V, c i j * f j * (g i - g j) =
      -(∑ i : V, ∑ j : V, c i j * f i * (g i - g j)) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]
    ring
  have h3 : ∑ i : V, f i * (∑ j : V, c i j * (g i - g j)) =
      ∑ i : V, ∑ j : V, c i j * f i * (g i - g j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h2, h3]
  ring

/-- **Theorem 1 (Discrete Committor Dirichlet Variational Principle).**
On any finite reversible network (`c i j = c j i ≥ 0`) with reactant set `A` and product
set `B`, if `qStar` is harmonic on `(A ∪ B)ᶜ` and satisfies the boundary conditions
`qStar|_A = 0` and `qStar|_B = 1`, then every function `q` matching those boundary
conditions obeys the exact Pythagorean identity
`E(q) = E(qStar) + E(q - qStar) ≥ E(qStar)`. -/
theorem committor_dirichlet_min {V : Type*} [Fintype V]
    (c : V → V → ℝ) (A B : Finset V)
    (hnn : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (qStar q : V → ℝ)
    (hA_s : ∀ i ∈ A, qStar i = 0) (hB_s : ∀ i ∈ B, qStar i = 1)
    (hharm : ∀ i, i ∉ A → i ∉ B → ∑ j : V, c i j * (qStar i - qStar j) = 0)
    (hA_q : ∀ i ∈ A, q i = 0) (hB_q : ∀ i ∈ B, q i = 1) :
    dirichletEnergy c q = dirichletEnergy c qStar + dirichletEnergy c (fun i => q i - qStar i) ∧
      dirichletEnergy c qStar ≤ dirichletEnergy c q := by
  let h : V → ℝ := fun i => q i - qStar i
  have hcross : dirichletBilin c h qStar = 0 := by
    rw [dirichletBilin_eq_sum_laplacian c hsym h qStar]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hiA : i ∈ A
    · have : h i = 0 := by dsimp [h]; rw [hA_q i hiA, hA_s i hiA, sub_self]
      rw [this, zero_mul]
    · by_cases hiB : i ∈ B
      · have : h i = 0 := by dsimp [h]; rw [hB_q i hiB, hB_s i hiB, sub_self]
        rw [this, zero_mul]
      · rw [hharm i hiA hiB, mul_zero]
  have hpyth : dirichletEnergy c q = dirichletEnergy c qStar + dirichletEnergy c h := by
    have hsplit : dirichletEnergy c q =
        dirichletEnergy c qStar + 2 * dirichletBilin c h qStar + dirichletEnergy c h := by
      unfold dirichletEnergy dirichletBilin
      have hterm : ∀ i j : V,
          c i j * (q i - q j) ^ 2 =
          c i j * (qStar i - qStar j) ^ 2 +
          2 * (c i j * (h i - h j) * (qStar i - qStar j)) +
          c i j * (h i - h j) ^ 2 := fun i j => by
        dsimp [h]; ring
      have hsum : ∑ i : V, ∑ j : V, c i j * (q i - q j) ^ 2 =
          (∑ i : V, ∑ j : V, c i j * (qStar i - qStar j) ^ 2) +
          2 * (∑ i : V, ∑ j : V, c i j * (h i - h j) * (qStar i - qStar j)) +
          (∑ i : V, ∑ j : V, c i j * (h i - h j) ^ 2) := by
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    linarith
  have hEh_nn : 0 ≤ dirichletEnergy c h := by
    unfold dirichletEnergy
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (sq_nonneg _))
  exact ⟨hpyth, by linarith⟩

/-- **Theorem 2 (Thomson Dual Variational Lower Bound on Reactive Flux).**
For any symmetric non-negative conductances `c`, any antisymmetric flow `f i j = -f j i`
supported on edges with `c i j > 0` that is divergence-free outside `A ∪ B` and delivers
total inflow `∑_{i ∈ B} ∑_j f j i = 1` into `B`, and any potential `q` with `q|_A = 0` and
`q|_B = 1`, Cauchy–Schwarz yields
`1 ≤ dirichletEnergy c q * ((1 / 2) ∑_{i,j} (if c i j > 0 then (f i j)² / c i j else 0))`.
Thus the inverse flow energy is a universal lower bound on the reactive flux `E(qStar)`. -/
theorem thomson_dual_flux_lower {V : Type*} [Fintype V]
    (c f : V → V → ℝ) (A B : Finset V)
    (hnn : ∀ i j, 0 ≤ c i j) (_hsym : ∀ i j, c i j = c j i)
    (hanti : ∀ i j, f i j = -f j i)
    (hsupp : ∀ i j, c i j = 0 → f i j = 0)
    (hdiv : ∀ i, i ∉ A → i ∉ B → ∑ j : V, f j i = 0)
    (hinflow : ∑ i ∈ B, ∑ j : V, f j i = 1)
    (q : V → ℝ) (hA : ∀ i ∈ A, q i = 0) (hB : ∀ i ∈ B, q i = 1) :
    1 ≤ dirichletEnergy c q *
      ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (if 0 < c i j then (f i j) ^ 2 / c i j else 0)) := by
  classical
  -- Step 1: exact integration by parts: (1/2) ∑_{i,j} f i j * (q j - q i) = 1
  have hwork : (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, f i j * (q j - q i) = 1 := by
    have h1 : ∑ i : V, ∑ j : V, f i j * (q j - q i) =
        (∑ i : V, ∑ j : V, f i j * q j) - (∑ i : V, ∑ j : V, f i j * q i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h2 : ∑ i : V, ∑ j : V, f i j * q i = -(∑ i : V, ∑ j : V, f i j * q j) := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hanti j i]; ring
    have h3 : ∑ i : V, ∑ j : V, f i j * q j = ∑ j : V, q j * (∑ i : V, f i j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h4 : ∑ j : V, q j * (∑ i : V, f i j) = ∑ j ∈ B, ∑ i : V, f i j := by
      calc
        ∑ j : V, q j * (∑ i : V, f i j)
            = ∑ j ∈ B, q j * (∑ i : V, f i j) := by
                symm
                refine Finset.sum_subset (Finset.subset_univ B) fun j _ hjB => ?_
                by_cases hjA : j ∈ A
                · rw [hA j hjA, zero_mul]
                · rw [hdiv j hjA hjB, mul_zero]
        _ = ∑ j ∈ B, ∑ i : V, f i j := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [hB j hj, one_mul]
    rw [h1, h2, h3, h4, hinflow]
    ring
  -- Step 2: Cauchy-Schwarz on V × V
  let u : V × V → ℝ := fun e => Real.sqrt (c e.1 e.2) * (q e.2 - q e.1)
  let v : V × V → ℝ := fun e => if 0 < c e.1 e.2 then f e.1 e.2 / Real.sqrt (c e.1 e.2) else 0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V)) u v
  have hprod : ∑ e : V × V, u e * v e = ∑ i : V, ∑ j : V, f i j * (q j - q i) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [u, v]
    split_ifs with hc
    · have hsq : Real.sqrt (c i j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
      field_simp [hsq]
    · have hcz : c i j = 0 := le_antisymm (not_lt.mp hc) (hnn i j)
      rw [hsupp i j hcz, zero_mul, mul_zero]
  have hu2 : ∑ e : V × V, (u e) ^ 2 = ∑ i : V, ∑ j : V, c i j * (q i - q j) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [u]
    rw [mul_pow, Real.sq_sqrt (hnn i j)]
    ring
  have hv2 : ∑ e : V × V, (v e) ^ 2 =
      ∑ i : V, ∑ j : V, (if 0 < c i j then (f i j) ^ 2 / c i j else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [v]
    split_ifs with hc
    · rw [div_pow, Real.sq_sqrt (le_of_lt hc)]
    · simp
  rw [hprod, hu2, hv2] at hcs
  have hsum_eq : ∑ i : V, ∑ j : V, f i j * (q j - q i) = 2 := by linarith
  rw [hsum_eq] at hcs
  unfold dirichletEnergy
  linarith

/-- **Theorem 3 (Cut-Set Conductance Upper Bound on Reactive Flux).**
For any cut `S : Finset V` separating `A ⊆ S` from `B` (`Disjoint B S`), the harmonic
committor Dirichlet energy (reactive folding flux) cannot exceed the boundary conductance
`∑_{i ∈ S} ∑_{j ∉ S} c i j`. -/
theorem cutset_conductance_upper {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (A B S : Finset V)
    (hnn : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (hAS : A ⊆ S) (hBS : Disjoint B S)
    (qStar : V → ℝ)
    (hA_s : ∀ i ∈ A, qStar i = 0) (hB_s : ∀ i ∈ B, qStar i = 1)
    (hharm : ∀ i, i ∉ A → i ∉ B → ∑ j : V, c i j * (qStar i - qStar j) = 0) :
    dirichletEnergy c qStar ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, c i j := by
  let qCut : V → ℝ := fun i => if i ∈ S then 0 else 1
  have hA_q : ∀ i ∈ A, qCut i = 0 := fun i hi => by simp [qCut, hAS hi]
  have hB_q : ∀ i ∈ B, qCut i = 1 := fun i hi => by
    simp [qCut, Finset.disjoint_left.mp hBS hi]
  have hmin := (committor_dirichlet_min c A B hnn hsym qStar qCut hA_s hB_s hharm hA_q hB_q).2
  have hcut_eq : dirichletEnergy c qCut = ∑ i ∈ S, ∑ j ∈ Sᶜ, c i j := by
    unfold dirichletEnergy
    have hsplit : ∑ i : V, ∑ j : V, c i j * (qCut i - qCut j) ^ 2 =
        (∑ i ∈ S, ∑ j : V, c i j * (qCut i - qCut j) ^ 2) +
        (∑ i ∈ Sᶜ, ∑ j : V, c i j * (qCut i - qCut j) ^ 2) := by
      have := Finset.sum_union (s₁ := S) (s₂ := Sᶜ) disjoint_compl_right
        (f := fun i => ∑ j : V, c i j * (qCut i - qCut j) ^ 2)
      rw [Finset.union_compl] at this
      exact this
    have hpart1 : ∑ i ∈ S, ∑ j : V, c i j * (qCut i - qCut j) ^ 2 =
        ∑ i ∈ S, ∑ j ∈ Sᶜ, c i j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hinner : ∑ j : V, c i j * (qCut i - qCut j) ^ 2 =
          (∑ j ∈ S, c i j * (qCut i - qCut j) ^ 2) +
          (∑ j ∈ Sᶜ, c i j * (qCut i - qCut j) ^ 2) := by
        have := Finset.sum_union (s₁ := S) (s₂ := Sᶜ) disjoint_compl_right
          (f := fun j => c i j * (qCut i - qCut j) ^ 2)
        rwa [Finset.union_compl] at this
      rw [hinner]
      have hz : ∑ j ∈ S, c i j * (qCut i - qCut j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [qCut, hi, hj]
      have ho : ∑ j ∈ Sᶜ, c i j * (qCut i - qCut j) ^ 2 = ∑ j ∈ Sᶜ, c i j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ∉ S := Finset.mem_compl.mp hj
        simp [qCut, hi, hj']
      rw [hz, zero_add, ho]
    have hpart2 : ∑ i ∈ Sᶜ, ∑ j : V, c i j * (qCut i - qCut j) ^ 2 =
        ∑ i ∈ S, ∑ j ∈ Sᶜ, c i j := by
      have hstep : ∑ i ∈ Sᶜ, ∑ j : V, c i j * (qCut i - qCut j) ^ 2 =
          ∑ i ∈ Sᶜ, ∑ j ∈ S, c i j := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ∉ S := Finset.mem_compl.mp hi
        have hinner : ∑ j : V, c i j * (qCut i - qCut j) ^ 2 =
            (∑ j ∈ S, c i j * (qCut i - qCut j) ^ 2) +
            (∑ j ∈ Sᶜ, c i j * (qCut i - qCut j) ^ 2) := by
          have := Finset.sum_union (s₁ := S) (s₂ := Sᶜ) disjoint_compl_right
            (f := fun j => c i j * (qCut i - qCut j) ^ 2)
          rwa [Finset.union_compl] at this
        rw [hinner]
        have hz : ∑ j ∈ Sᶜ, c i j * (qCut i - qCut j) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hj' : j ∉ S := Finset.mem_compl.mp hj
            simp [qCut, hi', hj']
        have ho : ∑ j ∈ S, c i j * (qCut i - qCut j) ^ 2 = ∑ j ∈ S, c i j := by
          refine Finset.sum_congr rfl fun j hj => by simp [qCut, hi', hj]
        rw [hz, add_zero, ho]
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsym j i
    rw [hsplit, hpart1, hpart2]
    ring
  linarith

/-- **Theorem 4 (Discrete Committor Maximum Principle via Truncation Contraction).**
For any harmonic committor `qStar` on a reversible network (`c i j = c j i ≥ 0`, `qStar|_A = 0`,
`qStar|_B = 1`), clamping `qStar` to `[0, 1]` never increases Dirichlet energy; consequently
`E(qStar - clamp(qStar)) = 0` and every edge with `c i j > 0` touching the clamped region
agrees with the harmonic committor (in particular, if every non-boundary vertex is connected
to a boundary vertex with positive conductance, `0 ≤ qStar i ≤ 1`). -/
theorem committor_max_principle {V : Type*} [Fintype V]
    (c : V → V → ℝ) (A B : Finset V)
    (hnn : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (qStar : V → ℝ)
    (hA_s : ∀ i ∈ A, qStar i = 0) (hB_s : ∀ i ∈ B, qStar i = 1)
    (hharm : ∀ i, i ∉ A → i ∉ B → ∑ j : V, c i j * (qStar i - qStar j) = 0) :
    let qClamp : V → ℝ := fun i => max 0 (min 1 (qStar i))
    dirichletEnergy c qClamp = dirichletEnergy c qStar ∧
      dirichletEnergy c (fun i => qClamp i - qStar i) = 0 := by
  intro qClamp
  have hA_c : ∀ i ∈ A, qClamp i = 0 := fun i hi => by
    dsimp [qClamp]; rw [hA_s i hi]; norm_num
  have hB_c : ∀ i ∈ B, qClamp i = 1 := fun i hi => by
    dsimp [qClamp]; rw [hB_s i hi]; norm_num
  have hpyth := committor_dirichlet_min c A B hnn hsym qStar qClamp hA_s hB_s hharm hA_c hB_c
  -- Clamping onto [0, 1] is 1-Lipschitz, so |qClamp i - qClamp j| ≤ |qStar i - qStar j|
  have hlip : ∀ x y : ℝ, (max 0 (min 1 x) - max 0 (min 1 y)) ^ 2 ≤ (x - y) ^ 2 := by
    intro x y
    have hstep : ∀ a b : ℝ, max (0 : ℝ) (min 1 a) - max 0 (min 1 b) ≤ |a - b| := by
      intro a b
      have h1 : max (0 : ℝ) (min 1 a) ≤ max 0 (min 1 b) + |a - b| := by
        have hba : a ≤ b + |a - b| := by linarith [le_abs_self (a - b)]
        have hmin : min (1 : ℝ) a ≤ min 1 b + |a - b| := by
          rcases le_total 1 b with hb | hb
          · rw [min_eq_left hb]; exact le_trans (min_le_left _ _) (by linarith [abs_nonneg (a - b)])
          · rw [min_eq_right hb]; exact le_trans (min_le_right _ _) hba
        exact max_le (le_trans (le_max_left _ _) (by linarith [abs_nonneg (a - b)]))
          (le_trans hmin (by linarith [le_max_right (0 : ℝ) (min 1 b)]))
      linarith
    have h1 : |max (0 : ℝ) (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
      rw [abs_le]
      refine ⟨?_, hstep x y⟩
      have h2 := hstep y x
      rw [abs_sub_comm] at h2
      linarith
    exact sq_le_sq.mpr h1
  have hle : dirichletEnergy c qClamp ≤ dirichletEnergy c qStar := by
    unfold dirichletEnergy
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (hlip (qStar i) (qStar j)) (hnn i j)
  have heq : dirichletEnergy c qClamp = dirichletEnergy c qStar := le_antisymm hle hpyth.2
  exact ⟨heq, by linarith [hpyth.1]⟩

/-- **Theorem 5 (Exact Replica-Exchange / Parallel-Tempering Acceptance Ceiling).**
For every energy difference `ΔE ∈ ℝ` and inverse-temperature gap `Δβ ≥ 0`, the Metropolis
replica-exchange acceptance probability satisfies the exact universal Bhattacharyya
bound `min 1 (exp (Δβ * ΔE)) ≤ exp (Δβ * ΔE / 2)`. Consequently, over any finite
ensemble of replica pairs with probabilities `p : ι → ℝ` (`p i ≥ 0`, `∑ p i = 1`) and
sub-Gaussian energy-difference MGF bound `∑ p i * exp (t * (E₂ i - E₁ i)) ≤ exp (-t * Δμ + t² * v / 2)`,
the expected swap acceptance probability is bounded above by
`exp (-Δβ * Δμ / 2 + Δβ² * v / 8)`. -/
theorem remd_acceptance_ceiling {ι : Type*} (s : Finset ι)
    (p E₁ E₂ : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    {Δβ Δμ v : ℝ} (_hΔβ : 0 ≤ Δβ)
    (hmgf : ∑ i ∈ s, p i * Real.exp ((Δβ / 2) * (E₂ i - E₁ i)) ≤
      Real.exp (-(Δβ / 2) * Δμ + (Δβ / 2) ^ 2 * v / 2)) :
    (∀ x : ℝ, min 1 (Real.exp x) ≤ Real.exp (x / 2)) ∧
      ∑ i ∈ s, p i * min 1 (Real.exp (Δβ * (E₂ i - E₁ i))) ≤
        Real.exp (-Δβ * Δμ / 2 + Δβ ^ 2 * v / 8) := by
  have hpt : ∀ x : ℝ, min 1 (Real.exp x) ≤ Real.exp (x / 2) := by
    intro x
    by_cases hx : 0 ≤ x
    · calc
        min 1 (Real.exp x) ≤ 1 := min_le_left _ _
        _ = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr (by linarith)
    · calc
        min 1 (Real.exp x) ≤ Real.exp x := min_le_right _ _
        _ ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr (by linarith)
  refine ⟨hpt, ?_⟩
  have h1 : ∑ i ∈ s, p i * min 1 (Real.exp (Δβ * (E₂ i - E₁ i))) ≤
      ∑ i ∈ s, p i * Real.exp ((Δβ / 2) * (E₂ i - E₁ i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have := hpt (Δβ * (E₂ i - E₁ i))
    have hring : Δβ * (E₂ i - E₁ i) / 2 = (Δβ / 2) * (E₂ i - E₁ i) := by ring
    rw [hring] at this
    exact mul_le_mul_of_nonneg_left this (hp i hi)
  have h2 : -(Δβ / 2) * Δμ + (Δβ / 2) ^ 2 * v / 2 = -Δβ * Δμ / 2 + Δβ ^ 2 * v / 8 := by
    ring
  rw [h2] at hmgf
  exact le_trans h1 hmgf

end Formal.Physics.TransitionPath
