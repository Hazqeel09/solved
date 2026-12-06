import Mathlib

/-!
# Discrete transition path theory on a finite reversible network

Contents (see `results/transition-path-barriers/PROOF.md`):
1. `committor_dirichlet_min`, `cutset_conductance_upper`, `committor_max_principle`: for a given
   harmonic function with boundary values `0` on `A` and `1` on `B`: Pythagorean identity,
   cut-set bound, clamping invariance.
2. `committor_unique`, `committor_exists`, `committor_bounds`: when every vertex outside
   `A ∪ B` reaches `A ∪ B` along positive conductances, such a function exists, is unique, and
   lies in `[0, 1]`.
3. `thomson_dual_flux_lower`, `thomson_flow_attained`: Thomson bound `1 ≤ E(q) D(f)`, with
   equality for the flow induced by the committor.
4. `remd_acceptance_ceiling`: `min 1 (exp x) ≤ exp (x/2)` and a conditional bound that assumes
   a sub-Gaussian moment generating function bound.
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

/-- **Theorem 2 (Thomson Dual Variational Lower Bound).**
For any symmetric non-negative conductances `c`, any antisymmetric flow `f i j = -f j i`
supported on edges with `c i j > 0` that is divergence-free outside `A ∪ B` and delivers
total inflow `∑_{i ∈ B} ∑_j f j i = 1` into `B`, and any potential `q` with `q|_A = 0` and
`q|_B = 1`, Cauchy–Schwarz yields
`1 ≤ dirichletEnergy c q * ((1 / 2) ∑_{i,j} (if c i j > 0 then (f i j)² / c i j else 0))`.
Thus the inverse flow energy is a lower bound for `E(qStar)`: `1 / D(f) ≤ E(qStar)`. -/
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

/-- **Theorem 3 (Cut-Set Conductance Upper Bound).**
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

/-- **Theorem 5 (Bhattacharyya-type bound for replica-exchange acceptance).**
For every real `x`, `min 1 (exp x) ≤ exp (x / 2)`. Given weights `p i ≥ 0` on a finite set and the
*assumed* moment-generating-function bound `hmgf`, the weighted average of
`min 1 (exp (Δβ * (E₂ i - E₁ i)))` is at most `exp (-Δβ * Δμ / 2 + Δβ² * v / 8)`. (`hmgf` is a
hypothesis, not derived from a distribution; no normalization `∑ p i = 1` is needed.) -/
theorem remd_acceptance_ceiling {ι : Type*} (s : Finset ι)
    (p E₁ E₂ : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    {Δβ Δμ v : ℝ}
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


/-! ### Existence, uniqueness and attainment for the discrete committor

Theorems 1 to 4 take the committor as a given harmonic function. The statements below prove
that, on a finite network in which every vertex outside `A ∪ B` is joined to `A ∪ B` by a path
of positive-conductance edges, the Dirichlet problem has exactly one solution (the committor),
that this solution takes values in `[0, 1]`, and that the Thomson bound is attained by the
flow induced by it. -/

/-- Every vertex outside `A ∪ B` reaches `A ∪ B` along edges of positive conductance. -/
def ReachesBoundary {V : Type*} (c : V → V → ℝ) (A B : Finset V) : Prop :=
  ∀ i, i ∉ A → i ∉ B → ∃ j, (j ∈ A ∨ j ∈ B) ∧ Relation.ReflTransGen (fun a b => 0 < c a b) i j

/-- Zero Dirichlet energy forces equal values across every edge of positive conductance. -/
lemma edges_eq_of_energy_zero {V : Type*} [Fintype V]
    (c : V → V → ℝ) (hnn : ∀ i j, 0 ≤ c i j) (h : V → ℝ)
    (hE : dirichletEnergy c h = 0) : ∀ i j, 0 < c i j → h i = h j := by
  intro i j hij
  unfold dirichletEnergy at hE
  have hs : ∑ i : V, ∑ j : V, c i j * (h i - h j) ^ 2 = 0 := by linarith
  have hrow : ∀ i ∈ (Finset.univ : Finset V), 0 ≤ ∑ j : V, c i j * (h i - h j) ^ 2 :=
    fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (sq_nonneg _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hrow).1 hs i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hnn i j) (sq_nonneg (h i - h j)))).1 h1 j (Finset.mem_univ _)
  have h3 : (h i - h j) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (ne_of_gt hij)
    · exact h
  have := (pow_eq_zero_iff (two_ne_zero)).1 h3
  linarith

/-- Values of `h` agree along any path of positive-conductance edges when `E(h) = 0`. -/
lemma eq_along_path_of_energy_zero {V : Type*} [Fintype V]
    (c : V → V → ℝ) (hnn : ∀ i j, 0 ≤ c i j) (h : V → ℝ)
    (hE : dirichletEnergy c h = 0) {i j : V}
    (hr : Relation.ReflTransGen (fun a b => 0 < c a b) i j) : h i = h j := by
  induction hr with
  | refl => rfl
  | tail _ hbc ih => rw [ih, edges_eq_of_energy_zero c hnn h hE _ _ hbc]

/-- A function vanishing on `A ∪ B` with zero Dirichlet energy vanishes identically, when every
vertex reaches `A ∪ B`. -/
lemma eq_zero_of_energy_zero {V : Type*} [Fintype V]
    (c : V → V → ℝ) (A B : Finset V) (hnn : ∀ i j, 0 ≤ c i j)
    (hconn : ReachesBoundary c A B) (h : V → ℝ)
    (hA : ∀ i ∈ A, h i = 0) (hB : ∀ i ∈ B, h i = 0)
    (hE : dirichletEnergy c h = 0) : h = 0 := by
  funext i
  by_cases hiA : i ∈ A
  · exact hA i hiA
  by_cases hiB : i ∈ B
  · exact hB i hiB
  obtain ⟨j, hj, hr⟩ := hconn i hiA hiB
  rw [eq_along_path_of_energy_zero c hnn h hE hr]
  rcases hj with hj | hj
  · exact hA j hj
  · exact hB j hj

/-- A function that is harmonic off `A ∪ B` and vanishes on `A ∪ B` is zero. -/
lemma harmonic_zero_boundary {V : Type*} [Fintype V]
    (c : V → V → ℝ) (A B : Finset V) (hnn : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (hconn : ReachesBoundary c A B) (h : V → ℝ)
    (hA : ∀ i ∈ A, h i = 0) (hB : ∀ i ∈ B, h i = 0)
    (hharm : ∀ i, i ∉ A → i ∉ B → ∑ j : V, c i j * (h i - h j) = 0) : h = 0 := by
  refine eq_zero_of_energy_zero c A B hnn hconn h hA hB ?_
  have hbil : dirichletBilin c h h = 0 := by
    rw [dirichletBilin_eq_sum_laplacian c hsym h h]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hiA : i ∈ A
    · rw [hA i hiA, zero_mul]
    by_cases hiB : i ∈ B
    · rw [hB i hiB, zero_mul]
    rw [hharm i hiA hiB, mul_zero]
  have : dirichletEnergy c h = dirichletBilin c h h := by
    unfold dirichletEnergy dirichletBilin
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this, hbil]

/-- **Theorem 6a (uniqueness of the discrete committor).**
If every vertex outside `A ∪ B` reaches `A ∪ B` through positive-conductance edges, two
functions that are harmonic off `A ∪ B`, `0` on `A` and `1` on `B`, coincide. -/
theorem committor_unique {V : Type*} [Fintype V]
    (c : V → V → ℝ) (A B : Finset V)
    (hnn : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (hconn : ReachesBoundary c A B) (q₁ q₂ : V → ℝ)
    (hA₁ : ∀ i ∈ A, q₁ i = 0) (hB₁ : ∀ i ∈ B, q₁ i = 1)
    (hharm₁ : ∀ i, i ∉ A → i ∉ B → ∑ j : V, c i j * (q₁ i - q₁ j) = 0)
    (hA₂ : ∀ i ∈ A, q₂ i = 0) (hB₂ : ∀ i ∈ B, q₂ i = 1)
    (hharm₂ : ∀ i, i ∉ A → i ∉ B → ∑ j : V, c i j * (q₂ i - q₂ j) = 0) :
    q₁ = q₂ := by
  have hz := harmonic_zero_boundary c A B hnn hsym hconn (fun i => q₁ i - q₂ i)
    (fun i hi => by simp [hA₁ i hi, hA₂ i hi]) (fun i hi => by simp [hB₁ i hi, hB₂ i hi])
    (fun i hiA hiB => by
      have e : ∑ j : V, c i j * ((q₁ i - q₂ i) - (q₁ j - q₂ j)) =
          ∑ j : V, c i j * (q₁ i - q₁ j) - ∑ j : V, c i j * (q₂ i - q₂ j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, hharm₁ i hiA hiB, hharm₂ i hiA hiB, sub_zero])
  funext i
  have h := congrFun hz i
  simp only [Pi.zero_apply] at h
  linarith

/-- **Theorem 6b (existence of the discrete committor).**
For disjoint `A, B` and a network in which every vertex outside `A ∪ B` reaches `A ∪ B`
through positive-conductance edges, there is a function that is `0` on `A`, `1` on `B` and
harmonic off `A ∪ B`. Proof: the Laplacian restricted to functions vanishing on `A ∪ B` is an
injective linear endomorphism of a finite-dimensional space, hence surjective. -/
theorem committor_exists {V : Type*} [Fintype V]
    (c : V → V → ℝ) (A B : Finset V)
    (hnn : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (hdisj : Disjoint A B) (hconn : ReachesBoundary c A B) :
    ∃ q : V → ℝ, (∀ i ∈ A, q i = 0) ∧ (∀ i ∈ B, q i = 1) ∧
      ∀ i, i ∉ A → i ∉ B → ∑ j : V, c i j * (q i - q j) = 0 := by
  classical
  let I := {i : V // i ∉ A ∧ i ∉ B}
  -- extension by zero from interior vertices
  let ext : (I → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun g i => if hi : i ∉ A ∧ i ∉ B then g ⟨i, hi⟩ else 0
      map_add' := fun g g' => by
        funext i; by_cases hi : i ∉ A ∧ i ∉ B <;> simp [hi]
      map_smul' := fun a g => by
        funext i; by_cases hi : i ∉ A ∧ i ∉ B <;> simp [hi] }
  have ext_int : ∀ g (i : I), ext g i.1 = g i := fun g i => by simp [ext, i.2]
  have ext_bd : ∀ g i, ¬ (i ∉ A ∧ i ∉ B) → ext g i = 0 := fun g i hi => by simp [ext, hi]
  -- Laplacian restricted to the interior
  let T : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun g i => ∑ j : V, c i.1 j * (ext g i.1 - ext g j)
      map_add' := fun g g' => by
        funext i
        simp only [map_add, Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      map_smul' := fun a g => by
        funext i
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hz := harmonic_zero_boundary c A B hnn hsym hconn (ext g)
      (fun i hi => ext_bd g i (fun h => h.1 hi)) (fun i hi => ext_bd g i (fun h => h.2 hi))
      (fun i hiA hiB => by
        have := congrFun hg ⟨i, hiA, hiB⟩
        simpa [T] using this)
    funext i
    have := congrFun hz i.1
    rw [ext_int] at this
    simpa using this
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.1 hinj
  let q₀ : V → ℝ := fun i => if i ∈ B then 1 else 0
  obtain ⟨g, hg⟩ := hsurj (fun i => -∑ j : V, c i.1 j * (q₀ i.1 - q₀ j))
  refine ⟨fun i => q₀ i + ext g i, ?_, ?_, ?_⟩
  · intro i hi
    have hiB : i ∉ B := Finset.disjoint_left.1 hdisj hi
    simp [q₀, hiB, ext_bd g i (fun h => h.1 hi)]
  · intro i hi
    simp [q₀, hi, ext_bd g i (fun h => h.2 hi)]
  · intro i hiA hiB
    have h1 := congrFun hg ⟨i, hiA, hiB⟩
    have h2 : ∑ j : V, c i j * (ext g i - ext g j) = -∑ j : V, c i j * (q₀ i - q₀ j) := h1
    have e : ∑ j : V, c i j * ((q₀ i + ext g i) - (q₀ j + ext g j)) =
        ∑ j : V, c i j * (q₀ i - q₀ j) + ∑ j : V, c i j * (ext g i - ext g j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, h2]
    ring

/-- **Theorem 6c (committor takes values in `[0, 1]`).**
Under the reachability hypothesis, any harmonic function with boundary values `0` on `A` and
`1` on `B` satisfies `0 ≤ q i ≤ 1` at every vertex (discrete maximum principle). -/
theorem committor_bounds {V : Type*} [Fintype V]
    (c : V → V → ℝ) (A B : Finset V)
    (hnn : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (hconn : ReachesBoundary c A B) (qStar : V → ℝ)
    (hA_s : ∀ i ∈ A, qStar i = 0) (hB_s : ∀ i ∈ B, qStar i = 1)
    (hharm : ∀ i, i ∉ A → i ∉ B → ∑ j : V, c i j * (qStar i - qStar j) = 0) :
    ∀ i, 0 ≤ qStar i ∧ qStar i ≤ 1 := by
  have hmp := committor_max_principle c A B hnn hsym qStar hA_s hB_s hharm
  have hz := eq_zero_of_energy_zero c A B hnn hconn (fun i => max 0 (min 1 (qStar i)) - qStar i)
    (fun i hi => by simp [hA_s i hi]) (fun i hi => by simp [hB_s i hi]) hmp.2
  intro i
  have h := congrFun hz i
  simp only [Pi.zero_apply] at h
  have h' : qStar i = max 0 (min 1 (qStar i)) := by linarith
  exact ⟨by rw [h']; exact le_max_left _ _,
    by rw [h']; exact max_le (by norm_num) (min_le_left _ _)⟩

/-- The flow induced by a potential `q`: `f i j = c i j * (q j - q i) / E(q)`. -/
noncomputable def committorFlow {V : Type*} [Fintype V] (c : V → V → ℝ) (q : V → ℝ) (i j : V) : ℝ :=
  c i j * (q j - q i) / dirichletEnergy c q

/-- **Theorem 7 (the Thomson bound is attained by the committor flow).**
Let `qStar` be harmonic off `A ∪ B`, `0` on `A`, `1` on `B`, and suppose some `a ∈ A` and
`b ∈ B` are joined by positive-conductance edges. Then `E(qStar) > 0` and the flow
`f i j = c i j * (qStar j - qStar i) / E(qStar)` is antisymmetric, supported on edges with
`c > 0`, divergence-free off `A ∪ B`, has unit inflow into `B`, and has
`E(qStar) * D(f) = 1`, where `D(f) = (1/2) ∑ f²/c`. Combined with `thomson_dual_flux_lower`
this makes `1 / E(qStar)` the minimum of `D` over such unit flows. -/
theorem thomson_flow_attained {V : Type*} [Fintype V]
    (c : V → V → ℝ) (A B : Finset V)
    (hnn : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (qStar : V → ℝ)
    (hA_s : ∀ i ∈ A, qStar i = 0) (hB_s : ∀ i ∈ B, qStar i = 1)
    (hharm : ∀ i, i ∉ A → i ∉ B → ∑ j : V, c i j * (qStar i - qStar j) = 0)
    (hab : ∃ a ∈ A, ∃ b ∈ B, Relation.ReflTransGen (fun x y => 0 < c x y) a b) :
    0 < dirichletEnergy c qStar ∧
    (∀ i j, committorFlow c qStar i j = -committorFlow c qStar j i) ∧
      (∀ i j, c i j = 0 → committorFlow c qStar i j = 0) ∧
      (∀ i, i ∉ A → i ∉ B → ∑ j : V, committorFlow c qStar j i = 0) ∧
      (∑ i ∈ B, ∑ j : V, committorFlow c qStar j i = 1) ∧
      dirichletEnergy c qStar *
        ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          (if 0 < c i j then (committorFlow c qStar i j) ^ 2 / c i j else 0)) = 1 := by
  classical
  obtain ⟨E, hEdef⟩ : ∃ E, E = dirichletEnergy c qStar := ⟨_, rfl⟩
  have hf : ∀ i j, committorFlow c qStar i j = c i j * (qStar j - qStar i) / E := fun i j => by
    rw [committorFlow, ← hEdef]
  simp only [hf]
  rw [← hEdef]
  have hE0 : 0 ≤ E := by
    rw [hEdef]; unfold dirichletEnergy
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (sq_nonneg _))
  have hEpos : 0 < E := by
    rcases hE0.lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨a, ha, b, hb, hr⟩ := hab
      have := eq_along_path_of_energy_zero c hnn qStar (by rw [← hEdef]; exact h.symm) hr
      rw [hA_s a ha, hB_s b hb] at this
      norm_num at this
  have hEne : E ≠ 0 := ne_of_gt hEpos
  have hS : ∑ i : V, ∑ j : V, c i j * (qStar i - qStar j) ^ 2 = 2 * E := by
    rw [hEdef]; unfold dirichletEnergy; ring
  -- Green: E = ∑_{i ∈ B} (L q)_i
  have hgreen : E = ∑ i ∈ B, ∑ j : V, c i j * (qStar i - qStar j) := by
    have h1 : E = dirichletBilin c qStar qStar := by
      rw [hEdef]; unfold dirichletEnergy dirichletBilin
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, dirichletBilin_eq_sum_laplacian c hsym qStar qStar]
    have h2 : ∀ i : V, qStar i * ∑ j : V, c i j * (qStar i - qStar j) =
        if i ∈ B then ∑ j : V, c i j * (qStar i - qStar j) else 0 := by
      intro i
      by_cases hiA : i ∈ A
      · have hiB : i ∉ B := fun hb => by
          have h3 := hA_s i hiA
          have h4 := hB_s i hb
          linarith
        simp [hiB, hA_s i hiA]
      by_cases hiB : i ∈ B
      · simp [hiB, hB_s i hiB]
      · simp [hiB, hharm i hiA hiB]
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_ite_mem]
    simp
  have hcol : ∀ i : V, ∑ j : V, c j i * (qStar i - qStar j) / E =
      (∑ j : V, c i j * (qStar i - qStar j)) / E := fun i => by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [hsym j i]
  refine ⟨hEpos, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    show c i j * (qStar j - qStar i) / E = -(c j i * (qStar i - qStar j) / E)
    rw [hsym j i]; ring
  · intro i j hc; simp [hc]
  · intro i hiA hiB
    show ∑ j : V, c j i * (qStar i - qStar j) / E = 0
    rw [hcol i, hharm i hiA hiB, zero_div]
  · show ∑ i ∈ B, ∑ j : V, c j i * (qStar i - qStar j) / E = 1
    simp only [hcol]
    rw [← Finset.sum_div, ← hgreen, div_self hEne]
  · have ht : ∀ i j : V, (if 0 < c i j then (c i j * (qStar j - qStar i) / E) ^ 2 / c i j else 0) =
        c i j * (qStar i - qStar j) ^ 2 / E ^ 2 := by
      intro i j
      by_cases h : 0 < c i j
      · simp only [h, ite_true]
        have : c i j ≠ 0 := ne_of_gt h
        field_simp
        ring
      · have hz : c i j = 0 := le_antisymm (not_lt.1 h) (hnn i j)
        simp [hz]
    simp only [ht]
    simp_rw [← Finset.sum_div]
    rw [hS]
    field_simp

end Formal.Physics.TransitionPath
