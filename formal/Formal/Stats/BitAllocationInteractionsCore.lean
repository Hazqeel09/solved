import Mathlib
import Formal.Stats.BitAllocation
import Formal.Stats.LagrangeDual

/-!
# Interaction-aware certified bounds for mixed-precision bit allocation: the finite core

Formalization of `results/bit-allocation-interactions/PROOF.md`, T12 (see
`results/bit-allocation-interactions/FORMALIZATION.md`).

Model. Layer `i : Fin m` has a finite option type `κ i`; the option space is `Opt κ = Σ i, κ i`.
A selection is `x : ∀ i, κ i`. The second-order model is
`value a Q x = ∑ i, a ⟨i, x i⟩ + (1/2) ∑ i, ∑ j, Q ⟨i, x i⟩ ⟨j, x j⟩`. A *certificate* writes
`Q = S + P + Diag δ` with `S` positive semidefinite on `Opt κ → ℝ` and `P` a *gauge*, a matrix whose
selection form is separable (`(1/2) selQuad P x = ∑ i, r ⟨i, x i⟩`); the gauges used by the Python
module are `E` (within-layer off-diagonal, `r = 0`) and `W` (one vector per layer, from
`(1_i·z - 1)(w^i·z) = 0` on one-hot `z`). Then, for every tangent point `ẑ`, the model is bounded
below by a separable function, which is an instance of the multiple-choice knapsack of
`Formal.Stats.BitAllocation`.
-/

namespace Formal.Stats.BitAllocationInteractions

open Finset BigOperators

set_option linter.unusedSectionVars false

section Core

variable {m : ℕ} {κ : Fin m → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- The option space `Σ i, κ i`. -/
abbrev Opt (κ : Fin m → Type*) := Σ i, κ i

/-- Indicator vector of a selection. -/
def ind (x : ∀ i, κ i) : Opt κ → ℝ := fun p => if x p.1 = p.2 then 1 else 0

/-- Quadratic form `zᵀ M z` on the option space. -/
def quad (M : Opt κ → Opt κ → ℝ) (z : Opt κ → ℝ) : ℝ := ∑ p, ∑ q, z p * M p q * z q

/-- The form `M` evaluated on a selection: `∑ i, ∑ j, M ⟨i, x i⟩ ⟨j, x j⟩`. -/
def selQuad (M : Opt κ → Opt κ → ℝ) (x : ∀ i, κ i) : ℝ := ∑ i, ∑ j, M ⟨i, x i⟩ ⟨j, x j⟩

/-- `M` is positive semidefinite as a quadratic form on all real vectors. -/
def IsPSD (M : Opt κ → Opt κ → ℝ) : Prop := ∀ z, 0 ≤ quad M z

/-- The diagonal matrix `Diag δ`. -/
def diagMat (δ : Opt κ → ℝ) : Opt κ → Opt κ → ℝ := fun p q => if p = q then δ p else 0

/-- The second-order model `a·z + (1/2) zᵀ Q z` on the selection `x`. -/
noncomputable def value (a : Opt κ → ℝ) (Q : Opt κ → Opt κ → ℝ) (x : ∀ i, κ i) : ℝ :=
  ∑ i, a ⟨i, x i⟩ + selQuad Q x / 2

lemma sum_ind (x : ∀ i, κ i) (v : Opt κ → ℝ) : ∑ p, ind x p * v p = ∑ i, v ⟨i, x i⟩ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ind]

lemma quad_ind (M : Opt κ → Opt κ → ℝ) (x : ∀ i, κ i) : quad M (ind x) = selQuad M x := by
  unfold quad selQuad
  have h1 : ∀ p : Opt κ, ∑ q, ind x p * M p q * ind x q = ind x p * ∑ j, M p ⟨j, x j⟩ := by
    intro p
    have := sum_ind x (fun q => ind x p * M p q)
    rw [Finset.mul_sum]
    calc ∑ q, ind x p * M p q * ind x q = ∑ q, ind x q * (ind x p * M p q) :=
          Finset.sum_congr rfl fun q _ => by ring
      _ = _ := by rw [this]
  simp_rw [h1]
  exact sum_ind x (fun p => ∑ j, M p ⟨j, x j⟩)

lemma selQuad_diag (δ : Opt κ → ℝ) (x : ∀ i, κ i) :
    selQuad (diagMat δ) x = ∑ i, δ ⟨i, x i⟩ := by
  unfold selQuad
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [diagMat]
  · intro j _ hji
    have : ¬ (⟨i, x i⟩ : Opt κ) = ⟨j, x j⟩ := fun h => hji (Sigma.mk.inj_iff.1 h).1.symm
    simp [diagMat, this]
  · simp

lemma selQuad_add (M N : Opt κ → Opt κ → ℝ) (x : ∀ i, κ i) :
    selQuad (fun p q => M p q + N p q) x = selQuad M x + selQuad N x := by
  simp [selQuad, Finset.sum_add_distrib]

lemma quad_sub (S : Opt κ → Opt κ → ℝ) (hsym : ∀ p q, S p q = S q p) (u v : Opt κ → ℝ) :
    quad S (fun p => u p - v p) =
      quad S u - 2 * ∑ p, u p * ∑ q, S p q * v q + quad S v := by
  have hcross : ∑ p, ∑ q, v p * S p q * u q = ∑ p, ∑ q, u p * S p q * v q := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hsym q p]; ring
  have hmix : ∑ p, ∑ q, u p * S p q * v q = ∑ p, u p * ∑ q, S p q * v q := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  unfold quad
  have e : ∀ p q, (u p - v p) * S p q * (u q - v q) =
      u p * S p q * u q - u p * S p q * v q - v p * S p q * u q + v p * S p q * v q := by
    intro p q; ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcross, hmix]
  ring

/-- **T12 (certificate bound; tangent form).** If `Q = S + P + Diag δ`, `S` is symmetric positive
semidefinite and `P` is a gauge (`(1/2) selQuad P x = ∑ i, r ⟨i, x i⟩` for every selection), then for
every tangent point `ẑ` and every selection `x`,
`∑ i, (a + r + δ/2 + S ẑ) ⟨i, x i⟩ - (1/2) ẑᵀ S ẑ ≤ value a Q x`. The left side is separable. -/
theorem certificate_bound (a r δ : Opt κ → ℝ) (Q S P : Opt κ → Opt κ → ℝ) (zh : Opt κ → ℝ)
    (hS : IsPSD S) (hsym : ∀ p q, S p q = S q p)
    (hQ : ∀ p q, Q p q = S p q + P p q + diagMat δ p q)
    (hP : ∀ x : ∀ i, κ i, selQuad P x / 2 = ∑ i, r ⟨i, x i⟩) (x : ∀ i, κ i) :
    ∑ i, (a ⟨i, x i⟩ + r ⟨i, x i⟩ + δ ⟨i, x i⟩ / 2 + ∑ q, S ⟨i, x i⟩ q * zh q)
        - quad S zh / 2 ≤ value a Q x := by
  have hQ' : selQuad Q x = selQuad S x + selQuad P x + ∑ i, δ ⟨i, x i⟩ := by
    have : Q = fun p q => (S p q + P p q) + diagMat δ p q := funext fun p => funext fun q => hQ p q
    rw [this, selQuad_add, selQuad_add, selQuad_diag]
  have hpsd := hS (fun p => ind x p - zh p)
  rw [quad_sub S hsym, quad_ind, sum_ind x (fun p => ∑ q, S p q * zh q)] at hpsd
  have hsum : ∑ i, (a ⟨i, x i⟩ + r ⟨i, x i⟩ + δ ⟨i, x i⟩ / 2 + ∑ q, S ⟨i, x i⟩ q * zh q) =
      ∑ i, a ⟨i, x i⟩ + ∑ i, r ⟨i, x i⟩ + (∑ i, δ ⟨i, x i⟩) / 2 +
        ∑ i, ∑ q, S ⟨i, x i⟩ q * zh q := by
    simp only [Finset.sum_add_distrib, Finset.sum_div]
  rw [hsum]
  unfold value
  rw [hQ']
  have := hP x
  linarith

/-- Gauge `E`: a matrix vanishing on the diagonal and across layers has zero selection form. -/
lemma gauge_E (E : Opt κ → Opt κ → ℝ) (h1 : ∀ p q : Opt κ, p.1 ≠ q.1 → E p q = 0)
    (h2 : ∀ p, E p p = 0) (x : ∀ i, κ i) : selQuad E x / 2 = ∑ _i : Fin m, (0 : ℝ) := by
  have : selQuad E x = 0 := by
    unfold selQuad
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij; exact h2 _
    · exact h1 _ _ hij
  simp [this]

/-- Gauge `W`: `G_W(p, q) = w (layer p) q + w (layer q) p` has `(1/2) selQuad = ∑ i, r ⟨i, x i⟩`
with `r p = ∑ l, w l p` (it encodes `(1_l·z - 1)(w^l·z) = 0`). -/
lemma gauge_W (w : Fin m → Opt κ → ℝ) (x : ∀ i, κ i) :
    selQuad (fun p q => w p.1 q + w q.1 p) x / 2 = ∑ i, ∑ l, w l ⟨i, x i⟩ := by
  unfold selQuad
  have hs : ∑ i, ∑ j, (w i ⟨j, x j⟩ + w j ⟨i, x i⟩) =
      ∑ i, ∑ j, w i ⟨j, x j⟩ + ∑ i, ∑ j, w j ⟨i, x i⟩ := by
    simp only [Finset.sum_add_distrib]
  simp only [hs]
  have hc : ∑ i, ∑ j, w j ⟨i, x i⟩ = ∑ i, ∑ j, w i ⟨j, x j⟩ := Finset.sum_comm
  have hd : ∑ i : Fin m, ∑ j : Fin m, w i ⟨j, x j⟩ = ∑ i, ∑ l, w l ⟨i, x i⟩ := Finset.sum_comm
  rw [hc, hd]
  ring

/-- Both gauges together: `P = E + G_W` satisfies the hypothesis of `certificate_bound` with
`r p = ∑ l, w l p`. -/
theorem certificate_bound_gauged (a δ : Opt κ → ℝ) (Q S E : Opt κ → Opt κ → ℝ)
    (w : Fin m → Opt κ → ℝ) (zh : Opt κ → ℝ)
    (hS : IsPSD S) (hsym : ∀ p q, S p q = S q p)
    (hE1 : ∀ p q : Opt κ, p.1 ≠ q.1 → E p q = 0) (hE2 : ∀ p, E p p = 0)
    (hQ : ∀ p q, Q p q = S p q + (E p q + (w p.1 q + w q.1 p)) + diagMat δ p q)
    (x : ∀ i, κ i) :
    ∑ i, (a ⟨i, x i⟩ + (∑ l, w l ⟨i, x i⟩) + δ ⟨i, x i⟩ / 2 + ∑ q, S ⟨i, x i⟩ q * zh q)
        - quad S zh / 2 ≤ value a Q x := by
  refine certificate_bound a (fun p => ∑ l, w l p) δ Q S (fun p q => E p q + (w p.1 q + w q.1 p))
    zh hS hsym hQ ?_ x
  intro y
  rw [selQuad_add, add_div, gauge_E E hE1 hE2 y, gauge_W w y]
  simp

end Core

/-! ## Budget: Lagrangian relaxation and the multiple-choice knapsack of `BitAllocation` -/

section Budget

variable {m : ℕ} {κ : Fin m → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- The separable instance of `BitAllocation`: layer `i` has the options
`(c ⟨i, k⟩, d ⟨i, k⟩)`. -/
noncomputable def sepInstance (c : Opt κ → ℕ) (d : Opt κ → ℝ) : Fin m → Finset (ℕ × ℝ) :=
  fun i => Finset.univ.image fun k : κ i => (c ⟨i, k⟩, d ⟨i, k⟩)

lemma mem_sel_sepInstance (c : Opt κ → ℕ) (d : Opt κ → ℝ) (x : ∀ i, κ i) :
    (fun i => (c ⟨i, x i⟩, d ⟨i, x i⟩)) ∈ Formal.Stats.BitAllocation.sel (sepInstance c d) := by
  rw [Formal.Stats.BitAllocation.sel, Fintype.mem_piFinset]
  exact fun i => Finset.mem_image.2 ⟨x i, Finset.mem_univ _, rfl⟩

/-- **T12 (budget).** Every feasible selection's model value is bounded below by the exact optimum
`OPT` of the separable instance built from a certificate (up to the tangent constant), i.e. the
quadratic problem is bounded below by a multiple-choice knapsack solved exactly by
`Formal.Stats.BitAllocation`. -/
theorem OPT_le_value (a r δ : Opt κ → ℝ) (Q S P : Opt κ → Opt κ → ℝ) (zh : Opt κ → ℝ)
    (c : Opt κ → ℕ) (B : ℕ)
    (hS : IsPSD S) (hsym : ∀ p q, S p q = S q p)
    (hQ : ∀ p q, Q p q = S p q + P p q + diagMat δ p q)
    (hP : ∀ x : ∀ i, κ i, selQuad P x / 2 = ∑ i, r ⟨i, x i⟩) (x : ∀ i, κ i)
    (hx : ∑ i, c ⟨i, x i⟩ ≤ B) :
    Formal.Stats.BitAllocation.OPT
        (sepInstance c (fun p => a p + r p + δ p / 2 + ∑ q, S p q * zh q)) B ≤
      (((value a Q x + quad S zh / 2 : ℝ)) : WithTop ℝ) := by
  have h := Formal.Stats.BitAllocation.OPT_le
    (mem_sel_sepInstance c (fun p => a p + r p + δ p / 2 + ∑ q, S p q * zh q) x)
    (by simpa [Formal.Stats.BitAllocation.cost] using hx)
  refine h.trans ?_
  rw [WithTop.coe_le_coe]
  have := certificate_bound a r δ Q S P zh hS hsym hQ hP x
  simp only [Formal.Stats.BitAllocation.dist]
  linarith

/-- Monotonicity of `OPT` in the distortions (same costs): this is why a certificate whose
separable distortions dominate those of another gives a larger lower bound (T13). -/
theorem OPT_sepInstance_mono (c : Opt κ → ℕ) (d d' : Opt κ → ℝ) (hd : ∀ p, d p ≤ d' p) (B : ℕ) :
    Formal.Stats.BitAllocation.OPT (sepInstance c d) B ≤
      Formal.Stats.BitAllocation.OPT (sepInstance c d') B := by
  rw [Formal.Stats.BitAllocation.le_OPT_iff]
  intro y hy hc
  rw [Formal.Stats.BitAllocation.sel, Fintype.mem_piFinset] at hy
  have hk : ∀ i, ∃ k : κ i, (c ⟨i, k⟩, d' ⟨i, k⟩) = y i := fun i => by
    simpa [sepInstance] using hy i
  choose k hk using hk
  have hcost : Formal.Stats.BitAllocation.cost (fun i => (c ⟨i, k i⟩, d ⟨i, k i⟩)) =
      Formal.Stats.BitAllocation.cost y := by
    unfold Formal.Stats.BitAllocation.cost
    exact Finset.sum_congr rfl fun i _ => by rw [← hk i]
  have h := Formal.Stats.BitAllocation.OPT_le (mem_sel_sepInstance c d k) (hcost ▸ hc)
  refine h.trans ?_
  rw [WithTop.coe_le_coe]
  unfold Formal.Stats.BitAllocation.dist
  exact Finset.sum_le_sum fun i _ => by rw [← hk i]; exact hd _

/-- **T12 (Lagrangian form of the budget, via `LagrangeDual.lagrangian_le_primal`).** For `lam ≥ 0`
and a feasible selection, if each layer's bound `mn i` satisfies `mn i ≤ d ⟨i,k⟩ + lam c ⟨i,k⟩` for
all options, then `∑ mn - lam B ≤ ∑ d`. -/
theorem lagrangian_layer_bound (c : Opt κ → ℕ) (d : Opt κ → ℝ) (B : ℕ) (lam : ℝ) (hlam : 0 ≤ lam)
    (mn : Fin m → ℝ) (hmn : ∀ i (k : κ i), mn i ≤ d ⟨i, k⟩ + lam * c ⟨i, k⟩)
    (x : ∀ i, κ i) (hx : ∑ i, c ⟨i, x i⟩ ≤ B) :
    ∑ i, mn i - lam * B ≤ ∑ i, d ⟨i, x i⟩ := by
  have h := Formal.Stats.LagrangeDual.lagrangian_le_primal
    (fun x : ∀ i, κ i => ∑ i, d ⟨i, x i⟩)
    (fun (_ : Unit) x => (∑ i, (c ⟨i, x i⟩ : ℝ)) - B) (fun _ => lam) x
    (fun _ => by
      have : ((∑ i, c ⟨i, x i⟩ : ℕ) : ℝ) ≤ B := by exact_mod_cast hx
      push_cast at this
      linarith) (fun _ => hlam)
  unfold Formal.Stats.LagrangeDual.lagrangian at h
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  have h2 : ∑ i, mn i ≤ ∑ i, (d ⟨i, x i⟩ + lam * c ⟨i, x i⟩) :=
    Finset.sum_le_sum fun i _ => hmn i (x i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have hb : lam * ((∑ i, (c ⟨i, x i⟩ : ℝ)) - B) ≤ 0 := by
    have : ((∑ i, c ⟨i, x i⟩ : ℕ) : ℝ) ≤ B := by exact_mod_cast hx
    push_cast at this
    exact mul_nonpos_of_nonneg_of_nonpos hlam (by linarith)
  nlinarith [h, h2, hb]

end Budget

end Formal.Stats.BitAllocationInteractions
