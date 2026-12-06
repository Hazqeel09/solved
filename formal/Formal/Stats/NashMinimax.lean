import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Formal.Stats.Divergence

/-!
# Finite zero-sum games: minimax theorem, exploitability, and replicator KL conservation

Kernel-checked Lean 4 / Mathlib statements about a finite two-player zero-sum game with payoff
matrix `A : ι → κ → ℝ` (row player maximises, column player minimises):

* the elementary weak minimax inequality for finite games;
* von Neumann's minimax theorem (1928), obtained by specialising Mathlib's Sion minimax theorem
  (`Sion.exists_isSaddlePointOn`) to the two standard simplices;
* exploitability of a mixed profile is nonnegative and vanishes exactly at saddle points;
* the continuous-time replicator dynamics of a zero-sum bimatrix game with an interior equilibrium
  conserves `KL(x* ‖ x(t)) + KL(y* ‖ y(t))` (a classical fact for zero-sum bimatrix games, see Hofbauer 1996 and
  Hofbauer and Sigmund 1998; the time-derivative computation is carried out here for `HasDerivAt`
  solutions);
* two explicit small instances (3x3 rock-paper-scissors, asymmetric 2x2).
-/

namespace Formal.Stats.NashMinimax

open scoped BigOperators
open Solved.Stats

/-- Mixed-strategy expected payoff `x^T A y` of the row player. -/
def payoff {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

/-! ### Weak minimax inequality -/

/-- Weak minimax inequality for a finite game with real payoffs:
`sup_x inf_y f ≤ inf_y sup_x f`. Elementary (Mathlib has the complete-lattice form
`iSup₂_iInf₂_le_iInf₂_iSup₂`). -/
theorem weak_minimax_finite {X Y : Type*} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) :
    ⨆ x, ⨅ y, f x y ≤ ⨅ y, ⨆ x, f x y := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  apply ciSup_le
  intro x
  apply le_ciInf
  intro y
  calc ⨅ y', f x y' ≤ f x y := ciInf_le (Finite.bddBelow_range _) y
    _ ≤ ⨆ x', f x' y := le_ciSup (f := fun x' => f x' y) (Finite.bddAbove_range _) x

/-! ### von Neumann's minimax theorem via Sion -/

/-- The linear functional `x ↦ ∑ i, x i * c i`. -/
def lin {ι : Type*} [Fintype ι] (c : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i * c i
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_assoc]

lemma payoff_eq_lin_left {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ)
    (x : ι → ℝ) (y : κ → ℝ) :
    payoff A x y = lin (fun i => ∑ j, A i j * y j) x := by
  simp only [payoff, lin, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, mul_assoc]

lemma payoff_eq_lin_right {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ)
    (x : ι → ℝ) (y : κ → ℝ) :
    payoff A x y = lin (fun j => ∑ i, x i * A i j) y := by
  simp only [payoff, lin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma continuous_payoff {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) :
    Continuous (fun p : (ι → ℝ) × (κ → ℝ) => payoff A p.1 p.2) := by
  unfold payoff
  fun_prop

/-- **von Neumann's minimax theorem** (von Neumann 1928) for a finite zero-sum game with
nonempty strategy sets: there are mixed strategies `x*` and `y*` and a value `v` such that
`x*` guarantees `v` against every mixed `y'` and `y*` holds the row player to `v` against every
mixed `x'`. Proof: Sion's minimax theorem (`Sion.exists_isSaddlePointOn`) applied to the
bilinear (hence continuous, convex and concave in each variable) payoff on the two simplices. -/
theorem von_neumann_minimax {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (A : ι → κ → ℝ) :
    ∃ (xs : ι → ℝ) (ys : κ → ℝ) (v : ℝ),
      xs ∈ stdSimplex ℝ ι ∧ ys ∈ stdSimplex ℝ κ ∧
      (∀ y' ∈ stdSimplex ℝ κ, v ≤ payoff A xs y') ∧
      (∀ x' ∈ stdSimplex ℝ ι, payoff A x' ys ≤ v) := by
  classical
  obtain ⟨ys, hys, xs, hxs, h⟩ := Sion.exists_isSaddlePointOn
    (X := stdSimplex ℝ κ) (Y := stdSimplex ℝ ι) (f := fun y x => payoff A x y)
    (by
      obtain ⟨j⟩ := ‹Nonempty κ›
      exact ⟨_, single_mem_stdSimplex ℝ j⟩)
    (convex_stdSimplex ℝ κ) (isCompact_stdSimplex ℝ κ)
    (fun x _ => by
      have : Continuous (fun y : κ → ℝ => payoff A x y) :=
        (continuous_payoff A).comp (Continuous.prodMk continuous_const continuous_id)
      exact this.lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun x _ => by
      have : ConvexOn ℝ (stdSimplex ℝ κ) (fun y : κ → ℝ => payoff A x y) := by
        have := (lin (fun j => ∑ i, x i * A i j)).convexOn (convex_stdSimplex ℝ κ)
        simpa [payoff_eq_lin_right] using this
      exact this.quasiconvexOn)
    (convex_stdSimplex ℝ ι)
    (by
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨_, single_mem_stdSimplex ℝ i⟩)
    (isCompact_stdSimplex ℝ ι)
    (fun y _ => by
      have : Continuous (fun x : ι → ℝ => payoff A x y) :=
        (continuous_payoff A).comp (Continuous.prodMk continuous_id continuous_const)
      exact this.upperSemicontinuous.upperSemicontinuousOn _)
    (fun y _ => by
      have : ConcaveOn ℝ (stdSimplex ℝ ι) (fun x : ι → ℝ => payoff A x y) := by
        have := (lin (fun i => ∑ j, A i j * y j)).concaveOn (convex_stdSimplex ℝ ι)
        simpa [payoff_eq_lin_left] using this
      exact this.quasiconcaveOn)
  refine ⟨xs, ys, payoff A xs ys, hxs, hys, ?_, ?_⟩
  · intro y' hy'
    exact h y' hy' xs hxs
  · intro x' hx'
    exact h ys hys x' hx'

/-! ### Exploitability of a mixed profile -/

/-- Best pure-strategy payoff of the row player against the column mix `y`. -/
noncomputable def rowBR {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : ι → κ → ℝ) (y : κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j, A i j * y j)

/-- Best pure-strategy payoff (smallest payoff to the row player) of the column player
against the row mix `x`. -/
noncomputable def colBR {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (A : ι → κ → ℝ) (x : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => ∑ i, x i * A i j)

/-- Exploitability of the profile `(x, y)`: the total gain available from unilateral best
responses, `max_i (A y)_i - min_j (x^T A)_j`. -/
noncomputable def exploitability {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (A : ι → κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  rowBR A y - colBR A x

section Exploit

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
  (A : ι → κ → ℝ)

lemma payoff_le_rowBR {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) (y : κ → ℝ) :
    payoff A x y ≤ rowBR A y := by
  rw [payoff_eq_lin_left]
  change ∑ i, x i * (∑ j, A i j * y j) ≤ _
  calc ∑ i, x i * (∑ j, A i j * y j) ≤ ∑ i, x i * rowBR A y := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hx.1 i)
        exact Finset.le_sup' (fun i => ∑ j, A i j * y j) (Finset.mem_univ i)
    _ = rowBR A y := by rw [← Finset.sum_mul, hx.2, one_mul]

lemma colBR_le_payoff (x : ι → ℝ) {y : κ → ℝ} (hy : y ∈ stdSimplex ℝ κ) :
    colBR A x ≤ payoff A x y := by
  rw [payoff_eq_lin_right]
  change _ ≤ ∑ j, y j * (∑ i, x i * A i j)
  calc colBR A x = ∑ j, y j * colBR A x := by rw [← Finset.sum_mul, hy.2, one_mul]
    _ ≤ ∑ j, y j * (∑ i, x i * A i j) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hy.1 j)
        exact Finset.inf'_le (fun j => ∑ i, x i * A i j) (Finset.mem_univ j)

/-- Exploitability of any mixed profile is nonnegative. -/
theorem exploitability_nonneg {x : ι → ℝ} {y : κ → ℝ}
    (hx : x ∈ stdSimplex ℝ ι) (hy : y ∈ stdSimplex ℝ κ) :
    0 ≤ exploitability A x y := by
  unfold exploitability
  linarith [payoff_le_rowBR A hx y, colBR_le_payoff A x hy]

/-- Exploitability vanishes exactly at saddle points (mixed Nash equilibria) of the zero-sum
game. -/
theorem exploitability_eq_zero_iff {x : ι → ℝ} {y : κ → ℝ}
    (hx : x ∈ stdSimplex ℝ ι) (hy : y ∈ stdSimplex ℝ κ) :
    exploitability A x y = 0 ↔
      (∀ x' ∈ stdSimplex ℝ ι, payoff A x' y ≤ payoff A x y) ∧
      (∀ y' ∈ stdSimplex ℝ κ, payoff A x y ≤ payoff A x y') := by
  classical
  constructor
  · intro h
    have h' : rowBR A y = colBR A x := by unfold exploitability at h; linarith
    have h1 := payoff_le_rowBR A hx y
    have h2 := colBR_le_payoff A x hy
    refine ⟨fun x' hx' => ?_, fun y' hy' => ?_⟩
    · linarith [payoff_le_rowBR A hx' y]
    · linarith [colBR_le_payoff A x hy']
  · rintro ⟨h1, h2⟩
    have hr : rowBR A y ≤ payoff A x y := by
      refine Finset.sup'_le _ _ fun i _ => ?_
      have := h1 (Pi.single i 1) (single_mem_stdSimplex ℝ i)
      rw [payoff_eq_lin_left A (Pi.single i 1) y] at this
      have e : lin (fun i => ∑ j, A i j * y j) (Pi.single i 1) = ∑ j, A i j * y j := by
        simp [lin, Pi.single_apply]
      rwa [e] at this
    have hc : payoff A x y ≤ colBR A x := by
      refine Finset.le_inf' _ _ fun j _ => ?_
      have := h2 (Pi.single j 1) (single_mem_stdSimplex ℝ j)
      rw [payoff_eq_lin_right A x (Pi.single j 1)] at this
      have e : lin (fun j => ∑ i, x i * A i j) (Pi.single j 1) = ∑ i, x i * A i j := by
        simp [lin, Pi.single_apply]
      rwa [e] at this
    have := exploitability_nonneg A hx hy
    unfold exploitability at this ⊢
    linarith

end Exploit

/-! ### Replicator dynamics for a zero-sum bimatrix game -/

lemma finKL_eq_cross {ι : Type*} [Fintype ι] {c u : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hu : ∀ i, 0 < u i) :
    finKL c u = ∑ i, c i * (Real.log (c i) - Real.log (u i)) := by
  unfold finKL
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_div (ne_of_gt (hc i)) (ne_of_gt (hu i))]

lemma hasDerivAt_klcross {ι : Type*} [Fintype ι] (c : ι → ℝ) (u : ℝ → ι → ℝ) (d : ι → ℝ)
    (t : ℝ) (hu : ∀ i, 0 < u t i) (hd : ∀ i, HasDerivAt (fun s => u s i) (d i) t) :
    HasDerivAt (fun s => ∑ i, c i * (Real.log (c i) - Real.log (u s i)))
      (∑ i, c i * (-(d i / u t i))) t := by
  apply HasDerivAt.fun_sum
  intro i _
  have h1 := (hd i).log (ne_of_gt (hu i))
  exact (h1.const_sub (Real.log (c i))).const_mul (c i)

/-- **Replicator KL conservation** (classical; see Hofbauer 1996 and Hofbauer and Sigmund 1998, no section
pinpoint verified) for the continuous-time replicator dynamics of a zero-sum game with an
interior Nash equilibrium.

Setting: `A` is the row player's payoff matrix and the column player's payoff is `-A`. Let
`(xs, ys)` be a fully mixed profile with `A ys = v` componentwise and `xs^T A = v`
componentwise (an interior equilibrium with value `v`). Let `(x t, y t)` be strictly positive
simplex-valued solutions of
`x_i' = x_i ((A y)_i - x^T A y)`, `y_j' = y_j (x^T A y - (x^T A)_j)`.
Then `KL(xs ‖ x t) + KL(ys ‖ y t)` is independent of `t`. -/
theorem replicator_kl_conserved {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (xs : ι → ℝ) (ys : κ → ℝ) (v : ℝ)
    (hxs_pos : ∀ i, 0 < xs i) (hxs_sum : ∑ i, xs i = 1)
    (hys_pos : ∀ j, 0 < ys j) (hys_sum : ∑ j, ys j = 1)
    (hrow : ∀ i, ∑ j, A i j * ys j = v) (hcol : ∀ j, ∑ i, xs i * A i j = v)
    (x : ℝ → ι → ℝ) (y : ℝ → κ → ℝ)
    (hx_pos : ∀ t i, 0 < x t i) (hy_pos : ∀ t j, 0 < y t j)
    (hx_sum : ∀ t, ∑ i, x t i = 1) (hy_sum : ∀ t, ∑ j, y t j = 1)
    (hxd : ∀ t i, HasDerivAt (fun s => x s i)
      (x t i * ((∑ j, A i j * y t j) - payoff A (x t) (y t))) t)
    (hyd : ∀ t j, HasDerivAt (fun s => y s j)
      (y t j * (payoff A (x t) (y t) - ∑ i, x t i * A i j)) t) :
    ∀ s t, finKL xs (x t) + finKL ys (y t) = finKL xs (x s) + finKL ys (y s) := by
  have hH : ∀ t, HasDerivAt (fun s => finKL xs (x s) + finKL ys (y s)) 0 t := by
    intro t
    have e : (fun s => finKL xs (x s) + finKL ys (y s)) = fun s =>
        (∑ i, xs i * (Real.log (xs i) - Real.log (x s i))) +
        ∑ j, ys j * (Real.log (ys j) - Real.log (y s j)) := by
      funext s
      rw [finKL_eq_cross hxs_pos (hx_pos s), finKL_eq_cross hys_pos (hy_pos s)]
    rw [e]
    have h1 := hasDerivAt_klcross xs x _ t (hx_pos t) (hxd t)
    have h2 := hasDerivAt_klcross ys y _ t (hy_pos t) (hyd t)
    convert h1.add h2 using 1
    have e1 : ∑ i, xs i * (-(x t i * ((∑ j, A i j * y t j) - payoff A (x t) (y t)) / x t i))
        = payoff A (x t) (y t) - v := by
      have step : ∀ i, xs i * (-(x t i * ((∑ j, A i j * y t j) - payoff A (x t) (y t)) / x t i))
          = -(xs i * (∑ j, A i j * y t j)) + xs i * payoff A (x t) (y t) := by
        intro i
        rw [mul_div_cancel_left₀ _ (ne_of_gt (hx_pos t i))]
        ring
      simp_rw [step, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hxs_sum,
        one_mul]
      have : ∑ i, xs i * (∑ j, A i j * y t j) = v := by
        have : ∑ i, xs i * (∑ j, A i j * y t j) = ∑ j, y t j * (∑ i, xs i * A i j) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        rw [this]
        simp_rw [hcol, ← Finset.sum_mul, hy_sum, one_mul]
      rw [this]; ring
    have e2 : ∑ j, ys j * (-(y t j * (payoff A (x t) (y t) - ∑ i, x t i * A i j) / y t j))
        = v - payoff A (x t) (y t) := by
      have step : ∀ j, ys j * (-(y t j * (payoff A (x t) (y t) - ∑ i, x t i * A i j) / y t j))
          = -(ys j * payoff A (x t) (y t)) + ys j * (∑ i, x t i * A i j) := by
        intro j
        rw [mul_div_cancel_left₀ _ (ne_of_gt (hy_pos t j))]
        ring
      simp_rw [step, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hys_sum,
        one_mul]
      have : ∑ j, ys j * (∑ i, x t i * A i j) = v := by
        have : ∑ j, ys j * (∑ i, x t i * A i j) = ∑ i, x t i * (∑ j, A i j * ys j) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        simp_rw [hrow, ← Finset.sum_mul, hx_sum, one_mul]
      rw [this]; ring
    rw [e1, e2]; ring
  intro s t
  have hdiff : Differentiable ℝ (fun s => finKL xs (x s) + finKL ys (y s)) :=
    fun t => (hH t).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun t => (hH t).deriv) t s

/-! ### Explicit small instances -/

/-- 3x3 cyclic Rock-Paper-Scissors expected payoff for row `p` vs. column `q`. -/
def rpsPayoff (p1 p2 p3 q1 q2 q3 : ℝ) : ℝ :=
  p1 * (q3 - q2) + p2 * (q1 - q3) + p3 * (q2 - q1)

/-- Rock-paper-scissors instance: the uniform strategy guarantees payoff `0` against every
opponent vector `(q1, q2, q3)`, and each pure strategy gets `-1` against its counter. -/
theorem rps_uniform_guarantee (q1 q2 q3 : ℝ) :
    (rpsPayoff (1 / 3) (1 / 3) (1 / 3) q1 q2 q3 = 0) ∧
    (rpsPayoff 1 0 0 0 1 0 = -1) ∧
    (rpsPayoff 0 1 0 0 0 1 = -1) ∧
    (rpsPayoff 0 0 1 1 0 0 = -1) := by
  unfold rpsPayoff
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Asymmetric 2x2 instance. For `A = [[a, -b], [-c, d]]` with `a, b, c, d > 0` and
`D = a + b + c + d`, the mixes `p* = (c + d) / D` and `q* = (b + d) / D` lie in `(0, 1)`, and
`p*` earns `v* = (a d - b c) / D` against every column mix `q`, while every row mix `p`
earns `v*` against `q*`. (So `(p*, q*)` is a saddle point of value `v*`.) -/
theorem two_by_two_saddle (a b c d p q : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let D := a + b + c + d
    let pStar := (c + d) / D
    let qStar := (b + d) / D
    let vStar := (a * d - b * c) / D
    let u := fun x y => x * (a * y - b * (1 - y)) + (1 - x) * (-c * y + d * (1 - y))
    (0 < pStar ∧ pStar < 1) ∧
    (0 < qStar ∧ qStar < 1) ∧
    (u pStar q = vStar) ∧
    (u p qStar = vStar) := by
  dsimp only
  have hD : 0 < a + b + c + d := by linarith
  have hDne : a + b + c + d ≠ 0 := ne_of_gt hD
  refine ⟨⟨div_pos (by linarith) hD, (div_lt_one hD).mpr (by linarith)⟩,
          ⟨div_pos (by linarith) hD, (div_lt_one hD).mpr (by linarith)⟩, ?_, ?_⟩
  · field_simp [hDne]
    ring
  · field_simp [hDne]
    ring

end Formal.Stats.NashMinimax
