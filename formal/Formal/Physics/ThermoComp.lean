import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Van 't Hoff least squares, heat-capacity window, Gibbs-Bogoliubov identities

Contents (see `results/thermo-compensation-barriers/PROOF.md`):
1. `ols_unique_minimizer`, `vant_hoff_statistical_eec`: the least-squares fit of `y` on `x = 1/T`
   is the unique minimizer of the residual sum of squares; for uncorrelated equal-variance
   noise on a finite probability space, the covariances of the estimators
   `ΔĤ = -R b̂`, `ΔŜ = R â` give `Var ΔĤ / Cov(ΔĤ, ΔŜ) = T_hm` and `ρ² = x̄² / (x̄² + s_x²)`, with
   the Popoviciu bound on `s_x²` and a floor on `ρ²` for a narrow temperature window.
2. `heat_capacity_window`: constant-`ΔC_p` free energy is maximal exactly at `T_s`, with
   two-sided quadratic bounds.
3. `gibbs_bogoliubov_reorg`, `jeffreys_work_dissipation`: finite-state identities.
4. `isoequilibrium_detuning`: an elementary algebraic identity.
-/

namespace Formal.Physics.ThermoComp

open Real
open scoped BigOperators

/-! ## Section 1: Van 't Hoff least squares and the statistical compensation artifact

Model. Observations `y i = ln K(T i)` at temperatures `T i`, regressed on `x i = 1 / T i` by
ordinary least squares, `y ≈ a + b x`, with `b = -ΔH / R` and `a = ΔS / R` (`R > 0` the gas
constant). The estimators are the minimizer of the sum of squared residuals; the noise is
modelled on a finite probability space `(Ω, P)` by random variables `Y i` that are
uncorrelated with common variance `σsq` (the means of `Y i` are arbitrary). -/

section VantHoff

variable {ι : Type*}

/-- Mean of the regressors `x` over `s`. -/
noncomputable def xbar (s : Finset ι) (x : ι → ℝ) : ℝ := (∑ i ∈ s, x i) / (s.card : ℝ)

/-- Centered sum of squares of the regressors. -/
noncomputable def Sxx (s : Finset ι) (x : ι → ℝ) : ℝ := ∑ i ∈ s, (x i - xbar s x) ^ 2

/-- Sum of squared residuals of the line `a + b x` against data `y`. -/
def ssr (s : Finset ι) (x y : ι → ℝ) (a b : ℝ) : ℝ := ∑ i ∈ s, (y i - a - b * x i) ^ 2

/-- Weight of `y i` in the least-squares slope. -/
noncomputable def slopeW (s : Finset ι) (x : ι → ℝ) (i : ι) : ℝ := (x i - xbar s x) / Sxx s x

/-- Weight of `y i` in the least-squares intercept. -/
noncomputable def interceptW (s : Finset ι) (x : ι → ℝ) (i : ι) : ℝ :=
  1 / (s.card : ℝ) - xbar s x * slopeW s x i

/-- Least-squares slope, as a linear form in the data. -/
noncomputable def olsSlope (s : Finset ι) (x y : ι → ℝ) : ℝ := ∑ i ∈ s, slopeW s x i * y i

/-- Least-squares intercept, as a linear form in the data. -/
noncomputable def olsIntercept (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, interceptW s x i * y i

lemma sum_x_eq (s : Finset ι) (x : ι → ℝ) (hn : s.Nonempty) :
    ∑ i ∈ s, x i = (s.card : ℝ) * xbar s x := by
  have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  unfold xbar
  field_simp

lemma sum_x_sq_eq (s : Finset ι) (x : ι → ℝ) (hn : s.Nonempty) :
    ∑ i ∈ s, x i ^ 2 = Sxx s x + (s.card : ℝ) * xbar s x ^ 2 := by
  unfold Sxx
  have h : ∀ i, (x i - xbar s x) ^ 2 = x i ^ 2 - 2 * xbar s x * x i + xbar s x ^ 2 :=
    fun i => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, sum_x_eq s x hn]
  ring

lemma sum_slopeW (s : Finset ι) (x : ι → ℝ) (hn : s.Nonempty) : ∑ i ∈ s, slopeW s x i = 0 := by
  unfold slopeW
  rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_x_eq s x hn, Finset.sum_const,
    nsmul_eq_mul]
  simp

lemma sum_slopeW_sq (s : Finset ι) (x : ι → ℝ) (hS : 0 < Sxx s x) :
    ∑ i ∈ s, slopeW s x i ^ 2 = 1 / Sxx s x := by
  unfold slopeW
  simp_rw [div_pow]
  rw [← Finset.sum_div]
  have : ∑ i ∈ s, (x i - xbar s x) ^ 2 = Sxx s x := rfl
  rw [this]
  field_simp

lemma sum_interceptW_mul_slopeW (s : Finset ι) (x : ι → ℝ) (hn : s.Nonempty)
    (hS : 0 < Sxx s x) :
    ∑ i ∈ s, interceptW s x i * slopeW s x i = -(xbar s x / Sxx s x) := by
  unfold interceptW
  have h : ∀ i, (1 / (s.card : ℝ) - xbar s x * slopeW s x i) * slopeW s x i =
      (1 / (s.card : ℝ)) * slopeW s x i - xbar s x * slopeW s x i ^ 2 := fun i => by ring
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_slopeW s x hn, sum_slopeW_sq s x hS]
  field_simp
  ring

lemma sum_interceptW_sq (s : Finset ι) (x : ι → ℝ) (hn : s.Nonempty) (hS : 0 < Sxx s x) :
    ∑ i ∈ s, interceptW s x i ^ 2 = 1 / (s.card : ℝ) + xbar s x ^ 2 / Sxx s x := by
  unfold interceptW
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  have h : ∀ i, (1 / (s.card : ℝ) - xbar s x * slopeW s x i) ^ 2 =
      (1 / (s.card : ℝ)) ^ 2 - 2 * (xbar s x / (s.card : ℝ)) * slopeW s x i +
        xbar s x ^ 2 * slopeW s x i ^ 2 := fun i => by field_simp; ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_slopeW s x hn, sum_slopeW_sq s x hS, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- The slope `b̂` satisfies `Sxx * b̂ = ∑ (x i - x̄) y i`. -/
lemma olsSlope_mul_Sxx (s : Finset ι) (x y : ι → ℝ) (hS : 0 < Sxx s x) :
    olsSlope s x y * Sxx s x = ∑ i ∈ s, (x i - xbar s x) * y i := by
  unfold olsSlope slopeW
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- The intercept satisfies `â = ȳ - x̄ b̂`. -/
lemma olsIntercept_eq (s : Finset ι) (x y : ι → ℝ) :
    olsIntercept s x y = (∑ i ∈ s, y i) / (s.card : ℝ) - xbar s x * olsSlope s x y := by
  unfold olsIntercept interceptW olsSlope
  have h : ∀ i ∈ s, (1 / (s.card : ℝ) - xbar s x * slopeW s x i) * y i =
      y i / (s.card : ℝ) - xbar s x * (slopeW s x i * y i) := fun i _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]

/-- First normal equation: the least-squares residuals sum to zero. -/
lemma ols_normal_one (s : Finset ι) (x y : ι → ℝ) (hn : s.Nonempty) :
    ∑ i ∈ s, (y i - olsIntercept s x y - olsSlope s x y * x i) = 0 := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, sum_x_eq s x hn, olsIntercept_eq]
  field_simp
  ring

/-- Second normal equation: the least-squares residuals are orthogonal to the regressor. -/
lemma ols_normal_two (s : Finset ι) (x y : ι → ℝ) (hn : s.Nonempty) (hS : 0 < Sxx s x) :
    ∑ i ∈ s, x i * (y i - olsIntercept s x y - olsSlope s x y * x i) = 0 := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  have h1 : ∑ i ∈ s, x i * (y i - olsIntercept s x y - olsSlope s x y * x i) =
      ∑ i ∈ s, x i * y i - olsIntercept s x y * ∑ i ∈ s, x i -
        olsSlope s x y * ∑ i ∈ s, x i ^ 2 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    refine congrArg₂ _ (congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => by ring))
      (Finset.sum_congr rfl fun i _ => by ring)
  have h2 : olsSlope s x y * Sxx s x = ∑ i ∈ s, x i * y i - xbar s x * ∑ i ∈ s, y i := by
    rw [olsSlope_mul_Sxx s x y hS]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, sum_x_eq s x hn, sum_x_sq_eq s x hn, olsIntercept_eq]
  have hy : (∑ i ∈ s, y i) / (s.card : ℝ) * (s.card : ℝ) = ∑ i ∈ s, y i := by field_simp
  linear_combination (-1 : ℝ) * h2 - xbar s x * hy

/-- Expansion of the squared-residual functional around the least-squares fit. -/
lemma ssr_expand (s : Finset ι) (x y : ι → ℝ) (hn : s.Nonempty) (hS : 0 < Sxx s x) (a b : ℝ) :
    ssr s x y a b = ssr s x y (olsIntercept s x y) (olsSlope s x y) +
      (s.card : ℝ) * ((a - olsIntercept s x y) + (b - olsSlope s x y) * xbar s x) ^ 2 +
      Sxx s x * (b - olsSlope s x y) ^ 2 := by
  have n1 := ols_normal_one s x y hn
  have n2 := ols_normal_two s x y hn hS
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = olsIntercept s x y := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ b0, b0 = olsSlope s x y := ⟨_, rfl⟩
  rw [← ha0, ← hb0] at n1 n2
  rw [← ha0, ← hb0]
  have h1 : ∀ i, (y i - a - b * x i) ^ 2 =
      (y i - a0 - b0 * x i) ^ 2 - 2 * (a - a0) * (y i - a0 - b0 * x i) -
        2 * (b - b0) * (x i * (y i - a0 - b0 * x i)) + ((a - a0) + (b - b0) * x i) ^ 2 := by
    intro i; ring
  have h2 : ∑ i ∈ s, ((a - a0) + (b - b0) * x i) ^ 2 =
      (s.card : ℝ) * ((a - a0) + (b - b0) * xbar s x) ^ 2 + Sxx s x * (b - b0) ^ 2 := by
    have : ∀ i, ((a - a0) + (b - b0) * x i) ^ 2 =
        (a - a0) ^ 2 + 2 * ((a - a0) * (b - b0)) * x i + (b - b0) ^ 2 * x i ^ 2 := fun i => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      sum_x_eq s x hn, sum_x_sq_eq s x hn]
    ring
  unfold ssr
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, n1, n2, h2]
  ring

/-- **Least squares.** For data `y` and non-constant regressors (`Sxx > 0`), the pair
`(olsIntercept, olsSlope)` is the unique minimizer of the sum of squared residuals. -/
theorem ols_unique_minimizer (s : Finset ι) (x y : ι → ℝ) (hn : s.Nonempty) (hS : 0 < Sxx s x)
    (a b : ℝ) :
    ssr s x y (olsIntercept s x y) (olsSlope s x y) ≤ ssr s x y a b ∧
      (ssr s x y a b = ssr s x y (olsIntercept s x y) (olsSlope s x y) ↔
        a = olsIntercept s x y ∧ b = olsSlope s x y) := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hn.card_pos
  have hexp := ssr_expand s x y hn hS a b
  have h1 : 0 ≤ (s.card : ℝ) * ((a - olsIntercept s x y) + (b - olsSlope s x y) * xbar s x) ^ 2 :=
    mul_nonneg hc.le (sq_nonneg _)
  have h2 : 0 ≤ Sxx s x * (b - olsSlope s x y) ^ 2 := mul_nonneg hS.le (sq_nonneg _)
  refine ⟨by linarith, ⟨fun heq => ?_, fun ⟨ha, hb⟩ => by rw [ha, hb]⟩⟩
  have h3 : Sxx s x * (b - olsSlope s x y) ^ 2 = 0 := by linarith
  have h4 : (s.card : ℝ) * ((a - olsIntercept s x y) + (b - olsSlope s x y) * xbar s x) ^ 2 = 0 :=
    by linarith
  have hb : b - olsSlope s x y = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hS.ne'
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
  have ha : (a - olsIntercept s x y) + (b - olsSlope s x y) * xbar s x = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h hc.ne'
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
  rw [hb] at ha
  constructor <;> linarith

section Noise

variable {Ω : Type*} [Fintype Ω]

/-- Expectation on a finite probability space with weights `P`. -/
def expect (P : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ ω, P ω * f ω

/-- Covariance `E[UV] - E[U] E[V]` on a finite probability space. -/
def covar (P : Ω → ℝ) (U V : Ω → ℝ) : ℝ := expect P (fun ω => U ω * V ω) - expect P U * expect P V

lemma covar_comm (P : Ω → ℝ) (U V : Ω → ℝ) : covar P U V = covar P V U := by
  unfold covar expect
  simp_rw [mul_comm (U _) (V _)]
  ring

/-- Covariance is linear in its first argument. -/
lemma covar_sum_left (P : Ω → ℝ) (s : Finset ι) (u : ι → ℝ) (Y : ι → Ω → ℝ) (V : Ω → ℝ) :
    covar P (fun ω => ∑ i ∈ s, u i * Y i ω) V = ∑ i ∈ s, u i * covar P (Y i) V := by
  unfold covar expect
  have e1 : ∀ ω, P ω * ((∑ i ∈ s, u i * Y i ω) * V ω) =
      ∑ i ∈ s, u i * (P ω * (Y i ω * V ω)) := by
    intro ω
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ ω, P ω * (∑ i ∈ s, u i * Y i ω) = ∑ i ∈ s, u i * ∑ ω, P ω * Y i ω := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun ω _ => by ring
  have e3 : ∑ ω, P ω * ((∑ i ∈ s, u i * Y i ω) * V ω) =
      ∑ i ∈ s, u i * ∑ ω, P ω * (Y i ω * V ω) := by
    rw [Finset.sum_congr rfl fun ω _ => e1 ω, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [e3, e2, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Covariance of two linear forms in random variables `Y i`. -/
lemma covar_linear (P : Ω → ℝ) (s : Finset ι) (u v : ι → ℝ) (Y : ι → Ω → ℝ) :
    covar P (fun ω => ∑ i ∈ s, u i * Y i ω) (fun ω => ∑ j ∈ s, v j * Y j ω) =
      ∑ i ∈ s, ∑ j ∈ s, u i * v j * covar P (Y i) (Y j) := by
  rw [covar_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covar_comm, covar_sum_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [covar_comm]
  ring


/-- Covariance of linear forms under uncorrelated, equal-variance noise. -/
lemma covar_isotropic [DecidableEq ι] (P : Ω → ℝ) (s : Finset ι) (u v : ι → ℝ) (Y : ι → Ω → ℝ)
    (σsq : ℝ) (hY : ∀ i ∈ s, ∀ j ∈ s, covar P (Y i) (Y j) = if i = j then σsq else 0) :
    covar P (fun ω => ∑ i ∈ s, u i * Y i ω) (fun ω => ∑ j ∈ s, v j * Y j ω) =
      σsq * ∑ i ∈ s, u i * v i := by
  rw [covar_linear, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_congr rfl fun j hj => by rw [hY i hi j hj]]
  simp_rw [mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, hi, ite_true]
  ring

end Noise

/-- Dispersion of inverse temperatures (Popoviciu) and the resulting floor on `ρ²`. -/
lemma dispersion_floor (s : Finset ι) (x : ι → ℝ) (Tmin Tmax : ℝ) (hn : s.Nonempty)
    (hTmin : 0 < Tmin) (hTle : Tmin ≤ Tmax)
    (hx : ∀ i ∈ s, Tmax⁻¹ ≤ x i ∧ x i ≤ Tmin⁻¹) (hS : 0 < Sxx s x) :
    Sxx s x / (s.card : ℝ) ≤ ((Tmax - Tmin) / (2 * Tmin * Tmax)) ^ 2 ∧
    1 / (1 + ((Tmax - Tmin) / (2 * Tmin)) ^ 2) ≤
      xbar s x ^ 2 / (xbar s x ^ 2 + Sxx s x / (s.card : ℝ)) := by
  have hn_pos : (0 : ℝ) < s.card := by exact_mod_cast hn.card_pos
  have hTmax_pos : 0 < Tmax := lt_of_lt_of_le hTmin hTle
  have hxbar_ge : Tmax⁻¹ ≤ xbar s x := by
    unfold xbar
    rw [le_div_iff₀ hn_pos]
    calc Tmax⁻¹ * (s.card : ℝ) = ∑ _i ∈ s, Tmax⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ s, x i := Finset.sum_le_sum (fun i hi => (hx i hi).1)
  have hxbar_pos : 0 < xbar s x := lt_of_lt_of_le (inv_pos.mpr hTmax_pos) hxbar_ge
  have hsx2_pos : 0 < Sxx s x / (s.card : ℝ) := div_pos hS hn_pos
  have hpop : Sxx s x / (s.card : ℝ) ≤ ((Tmax - Tmin) / (2 * Tmin * Tmax)) ^ 2 := by
    obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = (Tmin⁻¹ + Tmax⁻¹) / 2 := ⟨_, rfl⟩
    have hshift : ∑ i ∈ s, (x i - xbar s x) ^ 2 ≤ ∑ i ∈ s, (x i - m) ^ 2 := by
      have hzero : ∑ i ∈ s, (x i - xbar s x) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sum_x_eq s x hn]
        ring
      have hdecomp : ∑ i ∈ s, (x i - m) ^ 2 =
          (∑ i ∈ s, (x i - xbar s x) ^ 2) + (s.card : ℝ) * (xbar s x - m) ^ 2 := by
        have h1 : ∑ i ∈ s, (x i - m) ^ 2 =
            ∑ i ∈ s, ((x i - xbar s x) ^ 2 + 2 * (xbar s x - m) * (x i - xbar s x) +
              (xbar s x - m) ^ 2) := by
          refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hzero,
          mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      linarith [mul_nonneg hn_pos.le (sq_nonneg (xbar s x - m))]
    have hrad : (Tmin⁻¹ - Tmax⁻¹) / 2 = (Tmax - Tmin) / (2 * Tmin * Tmax) := by
      field_simp [ne_of_gt hTmin, ne_of_gt hTmax_pos]
    have hpoint : ∀ i ∈ s, (x i - m) ^ 2 ≤ ((Tmax - Tmin) / (2 * Tmin * Tmax)) ^ 2 := by
      intro i hi
      obtain ⟨hlo, hhi⟩ := hx i hi
      rw [← hrad]
      have h1 : -((Tmin⁻¹ - Tmax⁻¹) / 2) ≤ x i - m := by rw [hm_def]; linarith
      have h2 : x i - m ≤ (Tmin⁻¹ - Tmax⁻¹) / 2 := by rw [hm_def]; linarith
      nlinarith
    have hsum_le : ∑ i ∈ s, (x i - m) ^ 2 ≤
        (s.card : ℝ) * ((Tmax - Tmin) / (2 * Tmin * Tmax)) ^ 2 := by
      calc ∑ i ∈ s, (x i - m) ^ 2
          ≤ ∑ _i ∈ s, ((Tmax - Tmin) / (2 * Tmin * Tmax)) ^ 2 := Finset.sum_le_sum hpoint
        _ = (s.card : ℝ) * ((Tmax - Tmin) / (2 * Tmin * Tmax)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    unfold Sxx
    rw [div_le_iff₀ hn_pos]
    linarith [hshift, hsum_le]
  refine ⟨hpop, ?_⟩
  have hratio : Sxx s x / (s.card : ℝ) / xbar s x ^ 2 ≤ ((Tmax - Tmin) / (2 * Tmin)) ^ 2 := by
    have hxsq_ge : (Tmax⁻¹) ^ 2 ≤ xbar s x ^ 2 := by
      nlinarith [hxbar_ge, inv_pos.mpr hTmax_pos]
    have hdiv1 : Sxx s x / (s.card : ℝ) / xbar s x ^ 2 ≤
        ((Tmax - Tmin) / (2 * Tmin * Tmax)) ^ 2 / (Tmax⁻¹) ^ 2 :=
      div_le_div₀ (sq_nonneg _) hpop (sq_pos_of_pos (inv_pos.mpr hTmax_pos)) hxsq_ge
    have hsimp : ((Tmax - Tmin) / (2 * Tmin * Tmax)) ^ 2 / (Tmax⁻¹) ^ 2 =
        ((Tmax - Tmin) / (2 * Tmin)) ^ 2 := by
      field_simp [ne_of_gt hTmin, ne_of_gt hTmax_pos]
    linarith [hdiv1, hsimp]
  have hrew : xbar s x ^ 2 / (xbar s x ^ 2 + Sxx s x / (s.card : ℝ)) =
      1 / (1 + Sxx s x / (s.card : ℝ) / xbar s x ^ 2) := by
    have hden : 0 < xbar s x ^ 2 + Sxx s x / (s.card : ℝ) := by positivity
    field_simp [ne_of_gt (sq_pos_of_pos hxbar_pos), ne_of_gt hden]
  rw [hrew]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)

/-- **Van 't Hoff statistical enthalpy-entropy compensation (Krug-Hunter-Grieger).**
Let `y i = ln K(T i)` be regressed on `x i = 1 / T i` by least squares, with enthalpy and
entropy estimates `ΔĤ = -R b̂`, `ΔŜ = R â` (`b̂`, `â` the least-squares slope and intercept,
unique minimizers by `ols_unique_minimizer`). If the `Y i` are uncorrelated with common variance
`σsq > 0`, then the covariances of the *estimators* satisfy
`Var(ΔĤ) / Cov(ΔĤ, ΔŜ) = 1 / x̄ = T_hm`, `ρ² = x̄² / (x̄² + s_x²)`, and, for temperatures in
`[Tmin, Tmax]`, `s_x² ≤ ((Tmax - Tmin) / (2 Tmin Tmax))²` (Popoviciu) and
`ρ² ≥ 1 / (1 + ((Tmax - Tmin) / (2 Tmin))²)`, where `s_x² = Sxx / n`. -/
theorem vant_hoff_statistical_eec [DecidableEq ι] {Ω : Type*} [Fintype Ω]
    (s : Finset ι) (T x : ι → ℝ) (Tmin Tmax R σsq : ℝ) (P : Ω → ℝ) (Y : ι → Ω → ℝ)
    (hn : 2 ≤ s.card) (hR : 0 < R) (hσ : 0 < σsq) (hTmin : 0 < Tmin) (hTle : Tmin ≤ Tmax)
    (hTrange : ∀ i ∈ s, Tmin ≤ T i ∧ T i ≤ Tmax) (hx : ∀ i, x i = (T i)⁻¹)
    (hS : 0 < Sxx s x)
    (hY : ∀ i ∈ s, ∀ j ∈ s, covar P (Y i) (Y j) = if i = j then σsq else 0) :
    let ΔH : Ω → ℝ := fun ω => -R * olsSlope s x (fun i => Y i ω)
    let ΔS : Ω → ℝ := fun ω => R * olsIntercept s x (fun i => Y i ω)
    (covar P ΔH ΔH / covar P ΔH ΔS = (xbar s x)⁻¹) ∧
    (covar P ΔH ΔS ^ 2 / (covar P ΔH ΔH * covar P ΔS ΔS) =
      xbar s x ^ 2 / (xbar s x ^ 2 + Sxx s x / (s.card : ℝ))) ∧
    (Sxx s x / (s.card : ℝ) ≤ ((Tmax - Tmin) / (2 * Tmin * Tmax)) ^ 2) ∧
    (1 / (1 + ((Tmax - Tmin) / (2 * Tmin)) ^ 2) ≤
      covar P ΔH ΔS ^ 2 / (covar P ΔH ΔH * covar P ΔS ΔS)) := by
  intro ΔH ΔS
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  have hn_pos : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  have hTmax_pos : 0 < Tmax := lt_of_lt_of_le hTmin hTle
  have hx_range : ∀ i ∈ s, Tmax⁻¹ ≤ x i ∧ x i ≤ Tmin⁻¹ := by
    intro i hi
    obtain ⟨h1, h2⟩ := hTrange i hi
    have hTi_pos : 0 < T i := lt_of_lt_of_le hTmin h1
    rw [hx i]
    exact ⟨inv_anti₀ hTi_pos h2, inv_anti₀ hTmin h1⟩
  obtain ⟨hpop, hfloor⟩ := dispersion_floor s x Tmin Tmax hne hTmin hTle hx_range hS
  have hxbar_pos : 0 < xbar s x := by
    have hge : Tmax⁻¹ ≤ xbar s x := by
      unfold xbar
      rw [le_div_iff₀ hn_pos]
      calc Tmax⁻¹ * (s.card : ℝ) = ∑ _i ∈ s, Tmax⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ s, x i := Finset.sum_le_sum (fun i hi => (hx_range i hi).1)
    exact lt_of_lt_of_le (inv_pos.mpr hTmax_pos) hge
  -- ΔĤ, ΔŜ as linear forms in the noise variables
  have hΔH : ΔH = fun ω => ∑ i ∈ s, (-R * slopeW s x i) * Y i ω := by
    funext ω
    simp only [ΔH, olsSlope, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hΔS : ΔS = fun ω => ∑ i ∈ s, (R * interceptW s x i) * Y i ω := by
    funext ω
    simp only [ΔS, olsIntercept, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hvarH : covar P ΔH ΔH = σsq * R ^ 2 / Sxx s x := by
    rw [hΔH, covar_isotropic P s _ _ Y σsq hY]
    have : ∀ i, (-R * slopeW s x i) * (-R * slopeW s x i) = R ^ 2 * slopeW s x i ^ 2 :=
      fun i => by ring
    simp_rw [this, ← Finset.mul_sum, sum_slopeW_sq s x hS]
    field_simp
  have hcov : covar P ΔH ΔS = σsq * R ^ 2 * xbar s x / Sxx s x := by
    rw [hΔH, hΔS, covar_isotropic P s _ _ Y σsq hY]
    have : ∀ i, (-R * slopeW s x i) * (R * interceptW s x i) =
        -(R ^ 2) * (interceptW s x i * slopeW s x i) := fun i => by ring
    simp_rw [this, ← Finset.mul_sum, sum_interceptW_mul_slopeW s x hne hS]
    field_simp
  have hvarS : covar P ΔS ΔS = σsq * R ^ 2 * (1 / (s.card : ℝ) + xbar s x ^ 2 / Sxx s x) := by
    rw [hΔS, covar_isotropic P s _ _ Y σsq hY]
    have : ∀ i, (R * interceptW s x i) * (R * interceptW s x i) = R ^ 2 * interceptW s x i ^ 2 :=
      fun i => by ring
    simp_rw [this, ← Finset.mul_sum, sum_interceptW_sq s x hne hS]
    ring
  have hσR : 0 < σsq * R ^ 2 := by positivity
  have hrho : covar P ΔH ΔS ^ 2 / (covar P ΔH ΔH * covar P ΔS ΔS) =
      xbar s x ^ 2 / (xbar s x ^ 2 + Sxx s x / (s.card : ℝ)) := by
    rw [hvarH, hcov, hvarS]
    have hden1 : 0 < xbar s x ^ 2 + Sxx s x / (s.card : ℝ) := by positivity
    have hden2 : 0 < 1 / (s.card : ℝ) + xbar s x ^ 2 / Sxx s x := by positivity
    field_simp [ne_of_gt hσR, ne_of_gt hS, ne_of_gt hn_pos, ne_of_gt hden1, ne_of_gt hden2]
    ring
  refine ⟨?_, hrho, hpop, by rw [hrho]; exact hfloor⟩
  rw [hvarH, hcov]
  field_simp [ne_of_gt hσR, ne_of_gt hS, ne_of_gt hxbar_pos]

end VantHoff

/-! ## Section 2: Constant-ΔC_p Gibbs-Helmholtz Stability Window & Quadratic Envelopes -/

/-- Constant-`ΔC_p` Gibbs-Helmholtz free energy referenced to the entropy-zero temperature `T_s`. -/
noncomputable def gibbsCp (ΔHs ΔCp Ts T : ℝ) : ℝ :=
  ΔHs + ΔCp * ((T - Ts) - T * Real.log (T / Ts))

lemma half_one_sub_inv_sq_le_log (u : ℝ) (hu : 0 < u) :
    (1 - (u ^ 2)⁻¹) / 2 ≤ Real.log u := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  have h1 : 1 - (u ^ 2)⁻¹ ≤ Real.log (u ^ 2) := Real.one_sub_inv_le_log_of_pos hu2
  have h2 : Real.log (u ^ 2) = 2 * Real.log u := by
    rw [sq, Real.log_mul (ne_of_gt hu) (ne_of_gt hu)]; ring
  linarith

lemma phi_deriv (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun t => t * Real.log t - t + 1) (Real.log u) u := by
  have h1 : HasDerivAt (fun t => t * Real.log t) (1 * Real.log u + u * u⁻¹) u :=
    (hasDerivAt_id u).mul (Real.hasDerivAt_log (ne_of_gt hu))
  have h2 : HasDerivAt (fun t => t * Real.log t - t + 1) (1 * Real.log u + u * u⁻¹ - 1 + 0) u :=
    (h1.sub (hasDerivAt_id u)).add (hasDerivAt_const u (1 : ℝ))
  convert h2 using 1
  field_simp [ne_of_gt hu]
  ring

lemma quad_over_u_deriv (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun t => (t - 1) ^ 2 / (2 * t)) ((1 - (u ^ 2)⁻¹) / 2) u := by
  have hnum : HasDerivAt (fun t => (t - 1) ^ 2) (2 * (u - 1)) u := by
    have hsub : HasDerivAt (fun t => t - 1) 1 u := (hasDerivAt_id u).sub_const 1
    have hmul : HasDerivAt (fun t => (t - 1) * (t - 1)) (1 * (u - 1) + (u - 1) * 1) u :=
      hsub.mul hsub
    convert hmul using 1
    · ext t; ring
    · ring
  have hden : HasDerivAt (fun t => 2 * t) 2 u := by
    simpa using (hasDerivAt_id u).const_mul 2
  have hq := hnum.div hden (ne_of_gt (by positivity : (0 : ℝ) < 2 * u))
  convert hq using 1
  field_simp [ne_of_gt hu]
  ring

lemma half_sq_deriv (u : ℝ) : HasDerivAt (fun t => (t - 1) ^ 2 / 2) (u - 1) u := by
  have hsub : HasDerivAt (fun t => t - 1) 1 u := (hasDerivAt_id u).sub_const 1
  have hmul : HasDerivAt (fun t => (t - 1) * (t - 1)) (1 * (u - 1) + (u - 1) * 1) u :=
    hsub.mul hsub
  have hsq : HasDerivAt (fun t => (t - 1) ^ 2) (2 * (u - 1)) u := by
    convert hmul using 1
    · ext t; ring
    · ring
  convert hsq.div_const 2 using 1
  ring

lemma phi_quad_bounds (u : ℝ) (hu : 0 < u) :
    (u - 1) ^ 2 / (2 * max u 1) ≤ u * Real.log u - u + 1 ∧
    u * Real.log u - u + 1 ≤ (u - 1) ^ 2 / (2 * min u 1) := by
  by_cases hge : 1 ≤ u
  · rw [max_eq_left hge, min_eq_right hge, mul_one]
    constructor
    · -- Lower bound for u ≥ 1: g(t) = (t log t - t + 1) - (t - 1)^2 / (2 t) ≥ 0
      set g : ℝ → ℝ := fun t => (t * Real.log t - t + 1) - (t - 1) ^ 2 / (2 * t)
      have hg_deriv : ∀ t > 0, HasDerivAt g (Real.log t - (1 - (t ^ 2)⁻¹) / 2) t :=
        fun t ht => (phi_deriv t ht).sub (quad_over_u_deriv t ht)
      have hmono : MonotoneOn g (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · intro t ht
          exact (hg_deriv t (lt_of_lt_of_le one_pos ht)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          exact (hg_deriv t (lt_trans one_pos ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht_pos : 0 < t := lt_trans one_pos ht
          rw [(hg_deriv t ht_pos).deriv]
          linarith [half_one_sub_inv_sq_le_log t ht_pos]
      have h0 : g 1 = 0 := by simp [g]
      have := hmono (Set.mem_Ici.mpr le_rfl) hge hge
      simp only [g] at this h0
      linarith
    · -- Upper bound for u ≥ 1: h(t) = (t - 1)^2 / 2 - (t log t - t + 1) ≥ 0
      set h : ℝ → ℝ := fun t => (t - 1) ^ 2 / 2 - (t * Real.log t - t + 1)
      have hderiv : ∀ t > 0, HasDerivAt h ((t - 1) - Real.log t) t :=
        fun t ht => (half_sq_deriv t).sub (phi_deriv t ht)
      have hmono : MonotoneOn h (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · intro t ht
          exact (hderiv t (lt_of_lt_of_le one_pos ht)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          exact (hderiv t (lt_trans one_pos ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht_pos : 0 < t := lt_trans one_pos ht
          rw [(hderiv t ht_pos).deriv]
          linarith [Real.log_le_sub_one_of_pos ht_pos]
      have h0 : h 1 = 0 := by simp [h]
      have := hmono (Set.mem_Ici.mpr le_rfl) hge hge
      simp only [h] at this h0
      linarith
  · push Not at hge
    have hle : u ≤ 1 := le_of_lt hge
    rw [max_eq_right hle, min_eq_left hle, mul_one]
    constructor
    · -- Lower bound for 0 < u ≤ 1: h(t) = (t log t - t + 1) - (t - 1)^2 / 2 is antitone on (0, 1]
      set h : ℝ → ℝ := fun t => (t * Real.log t - t + 1) - (t - 1) ^ 2 / 2
      have hderiv : ∀ t > 0, HasDerivAt h (Real.log t - (t - 1)) t :=
        fun t ht => (phi_deriv t ht).sub (half_sq_deriv t)
      have hanti : AntitoneOn h (Set.Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
        · intro t ht
          exact (hderiv t ht.1).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          exact (hderiv t ht.1).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          rw [(hderiv t ht.1).deriv]
          linarith [Real.log_le_sub_one_of_pos ht.1]
      have h0 : h 1 = 0 := by simp [h]
      have := hanti ⟨hu, hle⟩ ⟨one_pos, le_rfl⟩ hle
      simp only [h] at this h0
      linarith
    · -- Upper bound for 0 < u ≤ 1: g(t) = (t - 1)^2 / (2 t) - (t log t - t + 1) is antitone on (0, 1]
      set g : ℝ → ℝ := fun t => (t - 1) ^ 2 / (2 * t) - (t * Real.log t - t + 1)
      have hg_deriv : ∀ t > 0, HasDerivAt g ((1 - (t ^ 2)⁻¹) / 2 - Real.log t) t :=
        fun t ht => (quad_over_u_deriv t ht).sub (phi_deriv t ht)
      have hanti : AntitoneOn g (Set.Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
        · intro t ht
          exact (hg_deriv t ht.1).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          exact (hg_deriv t ht.1).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          rw [(hg_deriv t ht.1).deriv]
          linarith [half_one_sub_inv_sq_le_log t ht.1]
      have h0 : g 1 = 0 := by simp [g]
      have := hanti ⟨hu, hle⟩ ⟨one_pos, le_rfl⟩ hle
      simp only [g] at this h0
      linarith

/-- Constant-`ΔC_p` free energy: maximum exactly at `T = T_s`, and two-sided quadratic bounds
(the constants are not claimed optimal). -/
theorem heat_capacity_window (ΔHs ΔCp Ts T : ℝ) (hCp : 0 < ΔCp) (hTs : 0 < Ts) (hT : 0 < T) :
    -- (1) Exact peak value at T = T_s
    (gibbsCp ΔHs ΔCp Ts Ts = ΔHs) ∧
    -- (2) Strict global maximum at T = T_s (both cold T < T_s and hot T > T_s lower stability)
    (gibbsCp ΔHs ΔCp Ts T ≤ ΔHs ∧ (gibbsCp ΔHs ΔCp Ts T = ΔHs ↔ T = Ts)) ∧
    -- (3) Two-sided quadratic bounds for all T, T_s > 0 (constants not claimed optimal)
    (ΔCp / (2 * max T Ts) * (T - Ts) ^ 2 ≤ gibbsCp ΔHs ΔCp Ts Ts - gibbsCp ΔHs ΔCp Ts T ∧
     gibbsCp ΔHs ΔCp Ts Ts - gibbsCp ΔHs ΔCp Ts T ≤ ΔCp / (2 * min T Ts) * (T - Ts) ^ 2) := by
  have hpeak : gibbsCp ΔHs ΔCp Ts Ts = ΔHs := by
    unfold gibbsCp
    rw [div_self (ne_of_gt hTs), Real.log_one]
    ring
  set u := T / Ts with hu_def
  have hu_pos : 0 < u := div_pos hT hTs
  have hdiff_id : gibbsCp ΔHs ΔCp Ts Ts - gibbsCp ΔHs ΔCp Ts T =
      ΔCp * Ts * (u * Real.log u - u + 1) := by
    rw [hpeak]
    unfold gibbsCp
    rw [hu_def]
    field_simp [ne_of_gt hTs]
    ring
  obtain ⟨hlo, hhi⟩ := phi_quad_bounds u hu_pos
  have hmax_scale : max T Ts = Ts * max u 1 := by
    rw [hu_def, mul_max_of_nonneg _ _ (le_of_lt hTs), mul_one, mul_div_cancel₀ _ (ne_of_gt hTs)]
  have hmin_scale : min T Ts = Ts * min u 1 := by
    rw [hu_def, mul_min_of_nonneg _ _ (le_of_lt hTs), mul_one, mul_div_cancel₀ _ (ne_of_gt hTs)]
  have hlo_scaled : ΔCp / (2 * max T Ts) * (T - Ts) ^ 2 ≤
      gibbsCp ΔHs ΔCp Ts Ts - gibbsCp ΔHs ΔCp Ts T := by
    rw [hdiff_id, hmax_scale]
    have hmul := mul_le_mul_of_nonneg_left hlo (mul_nonneg (le_of_lt hCp) (le_of_lt hTs))
    have hrew : ΔCp * Ts * ((u - 1) ^ 2 / (2 * max u 1)) =
        ΔCp / (2 * (Ts * max u 1)) * (T - Ts) ^ 2 := by
      rw [hu_def]
      have hmax_pos : 0 < max (T / Ts) 1 := lt_max_of_lt_right one_pos
      field_simp [ne_of_gt hTs, ne_of_gt hmax_pos]
    linarith [hmul, hrew]
  have hhi_scaled : gibbsCp ΔHs ΔCp Ts Ts - gibbsCp ΔHs ΔCp Ts T ≤
      ΔCp / (2 * min T Ts) * (T - Ts) ^ 2 := by
    rw [hdiff_id, hmin_scale]
    have hmul := mul_le_mul_of_nonneg_left hhi (mul_nonneg (le_of_lt hCp) (le_of_lt hTs))
    have hrew : ΔCp * Ts * ((u - 1) ^ 2 / (2 * min u 1)) =
        ΔCp / (2 * (Ts * min u 1)) * (T - Ts) ^ 2 := by
      rw [hu_def]
      have hmin_pos : 0 < min (T / Ts) 1 := lt_min hu_pos one_pos
      field_simp [ne_of_gt hTs, ne_of_gt hmin_pos]
    linarith [hmul, hrew]
  refine ⟨hpeak, ?_, hlo_scaled, hhi_scaled⟩
  have hmax_pos : 0 < max T Ts := lt_max_of_lt_left hT
  have hnn : 0 ≤ ΔCp / (2 * max T Ts) * (T - Ts) ^ 2 := by positivity
  refine ⟨by linarith [hpeak, hlo_scaled, hnn], ?_⟩
  constructor
  · intro heq
    have hzero : ΔCp / (2 * max T Ts) * (T - Ts) ^ 2 ≤ 0 := by linarith [hpeak, hlo_scaled, heq]
    have hsq0 : (T - Ts) ^ 2 = 0 := by
      have hcoef_pos : 0 < ΔCp / (2 * max T Ts) := by positivity
      nlinarith [sq_nonneg (T - Ts)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hT_eq
    subst hT_eq
    exact hpeak

/-! ## Section 3: Gibbs-Bogoliubov-Peierls Identities & Reorganization KL Penalty -/

/-- Partition function `Z(H, β) = ∑_{i ∈ s} exp(-β H_i)`. -/
noncomputable def partFn {ι : Type*} (s : Finset ι) (H : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i ∈ s, exp (-β * H i)

/-- Boltzmann probability weight `p_i = exp(-β H_i) / Z`. -/
noncomputable def boltzProb {ι : Type*} (s : Finset ι) (H : ι → ℝ) (β : ℝ) (i : ι) : ℝ :=
  exp (-β * H i) / partFn s H β

/-- Helmholtz free energy `F(H, β) = -β⁻¹ ln Z`. -/
noncomputable def freeEnergy {ι : Type*} (s : Finset ι) (H : ι → ℝ) (β : ℝ) : ℝ :=
  -β⁻¹ * Real.log (partFn s H β)

/-- Discrete Kullback-Leibler divergence `∑ p_i ln(p_i / q_i)`. -/
noncomputable def klDiv {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * Real.log (p i / q i)

/-- Discrete Shannon entropy `S(p) = -∑ p_i ln p_i`. -/
noncomputable def shannonEnt {ι : Type*} (s : Finset ι) (p : ι → ℝ) : ℝ :=
  -∑ i ∈ s, p i * Real.log (p i)

lemma partFn_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (H : ι → ℝ) (β : ℝ) :
    0 < partFn s H β :=
  Finset.sum_pos (fun i _ => exp_pos (-β * H i)) hs

lemma boltzProb_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (H : ι → ℝ) (β : ℝ) :
    ∑ i ∈ s, boltzProb s H β i = 1 := by
  unfold boltzProb
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (partFn_pos s hs H β))

lemma klDiv_nonneg_of_pos {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hpsum : ∑ i ∈ s, p i = 1) (hqsum : ∑ i ∈ s, q i = 1) :
    0 ≤ klDiv s p q ∧ (klDiv s p q = 0 ↔ ∀ i ∈ s, p i = q i) := by
  have hterm : ∀ i ∈ s, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i hi
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hq i hi) (hp i hi))
    have hneg : Real.log (q i / p i) = -Real.log (p i / q i) := by
      rw [Real.log_div (ne_of_gt (hq i hi)) (ne_of_gt (hp i hi)),
        Real.log_div (ne_of_gt (hp i hi)) (ne_of_gt (hq i hi))]
      ring
    have hmul := mul_le_mul_of_nonneg_left (by linarith [hlog, hneg] : 1 - q i / p i ≤ Real.log (p i / q i))
      (le_of_lt (hp i hi))
    have hsimp : p i * (1 - q i / p i) = p i - q i := by
      field_simp [ne_of_gt (hp i hi)]
    linarith
  have hnn : 0 ≤ klDiv s p q := by
    unfold klDiv
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, hpsum, hqsum, sub_self] at hsum
    exact hsum
  refine ⟨hnn, ?_⟩
  constructor
  · intro hzero
    -- Each term p_i log(p_i/q_i) - (p_i - q_i) ≥ 0 and sums to 0
    have hdiff_nn : ∀ i ∈ s, 0 ≤ p i * Real.log (p i / q i) - (p i - q i) := by
      intro i hi
      have h1 := hterm i hi
      linarith
    have hdiff_sum : ∑ i ∈ s, (p i * Real.log (p i / q i) - (p i - q i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hpsum, hqsum, sub_self, sub_zero]
      exact hzero
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_sum
    intro i hi
    have heq := hall i hi
    have hlog_eq : Real.log (q i / p i) = q i / p i - 1 := by
      have hneg : Real.log (q i / p i) = -Real.log (p i / q i) := by
        rw [Real.log_div (ne_of_gt (hq i hi)) (ne_of_gt (hp i hi)),
          Real.log_div (ne_of_gt (hp i hi)) (ne_of_gt (hq i hi))]
        ring
      have h1 : p i * Real.log (p i / q i) = p i - q i := by linarith
      have h2 : Real.log (p i / q i) = 1 - q i / p i := by
        have := congrArg (· / p i) h1
        field_simp [ne_of_gt (hp i hi)] at this ⊢
        linarith
      linarith
    have hratio1 : q i / p i = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos (hq i hi) (hp i hi)) hne
      linarith
    exact ((div_eq_one_iff_eq (ne_of_gt (hp i hi))).mp hratio1).symm
  · intro heq
    unfold klDiv
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [heq i hi, div_self (ne_of_gt (hq i hi)), Real.log_one, mul_zero]

/-- Exact Gibbs-Bogoliubov-Peierls two-sided free-energy identities and strictly non-negative
reorganization free-energy penalty `ΔF_reorg = β⁻¹ KL(p ‖ p₀) ≥ 0`. -/
theorem gibbs_bogoliubov_reorg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (H₀ ΔH : ι → ℝ) (β : ℝ) (hβ : 0 < β) :
    let H : ι → ℝ := fun i => H₀ i + ΔH i
    let p₀ := boltzProb s H₀ β
    let p := boltzProb s H β
    let F₀ := freeEnergy s H₀ β
    let F := freeEnergy s H β
    let avg0Δ := ∑ i ∈ s, p₀ i * ΔH i
    let avg1Δ := ∑ i ∈ s, p i * ΔH i
    let reorgF := (∑ i ∈ s, p i * H₀ i - ∑ i ∈ s, p₀ i * H₀ i) -
        β⁻¹ * (shannonEnt s p - shannonEnt s p₀)
    -- (1) Exact forward and reverse Gibbs-Bogoliubov identities
    (F - F₀ = avg0Δ - β⁻¹ * klDiv s p₀ p) ∧
    (F - F₀ = avg1Δ + β⁻¹ * klDiv s p p₀) ∧
    -- (2) Two-sided Peierls-Bogoliubov sandwich: ⟨ΔH⟩_p ≤ F - F₀ ≤ ⟨ΔH⟩_{p₀}
    (avg1Δ ≤ F - F₀ ∧ F - F₀ ≤ avg0Δ) ∧
    -- (3) Exact thermodynamic reorganization penalty: ΔF_reorg = β⁻¹ KL(p ‖ p₀) ≥ 0
    (reorgF = β⁻¹ * klDiv s p p₀ ∧ 0 ≤ reorgF) := by
  intro H p₀ p F₀ F avg0Δ avg1Δ reorgF
  have hZ0 : 0 < partFn s H₀ β := partFn_pos s hs H₀ β
  have hZ1 : 0 < partFn s H β := partFn_pos s hs H β
  have hp0_pos : ∀ i ∈ s, 0 < p₀ i := fun i _ => div_pos (exp_pos _) hZ0
  have hp1_pos : ∀ i ∈ s, 0 < p i := fun i _ => div_pos (exp_pos _) hZ1
  have hp0_sum : ∑ i ∈ s, p₀ i = 1 := boltzProb_sum s hs H₀ β
  have hp1_sum : ∑ i ∈ s, p i = 1 := boltzProb_sum s hs H β
  have hlog_ratio01 : ∀ i ∈ s, Real.log (p₀ i / p i) =
      β * ΔH i + Real.log (partFn s H β) - Real.log (partFn s H₀ β) := by
    intro i _
    unfold p₀ p boltzProb H
    rw [div_div_div_eq, Real.log_div (ne_of_gt (mul_pos (exp_pos _) hZ1))
      (ne_of_gt (mul_pos hZ0 (exp_pos _))),
      Real.log_mul (ne_of_gt (exp_pos _)) (ne_of_gt hZ1),
      Real.log_mul (ne_of_gt hZ0) (ne_of_gt (exp_pos _)),
      Real.log_exp, Real.log_exp]
    ring
  have hlog_ratio10 : ∀ i ∈ s, Real.log (p i / p₀ i) =
      -β * ΔH i + Real.log (partFn s H₀ β) - Real.log (partFn s H β) := by
    intro i hi
    have h1 := hlog_ratio01 i hi
    have hflip : Real.log (p i / p₀ i) = -Real.log (p₀ i / p i) := by
      rw [Real.log_div (ne_of_gt (hp1_pos i hi)) (ne_of_gt (hp0_pos i hi)),
        Real.log_div (ne_of_gt (hp0_pos i hi)) (ne_of_gt (hp1_pos i hi))]
      ring
    linarith
  have hkl01 : klDiv s p₀ p = β * avg0Δ + Real.log (partFn s H β) - Real.log (partFn s H₀ β) := by
    unfold klDiv avg0Δ
    have h1 : ∑ i ∈ s, p₀ i * Real.log (p₀ i / p i) =
        ∑ i ∈ s, (β * (p₀ i * ΔH i) + p₀ i * (Real.log (partFn s H β) - Real.log (partFn s H₀ β))) := by
      refine Finset.sum_congr rfl (fun i hi => by rw [hlog_ratio01 i hi]; ring)
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp0_sum, one_mul]
    ring
  have hkl10 : klDiv s p p₀ = -β * avg1Δ + Real.log (partFn s H₀ β) - Real.log (partFn s H β) := by
    unfold klDiv avg1Δ
    have h1 : ∑ i ∈ s, p i * Real.log (p i / p₀ i) =
        ∑ i ∈ s, (-β * (p i * ΔH i) + p i * (Real.log (partFn s H₀ β) - Real.log (partFn s H β))) := by
      refine Finset.sum_congr rfl (fun i hi => by rw [hlog_ratio10 i hi]; ring)
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp1_sum, one_mul]
    ring
  have hfwd : F - F₀ = avg0Δ - β⁻¹ * klDiv s p₀ p := by
    unfold F F₀ freeEnergy
    rw [hkl01]
    field_simp [ne_of_gt hβ]
    ring
  have hrev : F - F₀ = avg1Δ + β⁻¹ * klDiv s p p₀ := by
    unfold F F₀ freeEnergy
    rw [hkl10]
    field_simp [ne_of_gt hβ]
    ring
  have hkl01_nn : 0 ≤ klDiv s p₀ p := (klDiv_nonneg_of_pos s p₀ p hp0_pos hp1_pos hp0_sum hp1_sum).1
  have hkl10_nn : 0 ≤ klDiv s p p₀ := (klDiv_nonneg_of_pos s p p₀ hp1_pos hp0_pos hp1_sum hp0_sum).1
  have hbeta_inv_pos : 0 < β⁻¹ := inv_pos.mpr hβ
  -- Exact entropy-energy identity for Boltzmann distributions: ⟨H₀⟩_{p₀} - β⁻¹ S(p₀) = F₀
  have hF0_ent : ∑ i ∈ s, p₀ i * H₀ i - β⁻¹ * shannonEnt s p₀ = F₀ := by
    unfold shannonEnt F₀ freeEnergy
    have h1 : ∑ i ∈ s, p₀ i * Real.log (p₀ i) =
        -β * (∑ i ∈ s, p₀ i * H₀ i) - Real.log (partFn s H₀ β) := by
      have hterm : ∑ i ∈ s, p₀ i * Real.log (p₀ i) =
          ∑ i ∈ s, (-β * (p₀ i * H₀ i) - p₀ i * Real.log (partFn s H₀ β)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        unfold p₀ boltzProb
        rw [Real.log_div (ne_of_gt (exp_pos _)) (ne_of_gt hZ0), Real.log_exp]
        ring
      rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp0_sum, one_mul]
    rw [h1]
    field_simp [ne_of_gt hβ]
    ring
  have hF1_ent : ∑ i ∈ s, p i * H i - β⁻¹ * shannonEnt s p = F := by
    unfold shannonEnt F freeEnergy
    have h1 : ∑ i ∈ s, p i * Real.log (p i) =
        -β * (∑ i ∈ s, p i * H i) - Real.log (partFn s H β) := by
      have hterm : ∑ i ∈ s, p i * Real.log (p i) =
          ∑ i ∈ s, (-β * (p i * H i) - p i * Real.log (partFn s H β)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        unfold p boltzProb
        rw [Real.log_div (ne_of_gt (exp_pos _)) (ne_of_gt hZ1), Real.log_exp]
        ring
      rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp1_sum, one_mul]
    rw [h1]
    field_simp [ne_of_gt hβ]
    ring
  have hH_split : ∑ i ∈ s, p i * H i = ∑ i ∈ s, p i * H₀ i + avg1Δ := by
    unfold H avg1Δ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hreorg : reorgF = β⁻¹ * klDiv s p p₀ := by
    unfold reorgF
    linarith [hF0_ent, hF1_ent, hH_split, hrev]
  refine ⟨hfwd, hrev, ?_, hreorg, by rw [hreorg]; exact mul_nonneg (le_of_lt hbeta_inv_pos) hkl10_nn⟩
  exact ⟨by linarith [hrev, mul_nonneg (le_of_lt hbeta_inv_pos) hkl10_nn],
    by linarith [hfwd, mul_nonneg (le_of_lt hbeta_inv_pos) hkl01_nn]⟩

/-! ## Section 4: Symmetrized Jeffreys Work-Dissipation Identity -/

/-- Exact thermodynamic work-dissipation identity linking perturbation-energy shift to the
symmetrized Jeffreys divergence between initial and perturbed Boltzmann ensembles. -/
theorem jeffreys_work_dissipation {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (H₀ ΔH : ι → ℝ) (β : ℝ) (hβ : 0 < β) :
    let H : ι → ℝ := fun i => H₀ i + ΔH i
    let p₀ := boltzProb s H₀ β
    let p := boltzProb s H β
    (∑ i ∈ s, p₀ i * ΔH i - ∑ i ∈ s, p i * ΔH i =
      β⁻¹ * (klDiv s p₀ p + klDiv s p p₀)) ∧
    (0 ≤ ∑ i ∈ s, p₀ i * ΔH i - ∑ i ∈ s, p i * ΔH i) := by
  intro H p₀ p
  obtain ⟨hfwd, hrev, _, _, _⟩ := gibbs_bogoliubov_reorg s hs H₀ ΔH β hβ
  have hZ0 : 0 < partFn s H₀ β := partFn_pos s hs H₀ β
  have hZ1 : 0 < partFn s H β := partFn_pos s hs H β
  have hp0_pos : ∀ i ∈ s, 0 < p₀ i := fun i _ => div_pos (exp_pos _) hZ0
  have hp1_pos : ∀ i ∈ s, 0 < p i := fun i _ => div_pos (exp_pos _) hZ1
  have hkl01_nn : 0 ≤ klDiv s p₀ p :=
    (klDiv_nonneg_of_pos s p₀ p hp0_pos hp1_pos (boltzProb_sum s hs H₀ β) (boltzProb_sum s hs H β)).1
  have hkl10_nn : 0 ≤ klDiv s p p₀ :=
    (klDiv_nonneg_of_pos s p p₀ hp1_pos hp0_pos (boltzProb_sum s hs H β) (boltzProb_sum s hs H₀ β)).1
  have hid : ∑ i ∈ s, p₀ i * ΔH i - ∑ i ∈ s, p i * ΔH i =
      β⁻¹ * (klDiv s p₀ p + klDiv s p p₀) := by
    linarith [hfwd, hrev]
  exact ⟨hid, by rw [hid]; exact mul_nonneg (le_of_lt (inv_pos.mpr hβ)) (add_nonneg hkl01_nn hkl10_nn)⟩

/-! ## Section 5: Isoequilibrium Compensation Detuning Law -/

/-- Under exact linear enthalpy-entropy compensation `ΔH = ΔG₀ + T_c ΔS`, free-energy sensitivity
to entropy variations scales strictly by the fractional detuning `|1 - T / T_c|`. -/
theorem isoequilibrium_detuning (ΔG₀ Tc ΔS T : ℝ) (hTc : 0 < Tc) :
    let ΔH := ΔG₀ + Tc * ΔS
    let ΔG := ΔH - T * ΔS
    (ΔG - ΔG₀ = (Tc - T) * ΔS) ∧
    (|ΔG - ΔG₀| = |1 - T / Tc| * |Tc * ΔS|) ∧
    (T = Tc → ΔG = ΔG₀) := by
  intro ΔH ΔG
  have h1 : ΔG - ΔG₀ = (Tc - T) * ΔS := by unfold ΔG ΔH; ring
  refine ⟨h1, ?_, fun h => by rw [h] at h1; linarith⟩
  rw [h1]
  have h2 : (Tc - T) * ΔS = (1 - T / Tc) * (Tc * ΔS) := by
    field_simp [ne_of_gt hTc]
  rw [h2, abs_mul]

end Formal.Physics.ThermoComp
