import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# L-Smooth Descent, Polyak-Lojasiewicz Convergence, and Nesterov Acceleration

Kernel-checked Lean 4.34.1 / Mathlib theorems for optimal 1/L smooth gradient
descent, Polyak-Lojasiewicz geometric and exponential convergence, quadratic
2/L step-size instability wall, condition-number iteration floor, and Nesterov
momentum rate dominance over gradient descent.
-/

namespace Formal.Stats.SmoothPLOpt

/-- Theorem 1 (L-Smooth Descent Lemma and Optimal Step Size 1 / L):
For smoothness constant `L > 0` and any step size `η`, the descent factor
`η - (L / 2) η^2` equals `1 / (2 L) - (L / 2) (η - 1 / L)^2 ≤ 1 / (2 L)`,
uniquely maximized at `η* = 1 / L`. -/
theorem smooth_descent_opt (L eta fx fnext gsq : ℝ)
    (hL : 0 < L) (_hgsq : 0 ≤ gsq)
    (hdesc : fnext ≤ fx - (eta - (L / 2) * eta ^ 2) * gsq) :
    (eta - (L / 2) * eta ^ 2 = 1 / (2 * L) - (L / 2) * (eta - 1 / L) ^ 2) ∧
    (eta - (L / 2) * eta ^ 2 ≤ 1 / (2 * L)) ∧
    (eta = 1 / L → fnext ≤ fx - gsq / (2 * L)) := by
  have hid : eta - (L / 2) * eta ^ 2 = 1 / (2 * L) - (L / 2) * (eta - 1 / L) ^ 2 := by
    field_simp [ne_of_gt hL]
    ring
  have hle : eta - (L / 2) * eta ^ 2 ≤ 1 / (2 * L) := by
    rw [hid]
    nlinarith [sq_nonneg (eta - 1 / L)]
  refine ⟨hid, hle, ?_⟩
  intro heq
  rw [heq] at hdesc
  have hat : 1 / L - (L / 2) * (1 / L) ^ 2 = 1 / (2 * L) := by
    field_simp [ne_of_gt hL]
    ring
  rw [hat] at hdesc
  have hsimp : 1 / (2 * L) * gsq = gsq / (2 * L) := by ring
  linarith

/-- Theorem 2 (Polyak-Lojasiewicz Geometric and Exponential Convergence):
If nonnegative suboptimality `e : ℕ → ℝ` obeys `e (k + 1) ≤ (1 - μ / L) * e k`
with `0 < μ ≤ L` and `0 ≤ e 0`, then for every `k : ℕ`,
`e k ≤ (1 - μ / L)^k * e 0 ≤ exp(-k * (μ / L)) * e 0`. -/
theorem pl_geom_convergence (e : ℕ → ℝ) (mu L : ℝ) (k : ℕ)
    (hmu : 0 < mu) (hmuL : mu ≤ L) (he0 : 0 ≤ e 0)
    (hstep : ∀ n, e (n + 1) ≤ (1 - mu / L) * e n) :
    (e k ≤ (1 - mu / L) ^ k * e 0) ∧
    ((1 - mu / L) ^ k * e 0 ≤ Real.exp (-(k : ℝ) * (mu / L)) * e 0) := by
  have hL : 0 < L := lt_of_lt_of_le hmu hmuL
  have hfac_nn : 0 ≤ 1 - mu / L := by
    have : mu / L ≤ 1 := (div_le_one hL).mpr hmuL
    linarith
  have hgeom : ∀ n : ℕ, e n ≤ (1 - mu / L) ^ n * e 0 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      calc e (m + 1) ≤ (1 - mu / L) * e m := hstep m
        _ ≤ (1 - mu / L) * ((1 - mu / L) ^ m * e 0) :=
            mul_le_mul_of_nonneg_left ih hfac_nn
        _ = (1 - mu / L) * (1 - mu / L) ^ m * e 0 := by ring
  have hexp1 : 1 - mu / L ≤ Real.exp (-(mu / L)) := by
    linarith [Real.add_one_le_exp (-(mu / L))]
  have hexpk : (1 - mu / L) ^ k ≤ Real.exp (-(k : ℝ) * (mu / L)) := by
    have hpow : (1 - mu / L) ^ k ≤ (Real.exp (-(mu / L))) ^ k :=
      pow_le_pow_left₀ hfac_nn hexp1 k
    rw [← Real.exp_nat_mul] at hpow
    have harg : (k : ℝ) * -(mu / L) = -(k : ℝ) * (mu / L) := by ring
    rwa [harg] at hpow
  exact ⟨hgeom k, mul_le_mul_of_nonneg_right hexpk he0⟩

/-- Theorem 3 (Quadratic Step-Size 2 / L Instability Wall):
For curvature `L > 0`, the gradient-descent amplification factor `1 - η L` obeys
`|1 - η L| < 1 ↔ 0 < η ∧ η < 2 / L`, whereas `η > 2 / L` strictly amplifies
every nonzero error (`|x| < |(1 - η L) * x|`). -/
theorem quad_step_instab (L eta x : ℝ) (hL : 0 < L) :
    (|1 - eta * L| < 1 ↔ 0 < eta ∧ eta < 2 / L) ∧
    (2 / L < eta → x ≠ 0 → |x| < |(1 - eta * L) * x|) := by
  have hiff : |1 - eta * L| < 1 ↔ 0 < eta ∧ eta < 2 / L := by
    rw [abs_lt, lt_div_iff₀ hL]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by nlinarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, by nlinarith⟩
  refine ⟨hiff, ?_⟩
  intro hgt hx
  have hmul : 2 < eta * L := (div_lt_iff₀ hL).mp hgt
  have habs_gt1 : 1 < |1 - eta * L| := by
    rw [abs_of_neg (by linarith)]
    linarith
  rw [abs_mul]
  have hxpos : 0 < |x| := abs_pos.mpr hx
  nlinarith

/-- Theorem 4 (Condition-Number Iteration Floor):
For condition number `κ > 0` and target accuracy `ε ∈ (0, 1)`, exponential decay
`exp(-k / κ) ≤ ε` holds iff `k ≥ κ * ln(1 / ε) > 0`. -/
theorem cond_iter_floor (kap eps k : ℝ)
    (hkap : 0 < kap) (he0 : 0 < eps) (he1 : eps < 1) :
    (0 < kap * Real.log (1 / eps)) ∧
    (Real.exp (-(k / kap)) ≤ eps ↔ kap * Real.log (1 / eps) ≤ k) := by
  have hlog : 0 < Real.log (1 / eps) := Real.log_pos ((one_lt_div he0).mpr he1)
  have hinv : Real.log (1 / eps) = -Real.log eps := by rw [one_div, Real.log_inv]
  refine ⟨mul_pos hkap hlog, ?_⟩
  rw [hinv]
  constructor
  · intro h
    have h1 := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at h1
    have h2 : -Real.log eps ≤ k / kap := by linarith
    have h3 := (le_div_iff₀ hkap).mp h2
    linarith
  · intro h
    have h1 : -(k / kap) ≤ Real.log eps := by
      rw [neg_le, le_div_iff₀ hkap]
      linarith
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log he0] at h2

/-- Theorem 5 (Nesterov Accelerated Contraction Strictly Beats Gradient Descent):
For every condition number `κ > 1`, Nesterov's factor `(√κ - 1) / (√κ + 1)`
lies strictly in `(0, 1)` and is strictly smaller than gradient descent's
`(κ - 1) / (κ + 1)`. -/
theorem nesterov_accel_rate (kap : ℝ) (hkap : 1 < kap) :
    let rNest := (Real.sqrt kap - 1) / (Real.sqrt kap + 1)
    let rGD := (kap - 1) / (kap + 1)
    (0 < rNest ∧ rNest < 1) ∧ (rNest < rGD) := by
  dsimp only
  set s := Real.sqrt kap
  have hs_gt1 : 1 < s := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < s := Real.sqrt_lt_sqrt zero_le_one hkap
  have hs_sq : s ^ 2 = kap := Real.sq_sqrt (by linarith)
  have hsp1 : 0 < s + 1 := by linarith
  have hk1 : 0 < kap + 1 := by linarith
  have hpos : 0 < (s - 1) / (s + 1) := div_pos (by linarith) hsp1
  have hlt1 : (s - 1) / (s + 1) < 1 := (div_lt_one hsp1).mpr (by linarith)
  have hbeat : (s - 1) / (s + 1) < (kap - 1) / (kap + 1) := by
    rw [div_lt_div_iff₀ hsp1 hk1]
    nlinarith [hs_sq]
  exact ⟨⟨hpos, hlt1⟩, hbeat⟩

end Formal.Stats.SmoothPLOpt
