import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# L-Smooth Gradient Descent, Polyak-Lojasiewicz Convergence, Nesterov Acceleration

Lean 4 / Mathlib proofs in a real inner product space `E` of

* the descent lemma for `L`-smooth functions (`smooth_upper_bound`, `smooth_descent_step`);
* linear convergence of gradient descent with step `1/L` under the Polyak-Lojasiewicz
  inequality (`gd_pl_step`, `gd_pl_linear_convergence`);
* the accelerated linear rate `(1 - sqrt(mu/L))^k` of Nesterov's constant-momentum scheme for
  `mu`-strongly convex `L`-smooth functions, via a Lyapunov function
  (`nesterov_lyapunov_step`, `nesterov_strongly_convex_rate`);

together with scalar facts on step sizes, iteration counts and rate formulas.

A function `f : E → ℝ` with gradient `g : E → E` means `∀ x, HasFDerivAt f (innerSL ℝ (g x)) x`;
`L`-smooth means `‖g x - g y‖ ≤ L ‖x - y‖`; `mu`-strongly convex is encoded by the
first-order inequality `f x + ⟪g x, z - x⟫ + (mu/2) ‖z - x‖² ≤ f z`.

Primary sources: Polyak (1963), Nesterov (2004, Thm 2.1.5, Thm 2.2.3 and Sect. 2.2.1),
Karimi, Nutini and Schmidt (2016, Thm 1).
-/

namespace Formal.Stats.SmoothPLOpt

open scoped RealInnerProductSpace

section Descent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Quadratic upper bound / descent lemma** (Nesterov 2004, Lemma 1.2.3).  If `g` is the gradient
of `f` and is `L`-Lipschitz, then `f y ≤ f x + ⟪g x, y - x⟫ + (L/2) ‖y - x‖²`.  Proof: the function
`t ↦ f (x + t v) - t ⟪g x, v⟫ - (L/2) t² ‖v‖²`, `v = y - x`, is nonincreasing on `[0,1]`. -/
theorem smooth_upper_bound (f : E → ℝ) (g : E → E) (L : ℝ)
    (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (x y : E) :
    f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  set v := y - x with hv
  let h : ℝ → ℝ := fun t => f (x + t • v) - t * ⟪g x, v⟫ - L / 2 * t ^ 2 * ‖v‖ ^ 2
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • v)) ⟪g (x + t • v), v⟫ t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have := (hg (x + t • v)).comp_hasDerivAt t h1
    exact this.congr_deriv (by rw [innerSL_apply_apply])
  have hh : ∀ t : ℝ, HasDerivAt h (⟪g (x + t • v), v⟫ - ⟪g x, v⟫ - L * t * ‖v‖ ^ 2) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => t * ⟪g x, v⟫) ⟪g x, v⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g x, v⟫
    have h3 : HasDerivAt (fun t : ℝ => L / 2 * t ^ 2 * ‖v‖ ^ 2) (L * t * ‖v‖ ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖v‖ ^ 2)
      convert this using 1
      norm_num
      left
      ring
    exact (hd t).sub h2 |>.sub h3
  have hanti : AntitoneOn h (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hh t).continuousAt.continuousWithinAt)
      (fun t _ => (hh t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hh t).deriv]
    have ht0 : 0 < t := ht.1
    have hn : ‖(x + t • v) - x‖ = t * ‖v‖ := by
      simp [norm_smul, abs_of_pos ht0]
    have h1 : ⟪g (x + t • v) - g x, v⟫ ≤ L * t * ‖v‖ ^ 2 := by
      calc ⟪g (x + t • v) - g x, v⟫ ≤ ‖g (x + t • v) - g x‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖(x + t • v) - x‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hlip _ _) (norm_nonneg _)
        _ = L * t * ‖v‖ ^ 2 := by rw [hn]; ring
    rw [inner_sub_left] at h1
    linarith
  have h01 := hanti (Set.mem_Icc.mpr ⟨le_refl 0, zero_le_one⟩)
    (Set.mem_Icc.mpr ⟨zero_le_one, le_refl 1⟩) zero_le_one
  simp only [h, one_smul, zero_smul, add_zero, zero_mul, sub_zero, one_mul,
    one_pow, mul_one] at h01
  have hyx : x + v = y := by rw [hv]; abel
  rw [hyx] at h01
  linarith

/-- **Gradient step** (Nesterov 2004, Thm 2.1.5 for general step `η`).  For `L`-smooth `f`,
`f (x - η g x) ≤ f x - (η - (L/2) η²) ‖g x‖²`. -/
theorem smooth_descent_step (f : E → ℝ) (g : E → E) (L : ℝ)
    (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (x : E) (η : ℝ) :
    f (x - η • g x) ≤ f x - (η - L / 2 * η ^ 2) * ‖g x‖ ^ 2 := by
  have h := smooth_upper_bound f g L hg hlip x (x - η • g x)
  have e1 : x - η • g x - x = -(η • g x) := by abel
  rw [e1, inner_neg_right, inner_smul_right, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_self_eq_norm_sq] at h
  nlinarith [h]

/-- Step `η = 1/L` gives the decrease `f (x - g x / L) ≤ f x - ‖g x‖² / (2 L)`. -/
theorem smooth_descent_step_inv (f : E → ℝ) (g : E → E) {L : ℝ} (hL : 0 < L)
    (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (x : E) :
    f (x - (1 / L) • g x) ≤ f x - ‖g x‖ ^ 2 / (2 * L) := by
  have h := smooth_descent_step f g L hg hlip x (1 / L)
  have e : (1 / L - L / 2 * (1 / L) ^ 2) = 1 / (2 * L) := by
    field_simp
    ring
  rw [e] at h
  have : 1 / (2 * L) * ‖g x‖ ^ 2 = ‖g x‖ ^ 2 / (2 * L) := by ring
  linarith

end Descent

/-! ### Scalar facts on the step size, contraction and iteration counts -/

/-- The scalar descent factor `η - (L/2) η²` of `smooth_descent_step` satisfies
`η - (L/2) η² = 1/(2L) - (L/2)(η - 1/L)²`; hence it is at most `1/(2L)`, and equals `1/(2L)`
only for `η = 1/L`.  (A statement about the real function `η ↦ η - (L/2) η²` only.) -/
theorem descent_factor_max (L eta : ℝ) (hL : 0 < L) :
    (eta - (L / 2) * eta ^ 2 = 1 / (2 * L) - (L / 2) * (eta - 1 / L) ^ 2) ∧
    (eta - (L / 2) * eta ^ 2 ≤ 1 / (2 * L)) ∧
    (eta - (L / 2) * eta ^ 2 = 1 / (2 * L) ↔ eta = 1 / L) := by
  have hid : eta - (L / 2) * eta ^ 2 = 1 / (2 * L) - (L / 2) * (eta - 1 / L) ^ 2 := by
    field_simp [ne_of_gt hL]
    ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    nlinarith [sq_nonneg (eta - 1 / L)]
  · constructor
    · intro h
      rw [hid] at h
      have : (L / 2) * (eta - 1 / L) ^ 2 = 0 := by linarith
      have h2 : (eta - 1 / L) ^ 2 = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h (by positivity)
        · exact h
      have := pow_eq_zero_iff (two_ne_zero) |>.mp h2
      linarith
    · intro h
      rw [hid, h]
      ring

/-- Geometric contraction `e (n+1) ≤ (1 - μ/L) e n` with `0 < μ ≤ L`, `0 ≤ e 0` gives
`e k ≤ (1 - μ/L)^k e 0 ≤ exp(-k μ/L) e 0`.  (A scalar recursion lemma; the recursion itself is
established for gradient descent in `gd_pl_step`.) -/
theorem geom_exp_bound (e : ℕ → ℝ) (mu L : ℝ) (k : ℕ)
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

/-- For the quadratic `f(x) = (L/2) x²` gradient descent `x ↦ x - η f'(x) = (1 - η L) x` has
amplification factor `1 - η L`, and `|1 - η L| < 1 ↔ 0 < η < 2/L`; for `η > 2/L` every nonzero
error strictly grows, `|x| < |(1 - η L) x|`. -/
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

/-- Iteration count: for `κ > 0` and `ε ∈ (0,1)`, `exp(-k/κ) ≤ ε ↔ κ ln(1/ε) ≤ k`
(`κ ln(1/ε) > 0`).  This is a statement about the real function `exp(-k/κ)` only. -/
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

/-- Comparison of two rate formulas (not a convergence theorem): for `κ > 1`,
`(√κ - 1)/(√κ + 1) ∈ (0,1)` is strictly smaller than `(κ - 1)/(κ + 1)`, and
`1 - 1/√κ < 1 - 1/κ`.  The latter pair is the relevant comparison for
`nesterov_strongly_convex_rate` versus `gd_pl_linear_convergence`. -/
theorem sqrt_rate_lt_rate (kap : ℝ) (hkap : 1 < kap) :
    let rNest := (Real.sqrt kap - 1) / (Real.sqrt kap + 1)
    let rGD := (kap - 1) / (kap + 1)
    ((0 < rNest ∧ rNest < 1) ∧ (rNest < rGD)) ∧ (1 - 1 / Real.sqrt kap < 1 - 1 / kap) := by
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
  refine ⟨⟨⟨hpos, hlt1⟩, hbeat⟩, ?_⟩
  have : 1 / kap < 1 / s := by
    rw [← hs_sq]
    rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  linarith

/-! ### Gradient descent under the Polyak-Lojasiewicz inequality -/

section PL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One step of gradient descent under PL** (Polyak 1963; Karimi, Nutini and Schmidt 2016, Thm 1).
If `f` is `L`-smooth, `fstar ≤ f` everywhere and `‖g x‖² ≥ 2 μ (f x - fstar)`, then
`f (x - g x / L) - fstar ≤ (1 - μ/L) (f x - fstar)`. -/
theorem gd_pl_step (f : E → ℝ) (g : E → E) {L μ fstar : ℝ} (hL : 0 < L)
    (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, 2 * μ * (f x - fstar) ≤ ‖g x‖ ^ 2) (x : E) :
    f (x - (1 / L) • g x) - fstar ≤ (1 - μ / L) * (f x - fstar) := by
  have h := smooth_descent_step_inv f g hL hg hlip x
  have hpl := hPL x
  have : 2 * μ * (f x - fstar) / (2 * L) ≤ ‖g x‖ ^ 2 / (2 * L) :=
    div_le_div_of_nonneg_right hpl (by positivity)
  have e : 2 * μ * (f x - fstar) / (2 * L) = μ / L * (f x - fstar) := by
    field_simp
  linarith

/-- **Linear convergence of gradient descent under PL.**  For iterates `x (k+1) = x k - g (x k) / L`
of an `L`-smooth `f` with `fstar ≤ f`, the PL inequality `‖g x‖² ≥ 2 μ (f x - fstar)` and
`0 < μ ≤ L`:
`f (x k) - fstar ≤ (1 - μ/L)^k (f (x 0) - fstar) ≤ exp (-k μ/L) (f (x 0) - fstar)`. -/
theorem gd_pl_linear_convergence (f : E → ℝ) (g : E → E) {L μ fstar : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hlow : ∀ x, fstar ≤ f x)
    (hPL : ∀ x, 2 * μ * (f x - fstar) ≤ ‖g x‖ ^ 2)
    (x : ℕ → E) (hx : ∀ k, x (k + 1) = x k - (1 / L) • g (x k)) (k : ℕ) :
    (f (x k) - fstar ≤ (1 - μ / L) ^ k * (f (x 0) - fstar)) ∧
    ((1 - μ / L) ^ k * (f (x 0) - fstar) ≤
      Real.exp (-(k : ℝ) * (μ / L)) * (f (x 0) - fstar)) := by
  exact geom_exp_bound (fun n => f (x n) - fstar) μ L k hμ hμL (by simp [hlow (x 0)])
    (fun n => by simpa [hx n] using gd_pl_step f g hL hg hlip hPL (x n))

end PL

/-! ### Nesterov's accelerated gradient method for strongly convex functions -/

section Nesterov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expansion of `‖α p + β q + γ r‖²` in terms of inner products. -/
theorem norm_sq_comb3 (p q r : E) (α β γ : ℝ) :
    ‖α • p + β • q + γ • r‖ ^ 2 =
      α ^ 2 * ‖p‖ ^ 2 + β ^ 2 * ‖q‖ ^ 2 + γ ^ 2 * ‖r‖ ^ 2 + 2 * α * β * ⟪p, q⟫ +
        2 * α * γ * ⟪p, r⟫ + 2 * β * γ * ⟪q, r⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [real_inner_comm q p, real_inner_comm r p, real_inner_comm r q]
  ring

/-- Algebraic core of the Nesterov Lyapunov step (all inequalities are hypotheses; `xk - yk =
τ (yk - vk)` encodes the coupling `(1+τ) yk = xk + τ vk`). -/
theorem nesterov_core {L μ τ σ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hτ2 : τ ^ 2 = μ / L) (hσ : σ = τ / μ)
    (xk vk yk xs gy : E) (fxk fyk fxs fx1 : ℝ)
    (hcoup : xk - yk = τ • (yk - vk))
    (S1 : fyk + ⟪gy, xk - yk⟫ + μ / 2 * ‖xk - yk‖ ^ 2 ≤ fxk)
    (S2 : fyk + ⟪gy, xs - yk⟫ + μ / 2 * ‖xs - yk‖ ^ 2 ≤ fxs)
    (D : fx1 ≤ fyk - ‖gy‖ ^ 2 / (2 * L)) :
    fx1 - fxs + μ / 2 * ‖(1 - τ) • vk + τ • yk - σ • gy - xs‖ ^ 2 ≤
      (1 - τ) * (fxk - fxs + μ / 2 * ‖vk - xs‖ ^ 2) := by
  have hμσ : μ * σ = τ := by rw [hσ]; field_simp
  have hgg : μ / 2 * (σ ^ 2 * ‖gy‖ ^ 2) = ‖gy‖ ^ 2 / (2 * L) := by
    have : μ * σ ^ 2 = 1 / L := by
      have h1 : σ ^ 2 * μ ^ 2 = τ ^ 2 := by rw [hσ]; field_simp
      rw [hτ2] at h1
      field_simp at h1 ⊢
      nlinarith [h1, hμ]
    calc μ / 2 * (σ ^ 2 * ‖gy‖ ^ 2) = (μ * σ ^ 2) * ‖gy‖ ^ 2 / 2 := by ring
      _ = ‖gy‖ ^ 2 / (2 * L) := by rw [this]; field_simp
  have e1 : vk - xs = (vk - yk) + (yk - xs) := by abel
  have e2 : (1 - τ) • vk + τ • yk - σ • gy - xs
      = (1 - τ) • (vk - yk) + (1 : ℝ) • (yk - xs) + (-σ) • gy := by module
  have e3 : xk - yk = (-τ) • (vk - yk) := by rw [hcoup]; module
  have e4 : xs - yk = (-1 : ℝ) • (yk - xs) := by module
  rw [e3, inner_smul_right, norm_smul] at S1
  rw [e4, inner_smul_right, norm_smul] at S2
  rw [e2, norm_sq_comb3]
  rw [e1, norm_add_sq_real]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, one_pow, neg_sq] at S1 S2 ⊢
  rw [real_inner_comm (vk - yk) gy] at S1
  rw [real_inner_comm (yk - xs) gy] at S2
  have c1 : μ / 2 * (2 * (1 - τ) * (-σ) * ⟪vk - yk, gy⟫) = -((1 - τ) * τ * ⟪vk - yk, gy⟫) := by
    rw [← hμσ]; ring
  have c2 : μ / 2 * (2 * 1 * (-σ) * ⟪yk - xs, gy⟫) = -(τ * ⟪yk - xs, gy⟫) := by
    rw [← hμσ]; ring
  have h1 := mul_le_mul_of_nonneg_left S1 (sub_nonneg.mpr hτ1)
  have h2 := mul_le_mul_of_nonneg_left S2 hτ0.le
  have h3 : 0 ≤ μ * τ * (1 - τ) * (1 + τ) * ‖vk - yk‖ ^ 2 := by
    have : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1
    positivity
  nlinarith [h1, h2, h3, c1, c2, hgg, D]

/-- **Lyapunov step for Nesterov's constant-momentum scheme** (Nesterov 2004, Sect. 2.2.1;
Wilson, Recht and Jordan 2021).  Let `f` be `L`-smooth with gradient `g`, `μ`-strongly convex in the
first-order sense, `0 < μ ≤ L`, `τ = √(μ/L)`, and let `xs` be any point.  If
`(1 + τ) y k = x k + τ v k`, `x (k+1) = y k - g (y k)/L`,
`v (k+1) = (1 - τ) v k + τ y k - (τ/μ) g (y k)`, then
`Φ (k+1) ≤ (1 - τ) Φ k` for `Φ k = f (x k) - f xs + (μ/2) ‖v k - xs‖²`. -/
theorem nesterov_lyapunov_step (f : E → ℝ) (g : E → E) {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hsc : ∀ x z, f x + ⟪g x, z - x⟫ + μ / 2 * ‖z - x‖ ^ 2 ≤ f z)
    (xs : E) (x v y : ℕ → E)
    (hy : ∀ k, (1 + Real.sqrt (μ / L)) • y k = x k + Real.sqrt (μ / L) • v k)
    (hx : ∀ k, x (k + 1) = y k - (1 / L) • g (y k))
    (hv : ∀ k, v (k + 1) = (1 - Real.sqrt (μ / L)) • v k + Real.sqrt (μ / L) • y k
        - (Real.sqrt (μ / L) / μ) • g (y k)) (k : ℕ) :
    f (x (k + 1)) - f xs + μ / 2 * ‖v (k + 1) - xs‖ ^ 2 ≤
      (1 - Real.sqrt (μ / L)) * (f (x k) - f xs + μ / 2 * ‖v k - xs‖ ^ 2) := by
  set τ := Real.sqrt (μ / L) with hτdef
  have hτ0 : 0 < τ := Real.sqrt_pos.mpr (div_pos hμ hL)
  have hτ2 : τ ^ 2 = μ / L := Real.sq_sqrt (div_pos hμ hL).le
  have hτ1 : τ ≤ 1 := by
    have : μ / L ≤ 1 := (div_le_one hL).mpr hμL
    nlinarith
  have hx' : x k = (1 + τ) • y k - τ • v k := by rw [hy k]; abel
  have hcoup : x k - y k = τ • (y k - v k) := by rw [hx']; module
  have D : f (x (k + 1)) ≤ f (y k) - ‖g (y k)‖ ^ 2 / (2 * L) := by
    have := smooth_descent_step_inv f g hL hg hlip (y k)
    rwa [← hx k] at this
  have h := nesterov_core hL hμ hτ0 hτ1 hτ2 rfl (x k) (v k) (y k) xs (g (y k))
    (f (x k)) (f (y k)) (f xs) (f (x (k + 1))) hcoup (hsc (y k) (x k)) (hsc (y k) xs) D
  rw [hv k]
  exact h

/-- **Accelerated linear rate of Nesterov's method for strongly convex smooth functions**
(Nesterov 2004, Thm 2.2.3).  Under the hypotheses of `nesterov_lyapunov_step` and `v 0 = x 0`,
`f (x k) - f xs ≤ (1 - √(μ/L))^k (f (x 0) - f xs + (μ/2) ‖x 0 - xs‖²)`.
(If `xs` is the minimizer, the right side is the classical bound; `xs` is an arbitrary point
in this statement.) -/
theorem nesterov_strongly_convex_rate (f : E → ℝ) (g : E → E) {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hsc : ∀ x z, f x + ⟪g x, z - x⟫ + μ / 2 * ‖z - x‖ ^ 2 ≤ f z)
    (xs : E) (x v y : ℕ → E)
    (hy : ∀ k, (1 + Real.sqrt (μ / L)) • y k = x k + Real.sqrt (μ / L) • v k)
    (hx : ∀ k, x (k + 1) = y k - (1 / L) • g (y k))
    (hv : ∀ k, v (k + 1) = (1 - Real.sqrt (μ / L)) • v k + Real.sqrt (μ / L) • y k
        - (Real.sqrt (μ / L) / μ) • g (y k))
    (hv0 : v 0 = x 0) (k : ℕ) :
    f (x k) - f xs ≤
      (1 - Real.sqrt (μ / L)) ^ k * (f (x 0) - f xs + μ / 2 * ‖x 0 - xs‖ ^ 2) := by
  have hτ1 : Real.sqrt (μ / L) ≤ 1 := by
    have hτ2 : Real.sqrt (μ / L) ^ 2 = μ / L := Real.sq_sqrt (div_pos hμ hL).le
    have : μ / L ≤ 1 := (div_le_one hL).mpr hμL
    have := Real.sqrt_nonneg (μ / L)
    nlinarith
  have hfac : 0 ≤ 1 - Real.sqrt (μ / L) := sub_nonneg.mpr hτ1
  have key : ∀ n, f (x n) - f xs + μ / 2 * ‖v n - xs‖ ^ 2 ≤
      (1 - Real.sqrt (μ / L)) ^ n * (f (x 0) - f xs + μ / 2 * ‖x 0 - xs‖ ^ 2) := by
    intro n
    induction n with
    | zero => simp [hv0]
    | succ m ih =>
      calc _ ≤ (1 - Real.sqrt (μ / L)) * (f (x m) - f xs + μ / 2 * ‖v m - xs‖ ^ 2) :=
            nesterov_lyapunov_step f g hL hμ hμL hg hlip hsc xs x v y hy hx hv m
        _ ≤ (1 - Real.sqrt (μ / L)) * ((1 - Real.sqrt (μ / L)) ^ m *
              (f (x 0) - f xs + μ / 2 * ‖x 0 - xs‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left ih hfac
        _ = _ := by ring
  have hq : 0 ≤ μ / 2 * ‖v k - xs‖ ^ 2 := by positivity
  linarith [key k]

end Nesterov

end Formal.Stats.SmoothPLOpt
