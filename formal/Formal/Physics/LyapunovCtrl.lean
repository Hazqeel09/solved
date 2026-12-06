import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Discrete-time Lyapunov decay, ISS tube, one-step scalar LQR, saturation escape, deadzone steps

Elementary results for real sequences and scalars (hypotheses are difference inequalities):
1. `lyapunov_exp_contract`: `V(k+1) ≤ (1 - α) V(k)` implies `V(k) ≤ (1-α)^k V(0) ≤ e^{-α k} V(0)`.
2. `iss_disturbance_tube`: `V(k+1) ≤ ρ V(k) + γ d` gives `V(k) ≤ R + ρ^k (V(0) - R)`, `R = γ d/(1-ρ)`,
   and invariance of `{V ≤ R}`.
3. `lqr_bellman_riccati_opt`, `lqr_minimiser_unique`: one-step completion of squares with gain
   `K* = a b p/(r + b² p)` and update `p⁺ = q + a² p r/(r + b² p)`; the minimum is attained exactly at
   `u = -K* x`.
4. `actuator_sat_roa_wall`: for `x_{k+1} = a x_k + u_k`, `a > 1`, `|u_k| ≤ u_max`, `|x_0| > u_max/(a-1)`
   implies `|x_k| ≥ u_max/(a-1) + a^k δ` and strict growth of `|x_k|` under every admissible control.
5. `deadzone_chatter_bound`: for the inward step `η` from `x = ε`, staying in `[-ε, ε]` iff `η ≤ 2ε`.
-/

namespace Formal.Physics.LyapunovCtrl

/-- **Theorem 1 (Discrete-Time Lyapunov Geometric & Exponential Decay).**
If `V : ℕ → ℝ` satisfies `0 ≤ V k` and `V (k + 1) ≤ (1 - α) * V k` for all `k` with `0 < α < 1`,
then for every `k : ℕ`, `V k ≤ (1 - α)^k * V 0` and `V k ≤ exp(-(α * k)) * V 0`. -/
theorem lyapunov_exp_contract (V : ℕ → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hV0 : ∀ k : ℕ, 0 ≤ V k) (hstep : ∀ k : ℕ, V (k + 1) ≤ (1 - α) * V k) (k : ℕ) :
    1 - α < 1 ∧ V k ≤ (1 - α) ^ k * V 0 ∧ V k ≤ Real.exp (-(α * (k : ℝ))) * V 0 := by
  have h1m : 0 ≤ 1 - α := by linarith
  have hlt1 : 1 - α < 1 := by linarith
  have hgeom : ∀ n : ℕ, V n ≤ (1 - α) ^ n * V 0 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      calc V (m + 1) ≤ (1 - α) * V m := hstep m
        _ ≤ (1 - α) * ((1 - α) ^ m * V 0) := mul_le_mul_of_nonneg_left ih h1m
        _ = (1 - α) ^ (m + 1) * V 0 := by ring
  have hexp1 : 1 - α ≤ Real.exp (-α) := by
    have h := Real.add_one_le_exp (-α)
    linarith
  have hpow_le : (1 - α) ^ k ≤ Real.exp (-(α * (k : ℝ))) := by
    calc (1 - α) ^ k ≤ (Real.exp (-α)) ^ k := pow_le_pow_left₀ h1m hexp1 k
      _ = Real.exp ((k : ℝ) * (-α)) := (Real.exp_nat_mul (-α) k).symm
      _ = Real.exp (-(α * (k : ℝ))) := by ring_nf
  refine ⟨hlt1, hgeom k, ?_⟩
  exact le_trans (hgeom k) (mul_le_mul_of_nonneg_right hpow_le (hV0 0))

/-- **Theorem 2 (Discrete-Time Input-to-State Stability Disturbance Tube).**
If `V : ℕ → ℝ` obeys `V (k + 1) ≤ ρ * V k + γ * d` (`0 ≤ ρ < 1`, `0 ≤ γ`, `0 ≤ d`), then for
`R = γ * d / (1 - ρ)`:
(a) `V (k + 1) - R ≤ ρ * (V k - R)` for all `k`;
(b) `V k ≤ R + ρ^k * (V 0 - R)` for all `k`;
(c) Positive invariance: `V 0 ≤ R → ∀ k, V k ≤ R`. -/
theorem iss_disturbance_tube (V : ℕ → ℝ) {ρ γ d : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (_hγ : 0 ≤ γ) (_hd : 0 ≤ d)
    (hstep : ∀ k : ℕ, V (k + 1) ≤ ρ * V k + γ * d) :
    let R : ℝ := γ * d / (1 - ρ)
    (∀ k : ℕ, V (k + 1) - R ≤ ρ * (V k - R)) ∧
      (∀ k : ℕ, V k ≤ R + ρ ^ k * (V 0 - R)) ∧
      (V 0 ≤ R → ∀ k : ℕ, V k ≤ R) := by
  intro R
  have h1m : 0 < 1 - ρ := by linarith
  have hR_eq : (1 - ρ) * R = γ * d := mul_div_cancel₀ (γ * d) (ne_of_gt h1m)
  have hdiff : ∀ k : ℕ, V (k + 1) - R ≤ ρ * (V k - R) := by
    intro k
    have hk := hstep k
    linarith
  have hbound : ∀ k : ℕ, V k - R ≤ ρ ^ k * (V 0 - R) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      calc V (m + 1) - R ≤ ρ * (V m - R) := hdiff m
        _ ≤ ρ * (ρ ^ m * (V 0 - R)) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (m + 1) * (V 0 - R) := by ring
  refine ⟨hdiff, fun k => by linarith [hbound k], ?_⟩
  intro h0 k
  have hpow : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
  have hk := hbound k
  nlinarith

/-- **Theorem 3 (Exact 1-Step Discrete LQR Bellman Optimality and Riccati Update).**
For scalar dynamics `x^+ = a x + b u`, quadratic stage cost `q x^2 + r u^2` (`q ≥ 0, r > 0`),
and terminal cost `p (x^+)^2` (`p ≥ 0`): with `D = r + b^2 p > 0`, optimal feedback gain
`K* = a b p / D`, and Riccati update `pNext = q + a^2 p r / D`:
(a) Exact Bellman completion of squares:
    `q x^2 + r u^2 + p (a x + b u)^2 = pNext * x^2 + D * (u + K* * x)^2`;
(b) Global optimality: `pNext * x^2 ≤ q x^2 + r u^2 + p (a x + b u)^2`, attained at `u = -K* * x`. -/
theorem lqr_bellman_riccati_opt {a b q r p x u : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hp : 0 ≤ p) :
    let D : ℝ := r + b ^ 2 * p
    let Kstar : ℝ := a * b * p / D
    let pNext : ℝ := q + a ^ 2 * p * r / D
    0 < D ∧ 0 ≤ pNext ∧
      q * x ^ 2 + r * u ^ 2 + p * (a * x + b * u) ^ 2 =
        pNext * x ^ 2 + D * (u + Kstar * x) ^ 2 ∧
      pNext * x ^ 2 ≤ q * x ^ 2 + r * u ^ 2 + p * (a * x + b * u) ^ 2 := by
  intro D Kstar pNext
  have hD : 0 < D := by
    dsimp [D]; nlinarith [sq_nonneg b]
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hpNext : 0 ≤ pNext := by
    dsimp [pNext]
    have hnum : 0 ≤ a ^ 2 * p * r := by positivity
    have hfrac : 0 ≤ a ^ 2 * p * r / D := div_nonneg hnum (le_of_lt hD)
    linarith
  have hid : q * x ^ 2 + r * u ^ 2 + p * (a * x + b * u) ^ 2 =
      pNext * x ^ 2 + D * (u + Kstar * x) ^ 2 := by
    dsimp [pNext, Kstar]
    field_simp [hD_ne]
    dsimp [D]; ring
  have hopt : pNext * x ^ 2 ≤ q * x ^ 2 + r * u ^ 2 + p * (a * x + b * u) ^ 2 := by
    rw [hid]
    nlinarith [sq_nonneg (u + Kstar * x)]
  exact ⟨hD, hpNext, hid, hopt⟩

/-- **Theorem 4 (Actuator Saturation Region-of-Attraction Escape Wall).**
For an unstable scalar mode `x (k + 1) = a * x k + u k` (`1 < a`) with saturated control
`∀ k, |u k| ≤ umax` (`0 < umax`), if `umax / (a - 1) < |x 0|` with margin
`δ = |x 0| - umax / (a - 1) > 0`, then for EVERY `k : ℕ`:
`umax / (a - 1) + a^k * δ ≤ |x k|` and `|x k| < |x (k + 1)|`. -/
theorem actuator_sat_roa_wall (x u : ℕ → ℝ) {a umax : ℝ}
    (ha : 1 < a) (hu : 0 < umax)
    (hdyn : ∀ k : ℕ, x (k + 1) = a * x k + u k)
    (hsat : ∀ k : ℕ, |u k| ≤ umax)
    (hinit : umax / (a - 1) < |x 0|) :
    let R : ℝ := umax / (a - 1)
    let δ : ℝ := |x 0| - R
    0 < R ∧ ∀ k : ℕ, R + a ^ k * δ ≤ |x k| ∧ |x k| < |x (k + 1)| := by
  intro R δ
  have ha0 : 0 < a := by linarith
  have ham1 : 0 < a - 1 := by linarith
  have hRpos : 0 < R := div_pos hu ham1
  have hδ : 0 < δ := sub_pos.mpr hinit
  have hR_eq : (a - 1) * R = umax := mul_div_cancel₀ umax (ne_of_gt ham1)
  have hstep_abs : ∀ k : ℕ, a * |x k| - umax ≤ |x (k + 1)| := by
    intro k
    have htri : |a * x k| ≤ |x (k + 1)| + |u k| := by
      have h1 : a * x k = x (k + 1) - u k := by linarith [hdyn k]
      rw [h1]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos ha0] at htri
    linarith [hsat k]
  have hlower : ∀ k : ℕ, R + a ^ k * δ ≤ |x k| := by
    intro k
    induction k with
    | zero => dsimp [δ]; linarith
    | succ m ih =>
      have hs := hstep_abs m
      have hmul : a * (R + a ^ m * δ) ≤ a * |x m| := mul_le_mul_of_nonneg_left ih (le_of_lt ha0)
      have halg : a * (R + a ^ m * δ) - umax = R + a ^ (m + 1) * δ := by
        have : a * R - umax = R := by linarith [hR_eq]
        calc a * (R + a ^ m * δ) - umax = (a * R - umax) + a ^ (m + 1) * δ := by ring
          _ = R + a ^ (m + 1) * δ := by rw [this]
      linarith
  refine ⟨hRpos, fun k => ?_⟩
  refine ⟨hlower k, ?_⟩
  have hpow : 0 < a ^ k := pow_pos ha0 k
  have hk := hlower k
  have hs := hstep_abs k
  have hgt : R < |x k| := by nlinarith
  nlinarith

/-- **Theorem 5 (Discrete Deadzone Chattering Threshold `η ≤ 2 ε` vs. `η > 2 ε`).**
With deadzone radius `ε > 0` and quantized feedback step `η > 0`:
(a) Stepping inward from the deadzone boundary `x = ε` remains inside `[-ε, ε]` iff `η ≤ 2 * ε`;
(b) If `η ≤ ε`, then stepping inward from EVERY `x ∈ [-ε, ε]` remains inside `[-ε, ε]`;
(c) If `2 * ε < η`, stepping inward from `x = ε` strictly overshoots below `-ε` (`ε - η < -ε`). -/
theorem deadzone_chatter_bound {ε η : ℝ} (_hε : 0 < ε) (hη : 0 < η) :
    (|ε - η| ≤ ε ↔ η ≤ 2 * ε) ∧
    (η ≤ ε → ∀ x : ℝ, |x| ≤ ε → |if 0 ≤ x then x - η else x + η| ≤ ε) ∧
    (2 * ε < η → ε - η < -ε) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · intro h; linarith
    · intro h; constructor <;> linarith
  · intro hle x hx
    rcases abs_le.mp hx with ⟨hx1, hx2⟩
    split_ifs with h0
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  · intro hgt; linarith


/-- **Attainment and uniqueness for the one-step LQR minimiser.** With `D = r + b² p > 0` and
`K* = a b p / D`, the one-step cost `q x² + r u² + p (a x + b u)²` equals its lower bound
`pNext x²` iff `u = -K* x`, provided the cost is not degenerate in `u` (`D > 0` always holds here). -/
theorem lqr_minimiser_unique {a b q r p x u : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hp : 0 ≤ p) :
    q * x ^ 2 + r * u ^ 2 + p * (a * x + b * u) ^ 2 =
        (q + a ^ 2 * p * r / (r + b ^ 2 * p)) * x ^ 2 ↔
      u = -(a * b * p / (r + b ^ 2 * p)) * x := by
  obtain ⟨hD, -, hid, -⟩ := lqr_bellman_riccati_opt (a := a) (b := b) (x := x) (u := u) hq hr hp
  rw [hid]
  constructor
  · intro h
    have h1 : (r + b ^ 2 * p) * (u + a * b * p / (r + b ^ 2 * p) * x) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hD.ne'
    · have := pow_eq_zero_iff (two_ne_zero) |>.mp h2
      linarith
  · intro h
    have : u + a * b * p / (r + b ^ 2 * p) * x = 0 := by rw [h]; ring
    rw [this]; ring

end Formal.Physics.LyapunovCtrl
