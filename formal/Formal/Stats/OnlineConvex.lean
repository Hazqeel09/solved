import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Online Gradient Descent: Regret Bounds and a Scalar AdaGrad Lemma

Lean 4 / Mathlib statements, in a real inner product space `E`:

* linearized OGD regret for the iteration `x (t+1) = x t - η g t` (Zinkevich 2003, proof of Thm 1);
* the same bound for the *loss* regret under the explicit subgradient inequality, also for a
  projected step (the projection is the Mathlib metric projection onto a convex set `K`,
  characterised by `norm_eq_iInf_iff_real_inner_le_zero`);
* the choice `η = D / (G √T)` gives regret `≤ D G √T`, and the bound `D²/(2η) + η T G²/2` is
  minimised exactly there;
* strongly convex losses with `η_t = 1/(μ (t+1))` give regret `≤ ∑ ‖g_t‖²/(2 μ (t+1))`, hence
  `≤ G² (1 + log T)/(2 μ)` (Hazan-Agarwal-Kale 2007);
* a scalar telescoping inequality `∑ a_k/√S_{k+1} ≤ 2 √S_T` used in the AdaGrad analysis
  (Duchi-Hazan-Singer 2011). The AdaGrad regret theorem itself is not formalized.
-/

namespace Formal.Stats.OnlineConvex

open scoped BigOperators

/-- Linearized OGD regret (Zinkevich 2003, proof of Thm 1), unprojected step:
For iterates `x : ℕ → E` obeying `x (t + 1) = x t - η • g t` (`η > 0`) and any
comparator `u : E`, `T`-round linearized regret obeys
`∑ t ∈ Finset.range T, inner ℝ (g t) (x t - u) ≤ ‖x 0 - u‖^2 / (2 η) + (η / 2) ∑ ‖g t‖^2`. -/
theorem ogd_regret_telescope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x g : ℕ → E) (u : E) (eta : ℝ) (T : ℕ)
    (heta : 0 < eta) (hstep : ∀ t, x (t + 1) = x t - eta • g t) :
    ∑ t ∈ Finset.range T, inner ℝ (g t) (x t - u) ≤
      ‖x 0 - u‖ ^ 2 / (2 * eta) + (eta / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
  have hone : ∀ t : ℕ, inner ℝ (g t) (x t - u) =
      (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * eta) + (eta / 2) * ‖g t‖ ^ 2 := by
    intro t
    have hrearr : x (t + 1) - u = (x t - u) - eta • g t := by rw [hstep t]; abel
    have hsq : ‖x (t + 1) - u‖ ^ 2 =
        ‖x t - u‖ ^ 2 - 2 * eta * inner ℝ (g t) (x t - u) + eta ^ 2 * ‖g t‖ ^ 2 := by
      rw [hrearr, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt heta),
          mul_pow, inner_smul_right, real_inner_comm (x t - u) (g t)]
      ring
    rw [hsq]
    field_simp [ne_of_gt heta]
    ring
  simp_rw [hone, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htel : ∑ t ∈ Finset.range T, (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * eta) =
      (‖x 0 - u‖ ^ 2 - ‖x T - u‖ ^ 2) / (2 * eta) := by
    rw [← Finset.sum_div]
    congr 1
    induction T with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [htel]
  have hnn : 0 ≤ ‖x T - u‖ ^ 2 / (2 * eta) := div_nonneg (sq_nonneg _) (by linarith)
  rw [sub_div]
  linarith

/-- Step-size calculus: for `D, G, T, η > 0`, the OGD ceiling `D²/(2η) + (η/2) T G²` is at least
`D G √T` (AM-GM), equals `D G √T` at `η* = D/(G √T)`, and only there. This is arithmetic about the
ceiling; the regret bound it applies to is `ogd_regret_sqrtT`. -/
theorem ogd_opt_stepsize (D G T eta : ℝ)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T) (heta : 0 < eta) :
    let etaStar := D / (G * Real.sqrt T)
    let bound := fun e => D ^ 2 / (2 * e) + (e / 2) * T * G ^ 2
    (D * G * Real.sqrt T ≤ bound eta) ∧
    (bound etaStar = D * G * Real.sqrt T) ∧
    (bound eta = D * G * Real.sqrt T → eta = etaStar) := by
  dsimp only
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hsT_sq : Real.sqrt T ^ 2 = T := Real.sq_sqrt (le_of_lt hT)
  have hdiff : D ^ 2 / (2 * eta) + (eta / 2) * T * G ^ 2 - D * G * Real.sqrt T =
      (D - eta * G * Real.sqrt T) ^ 2 / (2 * eta) := by
    have h1 : (D - eta * G * Real.sqrt T) ^ 2 =
        D ^ 2 - 2 * D * eta * G * Real.sqrt T + eta ^ 2 * G ^ 2 * T := by
      rw [sub_sq, mul_pow, mul_pow, hsT_sq]
      ring
    rw [h1]
    field_simp [ne_of_gt heta]
    ring
  have hle : D * G * Real.sqrt T ≤ D ^ 2 / (2 * eta) + (eta / 2) * T * G ^ 2 := by
    have hnn : 0 ≤ (D - eta * G * Real.sqrt T) ^ 2 / (2 * eta) := by positivity
    linarith
  have hatt : D ^ 2 / (2 * (D / (G * Real.sqrt T))) +
      (D / (G * Real.sqrt T) / 2) * T * G ^ 2 = D * G * Real.sqrt T := by
    field_simp [ne_of_gt hD, ne_of_gt hG, ne_of_gt hsT]
    nlinarith [hsT_sq]
  refine ⟨hle, hatt, ?_⟩
  intro heq
  have h0 : (D - eta * G * Real.sqrt T) ^ 2 / (2 * eta) = 0 := by linarith
  have h1 : (D - eta * G * Real.sqrt T) ^ 2 = 0 := by
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h (by positivity)
  have h2 : D = eta * G * Real.sqrt T := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp h1]
  field_simp [ne_of_gt hG, ne_of_gt hsT]
  linarith

/-- One-step OGD inequality under a step-contraction hypothesis: if
`‖xNext - u‖^2 ≤ ‖(x - η • g) - u‖^2` (`η > 0`; equality for the unprojected step, `≤` for a
projected step, see `proj_step_contracts`), then
`⟪g, x - u⟫ ≤ (‖x - u‖^2 - ‖xNext - u‖^2)/(2 η) + (η/2) ‖g‖^2`. -/
theorem ogd_step_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x xNext g u : E) (eta : ℝ) (heta : 0 < eta)
    (hproj : ‖xNext - u‖ ^ 2 ≤ ‖(x - eta • g) - u‖ ^ 2) :
    inner ℝ g (x - u) ≤
      (‖x - u‖ ^ 2 - ‖xNext - u‖ ^ 2) / (2 * eta) + (eta / 2) * ‖g‖ ^ 2 := by
  have hrearr : (x - eta • g) - u = (x - u) - eta • g := by abel
  have hsq : ‖(x - eta • g) - u‖ ^ 2 =
      ‖x - u‖ ^ 2 - 2 * eta * inner ℝ g (x - u) + eta ^ 2 * ‖g‖ ^ 2 := by
    rw [hrearr, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt heta),
        mul_pow, inner_smul_right, real_inner_comm (x - u) g]
    ring
  have h1 : 2 * eta * inner ℝ g (x - u) ≤ ‖x - u‖ ^ 2 - ‖xNext - u‖ ^ 2 + eta ^ 2 * ‖g‖ ^ 2 := by
    linarith
  have h2 : inner ℝ g (x - u) ≤
      (‖x - u‖ ^ 2 - ‖xNext - u‖ ^ 2 + eta ^ 2 * ‖g‖ ^ 2) / (2 * eta) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  have h3 : (‖x - u‖ ^ 2 - ‖xNext - u‖ ^ 2 + eta ^ 2 * ‖g‖ ^ 2) / (2 * eta) =
      (‖x - u‖ ^ 2 - ‖xNext - u‖ ^ 2) / (2 * eta) + (eta / 2) * ‖g‖ ^ 2 := by
    field_simp [ne_of_gt heta]
  linarith

/-- Scalar telescoping inequality used in the AdaGrad analysis (cf. Duchi-Hazan-Singer 2011,
Lemma 4 in its scalar form; this is not the AdaGrad regret theorem):
For nonnegative squared gradients `a : ℕ → ℝ` and cumulative sums `S : ℕ → ℝ`
with `0 ≤ S 0`, `S (k + 1) = S k + a k`, and `0 < S (k + 1)` for all `k < T`,
`∑ k ∈ Finset.range T, a k / √(S (k + 1)) ≤ 2 * (√(S T) - √(S 0)) ≤ 2 * √(S T)`. -/
theorem sum_div_sqrt_cumsum_le (a S : ℕ → ℝ) (T : ℕ)
    (ha : ∀ k, 0 ≤ a k) (hS0 : 0 ≤ S 0)
    (hrec : ∀ k, S (k + 1) = S k + a k)
    (hpos : ∀ k < T, 0 < S (k + 1)) :
    (∑ k ∈ Finset.range T, a k / Real.sqrt (S (k + 1)) ≤
      2 * (Real.sqrt (S T) - Real.sqrt (S 0))) ∧
    (2 * (Real.sqrt (S T) - Real.sqrt (S 0)) ≤ 2 * Real.sqrt (S T)) := by
  have hSnn : ∀ k : ℕ, 0 ≤ S k := by
    intro k
    induction k with
    | zero => exact hS0
    | succ m ih => rw [hrec m]; linarith [ha m]
  have hstep : ∀ k ∈ Finset.range T,
      a k / Real.sqrt (S (k + 1)) ≤ 2 * (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) := by
    intro k hk
    have hkT : k < T := Finset.mem_range.mp hk
    have hsp : 0 < Real.sqrt (S (k + 1)) := Real.sqrt_pos.mpr (hpos k hkT)
    have hsk_le : Real.sqrt (S k) ≤ Real.sqrt (S (k + 1)) :=
      Real.sqrt_le_sqrt (by rw [hrec k]; linarith [ha k])
    have hdiff_sq : a k =
        (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) * (Real.sqrt (S (k + 1)) + Real.sqrt (S k)) := by
      have h1 : (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) *
          (Real.sqrt (S (k + 1)) + Real.sqrt (S k)) =
          Real.sqrt (S (k + 1)) ^ 2 - Real.sqrt (S k) ^ 2 := by ring
      rw [h1, Real.sq_sqrt (hSnn (k + 1)), Real.sq_sqrt (hSnn k), hrec k]
      ring
    rw [div_le_iff₀ hsp, hdiff_sq]
    have hdiff_nn : 0 ≤ Real.sqrt (S (k + 1)) - Real.sqrt (S k) := by linarith
    nlinarith
  have hsum : ∑ k ∈ Finset.range T, a k / Real.sqrt (S (k + 1)) ≤
      ∑ k ∈ Finset.range T, 2 * (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) :=
    Finset.sum_le_sum hstep
  have htel_gen : ∀ n : ℕ, ∑ k ∈ Finset.range n, (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) =
      Real.sqrt (S n) - Real.sqrt (S 0) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have htel : ∑ k ∈ Finset.range T, 2 * (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) =
      2 * (Real.sqrt (S T) - Real.sqrt (S 0)) := by
    rw [← Finset.mul_sum, htel_gen T]
  rw [htel] at hsum
  exact ⟨hsum, by linarith [Real.sqrt_nonneg (S 0)]⟩

/-- Projection onto a convex set is non-expansive toward points of the set: if `y ∈ K` is the
metric projection of `z` onto the convex set `K` (`‖z - y‖ = ⨅ w : K, ‖z - w‖`) and `u ∈ K`, then
`‖y - u‖² ≤ ‖z - u‖²`. Proof from the variational characterisation
`⟪z - y, w - y⟫ ≤ 0` (Mathlib `norm_eq_iInf_iff_real_inner_le_zero`). -/
theorem proj_step_contracts {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {z y u : E} (hy : y ∈ K) (hu : u ∈ K)
    (hproj : ‖z - y‖ = ⨅ w : K, ‖z - w‖) :
    ‖y - u‖ ^ 2 ≤ ‖z - u‖ ^ 2 := by
  have h := (norm_eq_iInf_iff_real_inner_le_zero hK hy).mp hproj u hu
  have hzu : z - u = (z - y) + (y - u) := by abel
  have hsq : ‖z - u‖ ^ 2 = ‖z - y‖ ^ 2 + 2 * inner ℝ (z - y) (y - u) + ‖y - u‖ ^ 2 := by
    rw [hzu, norm_add_sq_real]
  have hneg : inner ℝ (z - y) (y - u) = - inner ℝ (z - y) (u - y) := by
    rw [← inner_neg_right]; congr 1; abel
  nlinarith [sq_nonneg ‖z - y‖]

/-- Loss regret of OGD (Zinkevich 2003, proof of Thm 1, constant-step case) for a fixed comparator `u`.
Modelling hypotheses: `hsub` is the subgradient inequality of `f t` at `x t` evaluated at `u`
(this holds when `f t` is convex and `g t ∈ ∂ f t (x t)`); `hstep` says the step does not move
away from `u` compared with the plain gradient step (equality for unprojected OGD, and
`proj_step_contracts` for projection onto a convex `K ∋ u`). -/
theorem ogd_convex_regret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (x g : ℕ → E) (u : E) (eta : ℝ) (T : ℕ) (heta : 0 < eta)
    (hsub : ∀ t, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hstep : ∀ t, ‖x (t + 1) - u‖ ^ 2 ≤ ‖(x t - eta • g t) - u‖ ^ 2) :
    ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
      ‖x 0 - u‖ ^ 2 / (2 * eta) + (eta / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
  have hone : ∀ t : ℕ, f t (x t) - f t u ≤
      (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * eta) + (eta / 2) * ‖g t‖ ^ 2 := by
    intro t
    have h1 := ogd_step_inequality (x t) (x (t + 1)) (g t) u eta heta (hstep t)
    have h2 : inner ℝ (g t) (u - x t) = - inner ℝ (g t) (x t - u) := by
      rw [← inner_neg_right]; congr 1; abel
    have h3 := hsub t
    linarith
  calc ∑ t ∈ Finset.range T, (f t (x t) - f t u)
      ≤ ∑ t ∈ Finset.range T, ((‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * eta) +
          (eta / 2) * ‖g t‖ ^ 2) := Finset.sum_le_sum fun t _ => hone t
    _ = (‖x 0 - u‖ ^ 2 - ‖x T - u‖ ^ 2) / (2 * eta) +
          (eta / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
          Finset.sum_range_sub' (fun t => ‖x t - u‖ ^ 2)]
    _ ≤ _ := by
        have hnn : 0 ≤ ‖x T - u‖ ^ 2 / (2 * eta) := div_nonneg (sq_nonneg _) (by linarith)
        rw [sub_div]
        linarith

/-- Projected OGD (Zinkevich 2003, proof of Thm 1, constant-step case) for a fixed comparator `u ∈ K`, `K` convex: iterates
`x t ∈ K`, each `x (t+1)` is the metric projection onto `K` of `x t - η g t`
(`hproj`, in the form of Mathlib's `norm_eq_iInf_iff_real_inner_le_zero`), and `hsub` is the
subgradient inequality at `u`. The regret bound of `ogd_convex_regret` follows. -/
theorem projected_ogd_regret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (f : ℕ → E → ℝ) (x g : ℕ → E) (u : E) (eta : ℝ) (T : ℕ)
    (heta : 0 < eta) (hu : u ∈ K) (hxK : ∀ t, x t ∈ K)
    (hproj : ∀ t, ‖(x t - eta • g t) - x (t + 1)‖ = ⨅ w : K, ‖(x t - eta • g t) - w‖)
    (hsub : ∀ t, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
      ‖x 0 - u‖ ^ 2 / (2 * eta) + (eta / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 :=
  ogd_convex_regret f x g u eta T heta hsub
    (fun t => proj_step_contracts hK (hxK (t + 1)) hu (hproj t))

/-- `O(D G √T)` regret: under the hypotheses of `ogd_convex_regret` with `‖x 0 - u‖ ≤ D` and
`‖g t‖ ≤ G`, step size `η = D/(G √T)` (`T ≥ 1`) gives loss regret `≤ D G √T`. -/
theorem ogd_regret_sqrtT {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (x g : ℕ → E) (u : E) (D G : ℝ) (T : ℕ)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hx0 : ‖x 0 - u‖ ≤ D) (hg : ∀ t, ‖g t‖ ≤ G)
    (hsub : ∀ t, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hstep : ∀ t, ‖x (t + 1) - u‖ ^ 2 ≤
      ‖(x t - (D / (G * Real.sqrt T)) • g t) - u‖ ^ 2) :
    ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤ D * G * Real.sqrt T := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTr
  have heta : 0 < D / (G * Real.sqrt T) := by positivity
  have h1 := ogd_convex_regret f x g u (D / (G * Real.sqrt T)) T heta hsub hstep
  have hsum : ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ (T : ℝ) * G ^ 2 := by
    have := Finset.sum_le_sum (s := Finset.range T) (f := fun t => ‖g t‖ ^ 2)
      (g := fun _ => G ^ 2) (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hg t) 2)
    simpa using this
  have hD2 : ‖x 0 - u‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx0 2
  have hopt := (ogd_opt_stepsize D G (T : ℝ) (D / (G * Real.sqrt T)) hD hG hTr heta).2.1
  dsimp only at hopt
  have hep : 0 ≤ D / (G * Real.sqrt T) / 2 := by positivity
  have h2 : ‖x 0 - u‖ ^ 2 / (2 * (D / (G * Real.sqrt T))) ≤
      D ^ 2 / (2 * (D / (G * Real.sqrt T))) :=
    div_le_div_of_nonneg_right hD2 (by positivity)
  have h3 : (D / (G * Real.sqrt T) / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤
      (D / (G * Real.sqrt T) / 2) * ((T : ℝ) * G ^ 2) := mul_le_mul_of_nonneg_left hsum hep
  linarith

/-- Strongly convex losses (Hazan-Agarwal-Kale 2007, Thm 1; here for the step `η_t = 1/(μ(t+1))`
indexed from `t = 0`): if each `f t` satisfies the `μ`-strong-convexity subgradient inequality at
`x t` evaluated at `u` and the step contracts as in `ogd_convex_regret`, then
`∑_{t<T} (f t (x t) - f t u) ≤ ∑_{t<T} ‖g t‖² / (2 μ (t+1))`. The proof telescopes
`b_t = (μ t / 2) ‖x t - u‖²`; no division by `η_0` occurs. -/
theorem ogd_strongly_convex_regret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (x g : ℕ → E) (u : E) (mu : ℝ) (T : ℕ) (hmu : 0 < mu)
    (hsc : ∀ t, f t (x t) + inner ℝ (g t) (u - x t) + mu / 2 * ‖u - x t‖ ^ 2 ≤ f t u)
    (hstep : ∀ t, ‖x (t + 1) - u‖ ^ 2 ≤
      ‖(x t - (1 / (mu * ((t : ℝ) + 1))) • g t) - u‖ ^ 2) :
    ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
      ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 / (2 * mu * ((t : ℝ) + 1)) := by
  set b : ℕ → ℝ := fun t => mu * (t : ℝ) / 2 * ‖x t - u‖ ^ 2 with hb
  have hone : ∀ t : ℕ, f t (x t) - f t u ≤ (b t - b (t + 1)) + ‖g t‖ ^ 2 / (2 * mu * ((t : ℝ) + 1)) := by
    intro t
    have htpos : 0 < (t : ℝ) + 1 := by positivity
    have hη : 0 < 1 / (mu * ((t : ℝ) + 1)) := by positivity
    have h1 := ogd_step_inequality (x t) (x (t + 1)) (g t) u _ hη (hstep t)
    have h2 : inner ℝ (g t) (u - x t) = - inner ℝ (g t) (x t - u) := by
      rw [← inner_neg_right]; congr 1; abel
    have h3 := hsc t
    have h4 : ‖u - x t‖ = ‖x t - u‖ := norm_sub_rev _ _
    rw [h4] at h3
    have e1 : (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * (1 / (mu * ((t : ℝ) + 1)))) =
        (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) * (mu * ((t : ℝ) + 1) / 2) := by
      field_simp
    have e2 : (1 / (mu * ((t : ℝ) + 1))) / 2 * ‖g t‖ ^ 2 =
        ‖g t‖ ^ 2 / (2 * mu * ((t : ℝ) + 1)) := by
      field_simp
    rw [e1, e2] at h1
    have e3 : b t - b (t + 1) = (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) * (mu * ((t : ℝ) + 1) / 2)
        - mu / 2 * ‖x t - u‖ ^ 2 := by
      simp only [hb]; push_cast; ring
    rw [e3]
    linarith
  calc ∑ t ∈ Finset.range T, (f t (x t) - f t u)
      ≤ ∑ t ∈ Finset.range T, ((b t - b (t + 1)) + ‖g t‖ ^ 2 / (2 * mu * ((t : ℝ) + 1))) :=
        Finset.sum_le_sum fun t _ => hone t
    _ = (b 0 - b T) + ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 / (2 * mu * ((t : ℝ) + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_range_sub']
    _ ≤ _ := by
        have hb0 : b 0 = 0 := by simp [hb]
        have hbT : 0 ≤ b T := by simp only [hb]; positivity
        linarith

/-- Logarithmic regret: under the hypotheses of `ogd_strongly_convex_regret` with `‖g t‖ ≤ G`,
`∑_{t<T} (f t (x t) - f t u) ≤ G² (1 + log T) / (2 μ)`. -/
theorem ogd_strongly_convex_log_regret {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (x g : ℕ → E) (u : E) (mu G : ℝ) (T : ℕ) (hmu : 0 < mu)
    (hg : ∀ t, ‖g t‖ ≤ G)
    (hsc : ∀ t, f t (x t) + inner ℝ (g t) (u - x t) + mu / 2 * ‖u - x t‖ ^ 2 ≤ f t u)
    (hstep : ∀ t, ‖x (t + 1) - u‖ ^ 2 ≤
      ‖(x t - (1 / (mu * ((t : ℝ) + 1))) • g t) - u‖ ^ 2) :
    ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤ G ^ 2 * (1 + Real.log T) / (2 * mu) := by
  have h1 := ogd_strongly_convex_regret f x g u mu T hmu hsc hstep
  have h2 : ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 / (2 * mu * ((t : ℝ) + 1)) ≤
      ∑ t ∈ Finset.range T, G ^ 2 / (2 * mu) * (1 / ((t : ℝ) + 1)) := by
    refine Finset.sum_le_sum fun t _ => ?_
    have htpos : 0 < (t : ℝ) + 1 := by positivity
    have hgt : ‖g t‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg t) 2
    rw [show G ^ 2 / (2 * mu) * (1 / ((t : ℝ) + 1)) = G ^ 2 / (2 * mu * ((t : ℝ) + 1)) by
      field_simp]
    exact div_le_div_of_nonneg_right hgt (by positivity)
  have h3 : ∑ t ∈ Finset.range T, G ^ 2 / (2 * mu) * (1 / ((t : ℝ) + 1)) =
      G ^ 2 / (2 * mu) * ((harmonic T : ℚ) : ℝ) := by
    rw [← Finset.mul_sum]
    congr 1
    simp [harmonic]
  have h4 := harmonic_le_one_add_log T
  have hc : 0 ≤ G ^ 2 / (2 * mu) := by positivity
  have h5 : G ^ 2 / (2 * mu) * ((harmonic T : ℚ) : ℝ) ≤ G ^ 2 / (2 * mu) * (1 + Real.log T) :=
    mul_le_mul_of_nonneg_left h4 hc
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := h3
    _ ≤ _ := h5
    _ = _ := by ring

end Formal.Stats.OnlineConvex
