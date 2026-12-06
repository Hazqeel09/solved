import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Bregman identity, Hoeffding's lemma, Hedge, Gibbs update, greedy with curvature

1. `bregman_three_point_id`: `D(x,y) + D(y,z) - D(x,z) = ⟨∇ψ(z) - ∇ψ(y), x - y⟩` (Chen–Teboulle 1993).
2. `hoeffding_bounded_mgf`: Hoeffding's lemma on `[0,1]` for a finite distribution (Hoeffding 1963).
3. `hedge_exp_weights_regret`: exponential weights with losses in `[0,1]` has regret
   `≤ ln K/η + η T/8` (Hoeffding-lemma analysis of Cesa-Bianchi–Lugosi 2006, Thm 2.2; Hedge is due
   to Freund–Schapire 1997).
4. `kl_mirror_step_opt`: the entropic mirror step minimizer is the Gibbs update, with objective gap
   `(1/η) KL(p ‖ p*)`.
5. `greedy_curvature_bound`: for a normalized monotone submodular `f` with curvature `c`, a greedy
   trajectory and an optimum set `O` disjoint from the greedy prefixes, the recurrence
   `g_{t+1} - g_t ≥ (1/k)(f(O) - c g_t)` is *derived* and unrolled to the
   Conforti–Cornuéjols-type bound `((1-(1-c/k)^k)/c) f(O) ≤ f(G_k)`.
   `greedy_recurrence_unroll` is the arithmetic unrolling alone (recurrence as hypothesis).
-/

namespace Formal.Stats.MirrorDescent

open scoped BigOperators

/-- **Theorem 1 (Bregman Divergence Exact Three-Point Identity).**
In any real inner product space, for any potential `ψ : E → ℝ` and gradient map `grad : E → E`,
the Bregman divergence `D x y = ψ x - ψ y - ⟨grad y, x - y⟩` obeys
`D x y + D y z - D x z = ⟨grad z - grad y, x - y⟩`. -/
theorem bregman_three_point_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (grad : E → E) (x y z : E) :
    let D : E → E → ℝ := fun a b => ψ a - ψ b - @inner ℝ E _ (grad b) (a - b)
    D x y + D y z - D x z = @inner ℝ E _ (grad z - grad y) (x - y) := by
  intro D
  dsimp [D]
  have h1 : x - z = (x - y) + (y - z) := by abel
  rw [h1, inner_add_right, inner_sub_left]
  ring

/-- Scalar core of Hoeffding's Lemma: for `μ ∈ [0, 1]` and all `s : ℝ`,
`exp(-s * μ) * (1 - μ + μ * exp s) ≤ exp(s^2 / 8)`. -/
private lemma hoeffding_scalar_mgf {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (s : ℝ) :
    Real.exp (-s * μ) * (1 - μ + μ * Real.exp s) ≤ Real.exp (s ^ 2 / 8) := by
  rcases eq_or_lt_of_le hμ0 with rfl | hμ0_pos
  · simp only [mul_zero, Real.exp_zero, sub_zero, zero_mul, add_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le hμ1 with rfl | hμ1_lt
  · simp only [mul_one, sub_self, zero_add, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact Real.one_le_exp (by positivity)
  have hA_pos : ∀ t : ℝ, 0 < 1 - μ + μ * Real.exp t := fun t => by
    have h1 : 0 < 1 - μ := sub_pos.mpr hμ1_lt
    have h2 : 0 < μ * Real.exp t := mul_pos hμ0_pos (Real.exp_pos t)
    linarith
  let A : ℝ → ℝ := fun t => 1 - μ + μ * Real.exp t
  let f : ℝ → ℝ := fun t => -t * μ + Real.log (A t) - t ^ 2 / 8
  let fp : ℝ → ℝ := fun t => -μ + (μ * Real.exp t) / A t - t / 4
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (fp t) t := by
    intro t
    have hA_d : HasDerivAt A (μ * Real.exp t) t := by
      have h1 : HasDerivAt (fun x => μ * Real.exp x) (μ * Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_mul μ
      simpa [A] using h1.const_add (1 - μ)
    have hlog_d : HasDerivAt (fun x => Real.log (A x)) ((μ * Real.exp t) / A t) t :=
      hA_d.log (ne_of_gt (hA_pos t))
    have hlin_d : HasDerivAt (fun x => -x * μ) (-μ) t := by
      have := (hasDerivAt_id t).neg.mul_const μ
      simpa using this
    have hsq_d : HasDerivAt (fun x => x ^ 2 / 8) (t / 4) t := by
      have h := (hasDerivAt_pow 2 t).div_const 8
      convert h using 1; ring
    exact (hlin_d.add hlog_d).sub hsq_d
  have hfp_deriv : ∀ t : ℝ,
      HasDerivAt fp (((μ * Real.exp t) / A t) * (1 - (μ * Real.exp t) / A t) - 1 / 4) t := by
    intro t
    have hnum_d : HasDerivAt (fun x => μ * Real.exp x) (μ * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul μ
    have hden_d : HasDerivAt A (μ * Real.exp t) t := by
      simpa [A] using hnum_d.const_add (1 - μ)
    have hquot_d : HasDerivAt (fun x => (μ * Real.exp x) / A x)
        (((μ * Real.exp t) * A t - (μ * Real.exp t) * (μ * Real.exp t)) / (A t) ^ 2) t :=
      hnum_d.div hden_d (ne_of_gt (hA_pos t))
    have hquot_eq : ((μ * Real.exp t) * A t - (μ * Real.exp t) * (μ * Real.exp t)) / (A t) ^ 2 =
        ((μ * Real.exp t) / A t) * (1 - (μ * Real.exp t) / A t) := by
      have hne : A t ≠ 0 := ne_of_gt (hA_pos t)
      field_simp [hne]
    rw [hquot_eq] at hquot_d
    have hlin_d : HasDerivAt (fun x => x / 4) (1 / 4) t := by
      simpa using (hasDerivAt_id t).div_const 4
    exact (hquot_d.const_add (-μ)).sub hlin_d
  have hfp_anti : Antitone fp := by
    apply antitone_of_deriv_nonpos
    · exact fun t => (hfp_deriv t).differentiableAt
    · intro t
      rw [(hfp_deriv t).deriv]
      set p : ℝ := (μ * Real.exp t) / A t
      nlinarith [sq_nonneg (p - 1 / 2)]
  have hfp0 : fp 0 = 0 := by
    dsimp [fp, A]
    simp
  have hf0 : f 0 = 0 := by
    dsimp [f, A]
    simp
  have hf_le0 : f s ≤ 0 := by
    rcases le_total 0 s with hs | hs
    · have hanti : AntitoneOn f (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hf_deriv t).deriv]
          have ht0 : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          have := hfp_anti ht0
          linarith
      have := hanti (Set.mem_Ici.mpr (le_refl 0)) hs hs
      linarith
    · have hmono : MonotoneOn f (Set.Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
        · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hf_deriv t).deriv]
          have ht0 : t ≤ (0 : ℝ) := le_of_lt (by simpa [interior_Iic] using ht)
          have := hfp_anti ht0
          linarith
      have := hmono hs (Set.mem_Iic.mpr (le_refl 0)) hs
      linarith
  have hlog_le : Real.log (Real.exp (-s * μ) * A s) ≤ s ^ 2 / 8 := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (hA_pos s)), Real.log_exp]
    dsimp [f] at hf_le0
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (mul_pos (Real.exp_pos _) (hA_pos s))] at hexp

/-- **Theorem 2 (Hoeffding's Lemma for Bounded `[0, 1]` Distributions).**
For any probability distribution `p : Fin K → ℝ` (`0 ≤ p i`, `∑ p = 1`) and values `x i ∈ [0, 1]`
with mean `μ = ∑ i, p i * x i`, for every `s : ℝ`:
`∑ i, p i * exp(s * (x i - μ)) ≤ exp(s^2 / 8)` and
`log(∑ i, p i * exp(s * (x i - μ))) ≤ s^2 / 8`. -/
theorem hoeffding_bounded_mgf {K : ℕ} (p x : Fin K → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin K, p i = 1)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (s : ℝ) :
    let μ : ℝ := ∑ i : Fin K, p i * x i
    (∑ i : Fin K, p i * Real.exp (s * (x i - μ))) ≤ Real.exp (s ^ 2 / 8) ∧
      Real.log (∑ i : Fin K, p i * Real.exp (s * (x i - μ))) ≤ s ^ 2 / 8 := by
  intro μ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ => mul_nonneg (hp_nn i) (hx0 i)
  have hμ1 : μ ≤ 1 := by
    calc μ ≤ ∑ i : Fin K, p i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx1 i) (hp_nn i)
      _ = 1 := by simp [hp_sum]
  have hconv : ∀ i : Fin K, Real.exp (s * x i) ≤ (1 - x i) + x i * Real.exp s := by
    intro i
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
      (sub_nonneg.mpr (hx1 i)) (hx0 i) (by ring : (1 - x i) + x i = 1)
    simpa [smul_eq_mul, mul_comm] using hc
  have havg : ∑ i : Fin K, p i * Real.exp (s * x i) ≤ 1 - μ + μ * Real.exp s := by
    calc ∑ i : Fin K, p i * Real.exp (s * x i)
        ≤ ∑ i : Fin K, p i * ((1 - x i) + x i * Real.exp s) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hconv i) (hp_nn i)
      _ = ∑ i : Fin K, (p i - p i * x i + (p i * x i) * Real.exp s) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : Fin K, p i) - (∑ i : Fin K, p i * x i) +
          (∑ i : Fin K, p i * x i) * Real.exp s := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 1 - μ + μ * Real.exp s := by rw [hp_sum]
  have hmgf_eq : ∑ i : Fin K, p i * Real.exp (s * (x i - μ)) =
      Real.exp (-s * μ) * ∑ i : Fin K, p i * Real.exp (s * x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hadd : s * (x i - μ) = -s * μ + s * x i := by ring
    rw [hadd, Real.exp_add]
    ring
  have hmain : ∑ i : Fin K, p i * Real.exp (s * (x i - μ)) ≤ Real.exp (s ^ 2 / 8) := by
    rw [hmgf_eq]
    calc Real.exp (-s * μ) * ∑ i : Fin K, p i * Real.exp (s * x i)
        ≤ Real.exp (-s * μ) * (1 - μ + μ * Real.exp s) :=
          mul_le_mul_of_nonneg_left havg (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp (s ^ 2 / 8) := hoeffding_scalar_mgf hμ0 hμ1 s
  refine ⟨hmain, ?_⟩
  have hpos : 0 < ∑ i : Fin K, p i * Real.exp (s * (x i - μ)) := by
    have hmin_pos : 0 < Real.exp (s * (0 - μ)) := Real.exp_pos _
    have hnotall : ∃ i : Fin K, 0 < p i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin K, p i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      linarith
    rcases hnotall with ⟨i0, hi0⟩
    have hle : p i0 * Real.exp (s * (x i0 - μ)) ≤
        ∑ i : Fin K, p i * Real.exp (s * (x i - μ)) :=
      Finset.single_le_sum (f := fun i => p i * Real.exp (s * (x i - μ)))
        (fun i _ => mul_nonneg (hp_nn i) (le_of_lt (Real.exp_pos _))) (Finset.mem_univ i0)
    have hterm : 0 < p i0 * Real.exp (s * (x i0 - μ)) := mul_pos hi0 (Real.exp_pos _)
    linarith
  have hlog := Real.log_le_log hpos hmain
  rwa [Real.log_exp] at hlog

/-- **Theorem 3 (Freund–Schapire 1997 Hedge / Exponential-Weights Regret Bound).**
Over `T` rounds with `K ≥ 1` experts, bounded losses `ℓ t i ∈ [0, 1]`, and learning rate `η > 0`,
define cumulative losses `L t i = ∑ s < t, ℓ s i`, weights `W t = ∑ i, exp(-η * L t i)`, and
exponential-weights probabilities `p t i = exp(-η * L t i) / W t`. Then for EVERY fixed expert
`iStar : Fin K`:
`(∑ t < T, ∑ i, p t i * ℓ t i) - L T iStar ≤ Real.log K / η + (η * T) / 8`. -/
theorem hedge_exp_weights_regret {K : ℕ} (hK : 0 < K) (T : ℕ) (ℓ : ℕ → Fin K → ℝ)
    (hℓ0 : ∀ t i, 0 ≤ ℓ t i) (hℓ1 : ∀ t i, ℓ t i ≤ 1) {η : ℝ} (hη : 0 < η) (iStar : Fin K) :
    let L : ℕ → Fin K → ℝ := fun t i => ∑ s ∈ Finset.range t, ℓ s i
    let W : ℕ → ℝ := fun t => ∑ i : Fin K, Real.exp (-η * L t i)
    let p : ℕ → Fin K → ℝ := fun t i => Real.exp (-η * L t i) / W t
    (∑ t ∈ Finset.range T, ∑ i : Fin K, p t i * ℓ t i) - L T iStar ≤
      Real.log (K : ℝ) / η + (η * (T : ℝ)) / 8 := by
  intro L W p
  have hW_pos : ∀ t : ℕ, 0 < W t := fun t => by
    let i0 : Fin K := ⟨0, hK⟩
    have hle : Real.exp (-η * L t i0) ≤ W t :=
      Finset.single_le_sum (f := fun i => Real.exp (-η * L t i))
        (fun i _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i0)
    linarith [Real.exp_pos (-η * L t i0)]
  have hp_nn : ∀ t i, 0 ≤ p t i := fun t i =>
    div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hW_pos t))
  have hp_sum : ∀ t, ∑ i : Fin K, p t i = 1 := fun t => by
    dsimp [p]
    rw [← Finset.sum_div, div_self (ne_of_gt (hW_pos t))]
  have hstep : ∀ t : ℕ,
      Real.log (W (t + 1)) - Real.log (W t) ≤
        -η * (∑ i : Fin K, p t i * ℓ t i) + η ^ 2 / 8 := by
    intro t
    let μt : ℝ := ∑ i : Fin K, p t i * ℓ t i
    have hratio : W (t + 1) / W t = ∑ i : Fin K, p t i * Real.exp (-η * ℓ t i) := by
      dsimp [W, p]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      have hL : L (t + 1) i = L t i + ℓ t i := Finset.sum_range_succ (fun s => ℓ s i) t
      rw [hL, mul_add, Real.exp_add]
      ring
    have hhoeff := (hoeffding_bounded_mgf (p t) (ℓ t) (hp_nn t) (hp_sum t) (hℓ0 t) (hℓ1 t) (-η)).1
    have hpull : ∑ i : Fin K, p t i * Real.exp (-η * ℓ t i) =
        Real.exp (-η * μt) * ∑ i : Fin K, p t i * Real.exp (-η * (ℓ t i - μt)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hexp : -η * ℓ t i = -η * μt + -η * (ℓ t i - μt) := by ring
      rw [hexp, Real.exp_add]; ring
    have hbound : W (t + 1) / W t ≤ Real.exp (-η * μt + η ^ 2 / 8) := by
      rw [hratio, hpull, Real.exp_add]
      have hsq : (-η) ^ 2 / 8 = η ^ 2 / 8 := by ring
      rw [hsq] at hhoeff
      exact mul_le_mul_of_nonneg_left hhoeff (le_of_lt (Real.exp_pos _))
    have hlog := Real.log_le_log (div_pos (hW_pos (t + 1)) (hW_pos t)) hbound
    rw [Real.log_div (ne_of_gt (hW_pos (t + 1))) (ne_of_gt (hW_pos t)), Real.log_exp] at hlog
    exact hlog
  have hteles : Real.log (W T) - Real.log (W 0) ≤
      -η * (∑ t ∈ Finset.range T, ∑ i : Fin K, p t i * ℓ t i) + (T : ℝ) * (η ^ 2 / 8) := by
    induction T with
    | zero => simp
    | succ m ih =>
      have hm := hstep m
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith
  have hW0 : W 0 = (K : ℝ) := by
    simp [W, L, Finset.sum_const, nsmul_eq_mul]
  have hWT_lo : -η * L T iStar ≤ Real.log (W T) := by
    have hle : Real.exp (-η * L T iStar) ≤ W T :=
      Finset.single_le_sum (f := fun i => Real.exp (-η * L T i))
        (fun i _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ iStar)
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rwa [Real.log_exp] at hlog
  rw [hW0] at hteles
  have hcomb : η * ((∑ t ∈ Finset.range T, ∑ i : Fin K, p t i * ℓ t i) - L T iStar) ≤
      Real.log (K : ℝ) + (T : ℝ) * (η ^ 2 / 8) := by linarith
  have hdiv : (∑ t ∈ Finset.range T, ∑ i : Fin K, p t i * ℓ t i) - L T iStar ≤
      (Real.log (K : ℝ) + (T : ℝ) * (η ^ 2 / 8)) / η :=
    (le_div_iff₀ hη).mpr (by linarith)
  have halg : (Real.log (K : ℝ) + (T : ℝ) * (η ^ 2 / 8)) / η =
      Real.log (K : ℝ) / η + (η * (T : ℝ)) / 8 := by
    field_simp [ne_of_gt hη]
  linarith

/-- **Theorem 4 (KL Mirror-Descent Gibbs Step Exact Optimality).**
For positive prior `q : Fin K → ℝ`, gradient `g : Fin K → ℝ`, and step size `η > 0`, let
`Z = ∑ i, q i * exp(-η * g i)` and `pStar i = q i * exp(-η * g i) / Z`. Then for EVERY
positive distribution `p : Fin K → ℝ` (`∑ p = 1`),
`∑ i, p i * g i + (1 / η) * D_KL(p ‖ q) = -(1 / η) * log Z + (1 / η) * D_KL(p ‖ pStar)`
and `0 ≤ (1 / η) * D_KL(p ‖ pStar)`. -/
theorem kl_mirror_step_opt {K : ℕ} (hK : 0 < K) (p q g : Fin K → ℝ)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin K, p i = 1)
    (hq_pos : ∀ i, 0 < q i) {η : ℝ} (hη : 0 < η) :
    let Z : ℝ := ∑ i : Fin K, q i * Real.exp (-η * g i)
    let pStar : Fin K → ℝ := fun i => q i * Real.exp (-η * g i) / Z
    (∑ i : Fin K, p i * g i) + (1 / η) * (∑ i : Fin K, p i * Real.log (p i / q i)) =
      -(1 / η) * Real.log Z + (1 / η) * (∑ i : Fin K, p i * Real.log (p i / pStar i)) ∧
      0 ≤ (1 / η) * (∑ i : Fin K, p i * Real.log (p i / pStar i)) := by
  intro Z pStar
  have hZ_pos : 0 < Z := by
    let i0 : Fin K := ⟨0, hK⟩
    have hle : q i0 * Real.exp (-η * g i0) ≤ Z :=
      Finset.single_le_sum (f := fun i => q i * Real.exp (-η * g i))
        (fun i _ => le_of_lt (mul_pos (hq_pos i) (Real.exp_pos _))) (Finset.mem_univ i0)
    linarith [mul_pos (hq_pos i0) (Real.exp_pos (-η * g i0))]
  have hpS_pos : ∀ i, 0 < pStar i := fun i =>
    div_pos (mul_pos (hq_pos i) (Real.exp_pos _)) hZ_pos
  have hpS_sum : ∑ i : Fin K, pStar i = 1 := by
    dsimp [pStar]
    rw [← Finset.sum_div, div_self (ne_of_gt hZ_pos)]
  have hid : (∑ i : Fin K, p i * g i) + (1 / η) * (∑ i : Fin K, p i * Real.log (p i / q i)) =
      -(1 / η) * Real.log Z + (1 / η) * (∑ i : Fin K, p i * Real.log (p i / pStar i)) := by
    have hlog_pt : ∀ i : Fin K,
        Real.log (p i / pStar i) = Real.log (p i / q i) + η * g i + Real.log Z := fun i => by
      have heq : p i / pStar i = (p i / q i) * Real.exp (η * g i) * Z := by
        dsimp [pStar]
        have hq := ne_of_gt (hq_pos i)
        have hZ := ne_of_gt hZ_pos
        have hexp : Real.exp (-η * g i) = (Real.exp (η * g i))⁻¹ := by
          rw [← Real.exp_neg]; ring_nf
        rw [hexp]
        field_simp [hq, hZ, ne_of_gt (Real.exp_pos (η * g i))]
      rw [heq, Real.log_mul (ne_of_gt (mul_pos (div_pos (hp_pos i) (hq_pos i)) (Real.exp_pos _)))
        (ne_of_gt hZ_pos), Real.log_mul (ne_of_gt (div_pos (hp_pos i) (hq_pos i)))
        (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    have hsum : ∑ i : Fin K, p i * Real.log (p i / pStar i) =
        (∑ i : Fin K, p i * Real.log (p i / q i)) + η * (∑ i : Fin K, p i * g i) +
          Real.log Z := by
      simp_rw [hlog_pt]
      calc ∑ i : Fin K, p i * (Real.log (p i / q i) + η * g i + Real.log Z)
          = ∑ i : Fin K, (p i * Real.log (p i / q i) + η * (p i * g i) + p i * Real.log Z) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin K, p i * Real.log (p i / q i)) +
            η * (∑ i : Fin K, p i * g i) + (∑ i : Fin K, p i) * Real.log Z := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ i : Fin K, p i * Real.log (p i / q i)) + η * (∑ i : Fin K, p i * g i) +
            Real.log Z := by rw [hp_sum, one_mul]
    rw [hsum]
    field_simp [ne_of_gt hη]
    ring
  refine ⟨hid, ?_⟩
  apply mul_nonneg (by positivity)
  have hkl : 0 ≤ ∑ i : Fin K, p i * Real.log (p i / pStar i) := by
    have hpt : ∀ i : Fin K, p i - pStar i ≤ p i * Real.log (p i / pStar i) := fun i => by
      have hlog : Real.log (pStar i / p i) ≤ pStar i / p i - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hpS_pos i) (hp_pos i))
      have hinv : Real.log (pStar i / p i) = -Real.log (p i / pStar i) := by
        rw [← Real.log_inv, inv_div]
      have hmul := mul_le_mul_of_nonneg_left (by linarith : -Real.log (p i / pStar i) ≤
        pStar i / p i - 1) (le_of_lt (hp_pos i))
      have heq : p i * (pStar i / p i - 1) = pStar i - p i := by
        field_simp [ne_of_gt (hp_pos i)]
      linarith
    calc (0 : ℝ) = (∑ i : Fin K, p i) - (∑ i : Fin K, pStar i) := by rw [hp_sum, hpS_sum, sub_self]
      _ = ∑ i : Fin K, (p i - pStar i) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ i : Fin K, p i * Real.log (p i / pStar i) := Finset.sum_le_sum fun i _ => hpt i
  exact hkl

/-- **Unrolling of the greedy recurrence (arithmetic lemma).**
For budget `k ≥ 1`, `c ∈ (0, 1]`, `OPT ≥ 0` and a real sequence `g` with `g 0 = 0` and
`g (t + 1) - g t ≥ (1 / k) * (OPT - c * g t)` for all `t < k`,
`((1 - exp(-c)) / c) * OPT ≤ ((1 - (1 - c / k)^k) / c) * OPT ≤ g k`.
This is only the arithmetic step: the recurrence is a hypothesis here. It is derived from
monotone submodularity and curvature in `greedy_curvature_bound` below (for an optimal set
disjoint from the greedy prefixes). -/
theorem greedy_recurrence_unroll {k : ℕ} (hk : 0 < k) {c OPT : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hOPT : 0 ≤ OPT) (g : ℕ → ℝ) (hg0 : g 0 = 0)
    (hstep : ∀ t : ℕ, t < k → g (t + 1) - g t ≥ (1 / (k : ℝ)) * (OPT - c * g t)) :
    ((1 - Real.exp (-c)) / c) * OPT ≤ ((1 - (1 - c / (k : ℝ)) ^ k) / c) * OPT ∧
      ((1 - (1 - c / (k : ℝ)) ^ k) / c) * OPT ≤ g k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1ck_nn : 0 ≤ 1 - c / (k : ℝ) := by
    have hle : c / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith)
    linarith
  have hrec : ∀ t : ℕ, t ≤ k → OPT - c * g t ≤ (1 - c / (k : ℝ)) ^ t * OPT := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [hg0]
    | succ m ih =>
      intro hm
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      have hih := ih (le_of_lt hm_lt)
      have hst := hstep m hm_lt
      have hmul_c : c * (g (m + 1) - g m) ≥ c * ((1 / (k : ℝ)) * (OPT - c * g m)) :=
        mul_le_mul_of_nonneg_left hst (le_of_lt hc0)
      have hstep_gap : OPT - c * g (m + 1) ≤ (1 - c / (k : ℝ)) * (OPT - c * g m) := by
        have halg : c * ((1 / (k : ℝ)) * (OPT - c * g m)) = (c / (k : ℝ)) * (OPT - c * g m) := by
          ring
        linarith
      have hmul_ih := mul_le_mul_of_nonneg_left hih h1ck_nn
      rw [pow_succ']
      linarith
  have hfinal := hrec k (le_refl k)
  have hgk : ((1 - (1 - c / (k : ℝ)) ^ k) / c) * OPT ≤ g k := by
    have h1 : (1 - (1 - c / (k : ℝ)) ^ k) * OPT ≤ c * g k := by linarith
    have h2 := (div_le_iff₀ hc0).mpr (by linarith : (1 - (1 - c / (k : ℝ)) ^ k) * OPT ≤ g k * c)
    have heq : ((1 - (1 - c / (k : ℝ)) ^ k) / c) * OPT =
        ((1 - (1 - c / (k : ℝ)) ^ k) * OPT) / c := by ring
    linarith
  have hexp_le : (1 - c / (k : ℝ)) ^ k ≤ Real.exp (-c) := by
    have h1 : 1 - c / (k : ℝ) ≤ Real.exp (-(c / (k : ℝ))) := by
      linarith [Real.add_one_le_exp (-(c / (k : ℝ)))]
    have hpow := pow_le_pow_left₀ h1ck_nn h1 k
    rw [← Real.exp_nat_mul] at hpow
    have hcancel : (k : ℝ) * -(c / (k : ℝ)) = -c := by field_simp [ne_of_gt hk_pos]
    rwa [hcancel] at hpow
  refine ⟨?_, hgk⟩
  apply mul_le_mul_of_nonneg_right _ hOPT
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hc0)


/-! ### Greedy maximization of a monotone submodular function with curvature

Set functions are `f : Finset V → ℝ` on a finite ground set `V`. -/

section Greedy

variable {V : Type*} [DecidableEq V]

/-- Normalized monotone submodular set function. -/
structure MonoSubmod (f : Finset V → ℝ) : Prop where
  empty : f ∅ = 0
  mono : ∀ A B, A ⊆ B → f A ≤ f B
  submod : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-- Curvature property with parameter `c`: every singleton keeps at least a `(1 - c)` fraction of
its value as marginal gain at every set not containing it. -/
def Curv (f : Finset V → ℝ) (c : ℝ) : Prop :=
  ∀ (j : V) (A : Finset V), j ∉ A → (1 - c) * f {j} ≤ f (insert j A) - f A

variable {f : Finset V → ℝ}

/-- Diminishing returns from submodularity. -/
lemma MonoSubmod.dim_returns (hf : MonoSubmod f) {A B : Finset V} (hAB : A ⊆ B) {j : V}
    (hj : j ∉ B) : f (insert j B) - f B ≤ f (insert j A) - f A := by
  have h := hf.submod (insert j A) B
  have h1 : insert j A ∪ B = insert j B := by
    rw [Finset.insert_union, Finset.union_eq_right.mpr hAB]
  have h2 : insert j A ∩ B = A := by
    rw [Finset.insert_inter_of_notMem hj, Finset.inter_eq_left.mpr hAB]
  rw [h1, h2] at h
  linarith

/-- The total-curvature definition `c = 1 - min_j f(j | V∖j)/f(j)` implies the curvature
property used below (for `V` finite). -/
lemma curv_of_total [Fintype V] (hf : MonoSubmod f) {c : ℝ}
    (h : ∀ j : V, (1 - c) * f {j} ≤ f Finset.univ - f (Finset.univ.erase j)) : Curv f c := by
  intro j A hj
  have hAB : A ⊆ Finset.univ.erase j := fun x hx =>
    Finset.mem_erase.mpr ⟨fun hxj => hj (hxj ▸ hx), Finset.mem_univ x⟩
  have := hf.dim_returns hAB (j := j) (by simp)
  rw [Finset.insert_erase (Finset.mem_univ j)] at this
  linarith [h j]

/-- Sum of marginal gains dominates the marginal gain of the union. -/
lemma MonoSubmod.marginal_sum (hf : MonoSubmod f) (S T : Finset V) :
    f (S ∪ T) - f S ≤ ∑ o ∈ T, (f (insert o S) - f S) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert o T ho ih =>
    rw [Finset.sum_insert ho]
    by_cases hoS : o ∈ S
    · have h1 : S ∪ insert o T = S ∪ T := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hoS
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      rw [h1, Finset.insert_eq_of_mem hoS]
      linarith
    · have hoST : o ∉ S ∪ T := by simp [hoS, ho]
      have h1 : S ∪ insert o T = insert o (S ∪ T) := by
        rw [Finset.union_insert]
      have hd := hf.dim_returns (Finset.subset_union_left (s₂ := T)) hoST
      rw [h1]
      linarith

/-- Curvature gives a `(1 - c)` share of the value of a set `S` when it is added to a disjoint
set `T`. -/
lemma curv_union (hf : MonoSubmod f) {c : ℝ} (hc1 : c ≤ 1) (hcurv : Curv f c) (T : Finset V) :
    ∀ S : Finset V, Disjoint S T → (1 - c) * f S ≤ f (S ∪ T) - f T := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp [hf.empty]
  | insert j S hjS ih =>
    intro hd
    have hdS : Disjoint S T := Finset.disjoint_of_subset_left (Finset.subset_insert j S) hd
    have hjT : j ∉ T := fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_self j S) h
    have hjST : j ∉ S ∪ T := by simp [hjS, hjT]
    have hih := ih hdS
    have hcj := hcurv j (S ∪ T) hjST
    have hsub : f (insert j S) ≤ f S + f {j} := by
      have h := hf.submod S {j}
      have h1 : S ∪ {j} = insert j S := by rw [Finset.union_comm]; rfl
      have h2 : S ∩ {j} = ∅ := by
        rw [Finset.inter_singleton_of_notMem hjS]
      rw [h1, h2, hf.empty] at h
      linarith
    have h1c : 0 ≤ 1 - c := by linarith
    have hun : insert j S ∪ T = insert j (S ∪ T) := by rw [Finset.insert_union]
    rw [hun]
    nlinarith [mul_le_mul_of_nonneg_left hsub h1c]

/-- A greedy trajectory of length `k` for `f`: `G 0 = ∅`, and at each step `t < k` an element
`j ∉ G t` of maximal marginal gain among elements outside `G t` is added (ties arbitrary). -/
def IsGreedy (f : Finset V → ℝ) (G : ℕ → Finset V) (k : ℕ) : Prop :=
  G 0 = ∅ ∧ ∀ t, t < k → ∃ j, j ∉ G t ∧ G (t + 1) = insert j (G t) ∧
    ∀ x, x ∉ G t → f (insert x (G t)) ≤ f (insert j (G t))

/-- **Greedy for monotone submodular functions with curvature (cardinality constraint).**
Let `f` be normalized, monotone, submodular with the curvature property for `c ∈ (0, 1]`,
`G` a greedy trajectory of length `k ≥ 1`, and `O` a set with `|O| ≤ k` disjoint from every
greedy prefix `G t` (`t < k`). Then the greedy recurrence
`f (G (t+1)) - f (G t) ≥ (1/k) (f O - c f (G t))` holds, and consequently
`((1 - e^{-c})/c) f O ≤ ((1 - (1 - c/k)^k)/c) f O ≤ f (G k)`.
The disjointness hypothesis is used for the curvature step; the case of an optimal set that
meets the greedy prefixes is not covered. -/
theorem greedy_curvature_bound {k : ℕ} (hk : 0 < k) (hf : MonoSubmod f) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hcurv : Curv f c) (G : ℕ → Finset V) (hG : IsGreedy f G k)
    (O : Finset V) (hOcard : O.card ≤ k) (hOdisj : ∀ t, t < k → Disjoint O (G t)) :
    (∀ t, t < k → f (G (t + 1)) - f (G t) ≥ (1 / (k : ℝ)) * (f O - c * f (G t))) ∧
    ((1 - Real.exp (-c)) / c) * f O ≤ ((1 - (1 - c / (k : ℝ)) ^ k) / c) * f O ∧
      ((1 - (1 - c / (k : ℝ)) ^ k) / c) * f O ≤ f (G k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hOpt : 0 ≤ f O := by
    have := hf.mono ∅ O (Finset.empty_subset O)
    rwa [hf.empty] at this
  have hstep : ∀ t, t < k → f (G (t + 1)) - f (G t) ≥ (1 / (k : ℝ)) * (f O - c * f (G t)) := by
    intro t ht
    obtain ⟨j, hjG, hGt, hmax⟩ := hG.2 t ht
    rw [hGt]
    set a := f (insert j (G t)) - f (G t) with ha
    have ha_nn : 0 ≤ a := by
      have := hf.mono (G t) (insert j (G t)) (Finset.subset_insert j _)
      linarith
    have hOd := hOdisj t ht
    have hterm : ∀ o ∈ O, f (insert o (G t)) - f (G t) ≤ a := by
      intro o ho
      have hoG : o ∉ G t := fun h => Finset.disjoint_left.mp hOd ho h
      have := hmax o hoG
      linarith
    have hsum : ∑ o ∈ O, (f (insert o (G t)) - f (G t)) ≤ (k : ℝ) * a := by
      calc ∑ o ∈ O, (f (insert o (G t)) - f (G t)) ≤ ∑ _o ∈ O, a := Finset.sum_le_sum hterm
        _ = (O.card : ℝ) * a := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hOcard) ha_nn
    have hmarg := hf.marginal_sum (G t) O
    have hcu := curv_union hf hc1 hcurv O (G t) hOd.symm
    have hmain : f O - c * f (G t) ≤ (k : ℝ) * a := by linarith
    rw [ge_iff_le, one_div, inv_mul_le_iff₀ hk_pos]
    exact hmain
  have hunroll := greedy_recurrence_unroll hk hc0 hc1 hOpt (fun t => f (G t))
    (by show f (G 0) = 0; rw [hG.1, hf.empty]) hstep
  exact ⟨hstep, hunroll⟩

end Greedy

end Formal.Stats.MirrorDescent
