import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Deriv
import Formal.Stats.MirrorDescent
/-!
# Bradley–Terry / Elo: transitivity, cycle impossibility, NLL curvature, Hoeffding sample size, Elo step

All results are classical (see PROOF.md for attributions). Statements:
1. `bt_transitivity_odds`: `σ(r₁-r₂) ∈ (0,1)`, `σ(d)+σ(-d)=1`, and `logit σ(d) = d`, hence additive
   log-odds transitivity.
2. `intransitive_cycle_wall`: `min (σ(r₁-r₂), σ(r₂-r₃), σ(r₃-r₁)) ≤ 1/2` for all real ratings.
3. `bt_nll_strict_convex`: `ℓ(d) = ln(1+e^{-d})` has `ℓ' = -(1-σ)`, `ℓ'' = σ(1-σ) ∈ (0, 1/4]`.
4. `bt_margin_le`, `bern_lower_tail`, `bt_hoeffding_sample_sufficient`: the margin `σ(Δ)-1/2 ≤ Δ/4`;
   Hoeffding's one-sided tail bound for `N` i.i.d. Bernoulli(μ) outcomes (finite product space,
   proved from Hoeffding's lemma in `Formal.Stats.MirrorDescent`); and the resulting sufficient sample
   size `N ≥ ln(1/δ)/(2 m²)` for the majority vote to be correct with probability `≥ 1-δ`.
   Only sufficiency is proved; no lower bound (necessity) on the sample size is formalized.
5. `elo_kfactor_drift`: Elo step bound, expected drift and variance of one Elo update.
-/
namespace Formal.Stats.BradleyTerry

/-- Logistic Bradley–Terry pairwise win probability `σ(r₁ - r₂) = 1 / (1 + exp(-(r₁ - r₂)))`. -/
noncomputable def btProb (d : ℝ) : ℝ := 1 / (1 + Real.exp (-d))

/-- **Theorem 1 (Bradley–Terry Symmetry, Bounds, and Exact Log-Odds Transitivity).**
For all ratings `r₁, r₂, r₃ : ℝ`:
(a) `0 < btProb (r₁ - r₂) < 1`;
(b) `btProb (r₁ - r₂) + btProb (r₂ - r₁) = 1`;
(c) Exact log-odds transitivity:
    `ln(btProb (r₁ - r₃) / (1 - btProb (r₁ - r₃))) =
      ln(btProb (r₁ - r₂) / (1 - btProb (r₁ - r₂))) + ln(btProb (r₂ - r₃) / (1 - btProb (r₂ - r₃)))`. -/
theorem bt_transitivity_odds (r₁ r₂ r₃ : ℝ) :
    0 < btProb (r₁ - r₂) ∧ btProb (r₁ - r₂) < 1 ∧
      btProb (r₁ - r₂) + btProb (r₂ - r₁) = 1 ∧
      Real.log (btProb (r₁ - r₃) / (1 - btProb (r₁ - r₃))) =
        Real.log (btProb (r₁ - r₂) / (1 - btProb (r₁ - r₂))) +
          Real.log (btProb (r₂ - r₃) / (1 - btProb (r₂ - r₃))) := by
  have hlogit : ∀ d : ℝ, Real.log (btProb d / (1 - btProb d)) = d := by
    intro d
    dsimp [btProb]
    have hexp : 0 < Real.exp (-d) := Real.exp_pos (-d)
    have hden : 0 < 1 + Real.exp (-d) := by linarith
    have h1m : 1 - 1 / (1 + Real.exp (-d)) = Real.exp (-d) / (1 + Real.exp (-d)) := by
      field_simp [ne_of_gt hden]; ring
    have hq : (1 / (1 + Real.exp (-d))) / (1 - 1 / (1 + Real.exp (-d))) = Real.exp d := by
      rw [h1m, div_div_div_cancel_right₀ (ne_of_gt hden), Real.exp_neg]
      field_simp [ne_of_gt (Real.exp_pos d)]
    rw [hq, Real.log_exp]
  have hpos : 0 < btProb (r₁ - r₂) := by
    dsimp [btProb]; positivity
  have hlt1 : btProb (r₁ - r₂) < 1 := by
    dsimp [btProb]
    rw [div_lt_one (by linarith [Real.exp_pos (-(r₁ - r₂))])]
    linarith [Real.exp_pos (-(r₁ - r₂))]
  have hsym : btProb (r₁ - r₂) + btProb (r₂ - r₁) = 1 := by
    dsimp [btProb]
    have hneg : -(r₂ - r₁) = r₁ - r₂ := by ring
    rw [hneg, Real.exp_neg]
    have he : 0 < Real.exp (r₁ - r₂) := Real.exp_pos _
    have hd1 : (1 + (Real.exp (r₁ - r₂))⁻¹) ≠ 0 := ne_of_gt (by positivity)
    have hd2 : (1 + Real.exp (r₁ - r₂)) ≠ 0 := ne_of_gt (by linarith)
    field_simp [hd1, hd2, ne_of_gt he]
    ring
  refine ⟨hpos, hlt1, hsym, ?_⟩
  rw [hlogit, hlogit, hlogit]; ring

/-- **Theorem 2 (Intransitive Cycle Impossibility Wall for 1D Scalar Ratings).**
For EVERY triple of scalar ratings `r₁, r₂, r₃ : ℝ`, at least one cyclic matchup has win
probability `≤ 1 / 2`: `min (btProb (r₁ - r₂)) (min (btProb (r₂ - r₃)) (btProb (r₃ - r₁))) ≤ 1 / 2`. -/
theorem intransitive_cycle_wall (r₁ r₂ r₃ : ℝ) :
    min (btProb (r₁ - r₂)) (min (btProb (r₂ - r₃)) (btProb (r₃ - r₁))) ≤ 1 / 2 := by
  have hle_half : ∀ d : ℝ, d ≤ 0 → btProb d ≤ 1 / 2 := by
    intro d hd
    dsimp [btProb]
    have h1 : 1 ≤ Real.exp (-d) := Real.one_le_exp (by linarith)
    have hden : 0 < 1 + Real.exp (-d) := by linarith
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    linarith
  by_cases h12 : r₁ - r₂ ≤ 0
  · exact le_trans (min_le_left _ _) (hle_half _ h12)
  · by_cases h23 : r₂ - r₃ ≤ 0
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (hle_half _ h23))
    · have h31 : r₃ - r₁ ≤ 0 := by linarith
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (hle_half _ h31))

/-- **Theorem 3 (Bradley–Terry Negative Log-Likelihood Global Strict Convexity & `1/4` Smoothness).**
For `ℓ(d) = ln(1 + exp(-d))`, `ℓ'(d) = -(1 - btProb d)` and `ℓ''(d) = btProb d * (1 - btProb d)`,
which satisfies `0 < ℓ''(d) ≤ 1 / 4` globally for every `d : ℝ`. -/
theorem bt_nll_strict_convex (d : ℝ) :
    HasDerivAt (fun t => Real.log (1 + Real.exp (-t))) (-(1 - btProb d)) d ∧
      HasDerivAt (fun t => -(1 - btProb t)) (btProb d * (1 - btProb d)) d ∧
      0 < btProb d * (1 - btProb d) ∧ btProb d * (1 - btProb d) ≤ 1 / 4 := by
  have he : 0 < Real.exp (-d) := Real.exp_pos (-d)
  have hden : 0 < 1 + Real.exp (-d) := by linarith
  have hden_ne : 1 + Real.exp (-d) ≠ 0 := ne_of_gt hden
  have hexp_d : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-d)) d := by
    have hneg : HasDerivAt (fun t => -t) (-1) d := (hasDerivAt_id d).neg
    simpa using hneg.exp
  have h1pe : HasDerivAt (fun t => 1 + Real.exp (-t)) (-Real.exp (-d)) d :=
    hexp_d.const_add (1 : ℝ)
  have hd1 : HasDerivAt (fun t => Real.log (1 + Real.exp (-t))) (-(1 - btProb d)) d := by
    have hlog := h1pe.log hden_ne
    have hval : -Real.exp (-d) / (1 + Real.exp (-d)) = -(1 - btProb d) := by
      dsimp [btProb]; field_simp [hden_ne]; ring
    rwa [hval] at hlog
  have hd2 : HasDerivAt (fun t => -(1 - btProb t)) (btProb d * (1 - btProb d)) d := by
    have hinv : HasDerivAt (fun t => (1 + Real.exp (-t))⁻¹)
        (-(-Real.exp (-d)) / (1 + Real.exp (-d)) ^ 2) d := h1pe.inv hden_ne
    have hfn : (fun t => -(1 - btProb t)) = (fun t => (1 + Real.exp (-t))⁻¹ - 1) := by
      ext t; dsimp [btProb]; ring
    have hsub := hinv.sub_const (1 : ℝ)
    have hval : -(-Real.exp (-d)) / (1 + Real.exp (-d)) ^ 2 = btProb d * (1 - btProb d) := by
      dsimp [btProb]; field_simp [hden_ne]; ring
    rw [hfn]
    rwa [hval] at hsub
  have hp0 : 0 < btProb d := by dsimp [btProb]; positivity
  have hp1 : btProb d < 1 := by
    dsimp [btProb]; rw [div_lt_one hden]; linarith
  refine ⟨hd1, hd2, mul_pos hp0 (by linarith), ?_⟩
  nlinarith [sq_nonneg (btProb d - 1 / 2)]

/-- **Theorem 4a (logistic margin bound).** For `Δ > 0`, `0 < btProb Δ - 1 / 2 ≤ Δ / 4`
(elementary; proved via `f(t) = (1+t)e^{-t} - (1-t)e^t` being monotone on `[0, Δ/2]`). -/
theorem bt_margin_le {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < btProb Δ - 1 / 2 ∧ btProb Δ - 1 / 2 ≤ Δ / 4 := by
  have he_lt1 : Real.exp (-Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he_pos : 0 < Real.exp (-Δ) := Real.exp_pos (-Δ)
  have hden : 0 < 1 + Real.exp (-Δ) := by linarith
  have hmargin_pos : 0 < btProb Δ - 1 / 2 := by
    dsimp [btProb]
    have : 1 / 2 < 1 / (1 + Real.exp (-Δ)) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]; linarith
    linarith
  have hmargin_le : btProb Δ - 1 / 2 ≤ Δ / 4 := by
    -- With u = Δ/2: the claim is (1 - e^{-Δ})/(1 + e^{-Δ}) ≤ u, equivalent to f(u) ≥ 0 for
    -- f(t) = (1 + t) e^{-t} - (1 - t) e^t, f(0) = 0, f'(t) = t (e^t - e^{-t}) ≥ 0 on [0, u].
    set u : ℝ := Δ / 2
    have hu : 0 < u := by dsimp [u]; linarith
    let f : ℝ → ℝ := fun t => (1 + t) * Real.exp (-t) - (1 - t) * Real.exp t
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt f (t * (Real.exp t - Real.exp (-t))) t := by
      intro t _
      have h1 : HasDerivAt (fun s => (1 + s) * Real.exp (-s))
          (1 * Real.exp (-t) + (1 + t) * (-Real.exp (-t))) t := by
        have ha : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
        have hb : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        exact ha.fun_mul hb
      have h2 : HasDerivAt (fun s => (1 - s) * Real.exp s)
          ((-1) * Real.exp t + (1 - t) * Real.exp t) t := by
        have ha : HasDerivAt (fun s => 1 - s) (-1) t := by
          have h := (hasDerivAt_id t).neg.const_add (1 : ℝ)
          have hfn : (fun x => (1 : ℝ) + (-id) x) = (fun s => 1 - s) := by
            ext s; simp [sub_eq_add_neg]
          rwa [hfn] at h
        exact ha.fun_mul (Real.hasDerivAt_exp t)
      have hsub := h1.sub h2
      have hval : (1 * Real.exp (-t) + (1 + t) * (-Real.exp (-t))) -
          ((-1) * Real.exp t + (1 - t) * Real.exp t) = t * (Real.exp t - Real.exp (-t)) := by ring
      rwa [hval] at hsub
    have hmono : MonotoneOn f (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_mem := interior_subset ht
        rw [(hderiv t ht_mem).deriv]
        have ht0 : 0 ≤ t := ht_mem.1
        have hexp_ge : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
        exact mul_nonneg ht0 (by linarith)
    have hf0 : f 0 = 0 := by dsimp [f]; simp
    have hfu : 0 ≤ f u := by
      rw [← hf0]
      exact hmono ⟨le_refl 0, le_of_lt hu⟩ ⟨le_of_lt hu, le_refl u⟩ (le_of_lt hu)
    -- Multiply f u ≥ 0 by exp(-u) > 0 to relate to exp(-Δ) = exp(-2u)
    have hmul : 0 ≤ Real.exp (-u) * f u := mul_nonneg (le_of_lt (Real.exp_pos (-u))) hfu
    have hexp2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-Δ) := by
      rw [← Real.exp_add]; congr 1; dsimp [u]; ring
    have hexp0 : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add]; simp
    have hineq : 1 - Real.exp (-Δ) ≤ u * (1 + Real.exp (-Δ)) := by
      have hexp_f : Real.exp (-u) * f u = (1 + u) * Real.exp (-Δ) - (1 - u) := by
        dsimp [f]
        calc Real.exp (-u) * ((1 + u) * Real.exp (-u) - (1 - u) * Real.exp u)
            = (1 + u) * (Real.exp (-u) * Real.exp (-u)) - (1 - u) * (Real.exp (-u) * Real.exp u) := by ring
          _ = (1 + u) * Real.exp (-Δ) - (1 - u) * 1 := by rw [hexp2, hexp0]
          _ = (1 + u) * Real.exp (-Δ) - (1 - u) := by ring
      linarith
    dsimp [btProb]
    have hdiff : 1 / (1 + Real.exp (-Δ)) - 1 / 2 = (1 - Real.exp (-Δ)) / (2 * (1 + Real.exp (-Δ))) := by
      field_simp [ne_of_gt hden]; ring
    rw [hdiff, div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]
    dsimp [u] at hineq
    linarith
  exact ⟨hmargin_pos, hmargin_le⟩

/-- **Theorem 5 (Elo Single-Game Step Bound, Unbiased Drift, and Variance Envelope).**
For learning rate `K > 0`, outcome `y ∈ {0, 1}` (`0 ≤ y ≤ 1`), predicted win probability
`p ∈ (0, 1)`, and true win probability `p_true ∈ [0, 1]`:
(a) Step magnitude: `|K * (y - p)| < K`;
(b) Expected drift: `p_true * (K * (1 - p)) + (1 - p_true) * (K * (0 - p)) = K * (p_true - p)`;
(c) One-step update variance: `K^2 * p_true * (1 - p_true) ≤ K^2 / 4`. -/
theorem elo_kfactor_drift {K y p ptrue : ℝ}
    (hK : 0 < K) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    |K * (y - p)| < K ∧
      ptrue * (K * (1 - p)) + (1 - ptrue) * (K * (0 - p)) = K * (ptrue - p) ∧
      K ^ 2 * ptrue * (1 - ptrue) ≤ K ^ 2 / 4 ∧
      ptrue * (K * (1 - p) - K * (ptrue - p)) ^ 2 + (1 - ptrue) * (K * (0 - p) - K * (ptrue - p)) ^ 2
        = K ^ 2 * ptrue * (1 - ptrue) := by
  refine ⟨?_, by ring, ?_, by ring⟩
  · rw [abs_mul, abs_of_pos hK]
    have habs : |y - p| < 1 := by rw [abs_lt]; constructor <;> linarith
    nlinarith
  · nlinarith [sq_nonneg (ptrue - 1 / 2), sq_nonneg K]


open scoped BigOperators

/-- Probability of the outcome vector `ω` of `N` independent Bernoulli(`μ`) trials
(`true` = win): `∏ i, (μ if ω i else 1 - μ)`. -/
noncomputable def bernW (μ : ℝ) {N : ℕ} (ω : Fin N → Bool) : ℝ :=
  ∏ i, (if ω i then μ else 1 - μ)

/-- Number of wins in the outcome vector, as a real number. -/
noncomputable def wins {N : ℕ} (ω : Fin N → Bool) : ℝ := ∑ i, (if ω i then (1 : ℝ) else 0)

/-- The Bernoulli product weights form a probability distribution on `Fin N → Bool`. -/
theorem bernW_sum {μ : ℝ} (N : ℕ) : ∑ ω : Fin N → Bool, bernW μ ω = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset Bool))
    (fun _ (b : Bool) => if b then μ else 1 - μ)
  rw [Fintype.piFinset_univ] at h
  have h2 : ∑ ω : Fin N → Bool, bernW μ ω = ∏ _i : Fin N, ∑ b : Bool, (if b then μ else 1 - μ) :=
    h.symm
  rw [h2]
  simp

/-- Exponential-moment bound for a single Bernoulli(μ) trial, `s ≥ 0`, `μ ∈ [0,1]`:
`μ e^{-s/2} + (1-μ) e^{s/2} ≤ exp(-s (μ - 1/2) + s²/8)`. -/
private lemma bern_mgf {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (s : ℝ) :
    μ * Real.exp (s * (1 / 2 - 1)) + (1 - μ) * Real.exp (s * (1 / 2 - 0)) ≤
      Real.exp (-s * (μ - 1 / 2) + s ^ 2 / 8) := by
  have h := (Formal.Stats.MirrorDescent.hoeffding_bounded_mgf (K := 2) ![1 - μ, μ] ![0, 1]
    (by intro i; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_two])
    (by intro i; fin_cases i <;> simp) (by intro i; fin_cases i <;> simp) (-s)).1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hm : (1 - μ) * 0 + μ * 1 = μ := by ring
  rw [hm] at h
  have e1 : Real.exp (s * (1 / 2 - 1)) = Real.exp (-s * (μ - 1 / 2)) *
      Real.exp (-s * (1 - μ)) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (s * (1 / 2 - 0)) = Real.exp (-s * (μ - 1 / 2)) *
      Real.exp (-s * (0 - μ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, Real.exp_add]
  have hpos := Real.exp_pos (-s * (μ - 1 / 2))
  have : μ * (Real.exp (-s * (μ - 1 / 2)) * Real.exp (-s * (1 - μ))) +
      (1 - μ) * (Real.exp (-s * (μ - 1 / 2)) * Real.exp (-s * (0 - μ))) =
      Real.exp (-s * (μ - 1 / 2)) *
        ((1 - μ) * Real.exp (-s * (0 - μ)) + μ * Real.exp (-s * (1 - μ))) := by ring
  rw [this]
  calc _ ≤ Real.exp (-s * (μ - 1 / 2)) * Real.exp ((-s) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = _ := by
      rw [neg_sq]

/-- **Hoeffding's inequality, one-sided, for i.i.d. Bernoulli trials (finite product space).**
For `μ ∈ [1/2, 1]` and `N` independent Bernoulli(`μ`) trials, the probability that at most half the
trials are wins is at most `exp (-2 N (μ - 1/2)^2)`. Proved by the Chernoff method with
`s = 4 (μ - 1/2)` and Hoeffding's lemma (`hoeffding_bounded_mgf`). -/
theorem bern_lower_tail {μ : ℝ} (hμ0 : 1 / 2 ≤ μ) (hμ1 : μ ≤ 1) (N : ℕ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => 2 * wins ω ≤ N), bernW μ ω ≤
      Real.exp (-2 * N * (μ - 1 / 2) ^ 2) := by
  set s : ℝ := 4 * (μ - 1 / 2) with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hμ0' : 0 ≤ μ := by linarith
  have hw_nn : ∀ ω : Fin N → Bool, 0 ≤ bernW μ ω := by
    intro ω
    unfold bernW
    exact Finset.prod_nonneg fun i _ => by
      split_ifs
      · exact hμ0'
      · linarith
  -- pointwise exponential factorisation
  have hfac : ∀ ω : Fin N → Bool,
      Real.exp (s * (N / 2 - wins ω)) =
        ∏ i, Real.exp (s * (1 / 2 - (if ω i then (1 : ℝ) else 0))) := by
    intro ω
    rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [wins, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 2
    ring
  have step1 : ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => 2 * wins ω ≤ N), bernW μ ω ≤
      ∑ ω : Fin N → Bool, bernW μ ω * Real.exp (s * (N / 2 - wins ω)) := by
    calc _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => 2 * wins ω ≤ N),
          bernW μ ω * Real.exp (s * (N / 2 - wins ω)) := by
          apply Finset.sum_le_sum
          intro ω hω
          have hω' := (Finset.mem_filter.mp hω).2
          have h1 : 1 ≤ Real.exp (s * (N / 2 - wins ω)) :=
            Real.one_le_exp (mul_nonneg hs0 (by linarith))
          nlinarith [hw_nn ω]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ω _ _ => mul_nonneg (hw_nn ω) (Real.exp_pos _).le)
  have step2 : ∑ ω : Fin N → Bool, bernW μ ω * Real.exp (s * (N / 2 - wins ω)) =
      (∑ b : Bool, (if b then μ else 1 - μ) *
        Real.exp (s * (1 / 2 - (if b then (1 : ℝ) else 0)))) ^ N := by
    have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset Bool))
      (fun _ (b : Bool) => (if b then μ else 1 - μ) *
        Real.exp (s * (1 / 2 - (if b then (1 : ℝ) else 0))))
    rw [Fintype.piFinset_univ] at h
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro ω _
    rw [hfac ω, bernW, ← Finset.prod_mul_distrib]
  have step3 : ∑ b : Bool, (if b then μ else 1 - μ) *
      Real.exp (s * (1 / 2 - (if b then (1 : ℝ) else 0))) ≤
        Real.exp (-s * (μ - 1 / 2) + s ^ 2 / 8) := by
    have h := bern_mgf hμ0' hμ1 s
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    linarith
  have hnn : 0 ≤ ∑ b : Bool, (if b then μ else 1 - μ) *
      Real.exp (s * (1 / 2 - (if b then (1 : ℝ) else 0))) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (by split_ifs <;> linarith) (Real.exp_pos _).le
  calc _ ≤ _ := step1
    _ = _ := step2
    _ ≤ (Real.exp (-s * (μ - 1 / 2) + s ^ 2 / 8)) ^ N := pow_le_pow_left₀ hnn step3 N
    _ = Real.exp (-2 * N * (μ - 1 / 2) ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; rw [hs]; ring

/-- **Hoeffding sufficient sample size for Bradley–Terry (sufficiency only).**
If the true win probability is `μ = btProb Δ` with `Δ > 0`, `δ ∈ (0, 1)` and the number of games
`N` satisfies `ln (1/δ) ≤ 2 N (btProb Δ - 1/2)^2`, then the probability that the observed win count
is at most `N/2` is at most `δ`. No lower bound on the necessary number of games is claimed. -/
theorem bt_hoeffding_sample_sufficient {Δ δ : ℝ} {N : ℕ} (hΔ : 0 < Δ) (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (hN : Real.log (1 / δ) ≤ 2 * N * (btProb Δ - 1 / 2) ^ 2) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => 2 * wins ω ≤ N), bernW (btProb Δ) ω ≤ δ := by
  have hm := bt_margin_le hΔ
  have hμ1 : btProb Δ ≤ 1 := by
    have := bt_transitivity_odds Δ 0 0
    simp only [sub_zero] at this
    exact this.2.1.le
  refine le_trans (bern_lower_tail (by linarith [hm.1]) hμ1 N) ?_
  calc Real.exp (-2 * N * (btProb Δ - 1 / 2) ^ 2) ≤ Real.exp (-Real.log (1 / δ)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity)]; simp

/-- The logistic margin forces the Hoeffding sufficient size to be at least `8 ln(1/δ)/Δ²`:
this is a property of the bound `ln(1/δ)/(2 m²)`, not a lower bound on the problem. -/
theorem hoeffding_size_ge {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    8 * Real.log (1 / δ) / Δ ^ 2 ≤ Real.log (1 / δ) / (2 * (btProb Δ - 1 / 2) ^ 2) := by
  have hm := bt_margin_le hΔ
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hsq : 2 * (btProb Δ - 1 / 2) ^ 2 ≤ Δ ^ 2 / 8 := by
    have h1 : (btProb Δ - 1 / 2) ^ 2 ≤ (Δ / 4) ^ 2 := pow_le_pow_left₀ hm.1.le hm.2 2
    linarith
  have h1 : Real.log (1 / δ) / (Δ ^ 2 / 8) ≤ Real.log (1 / δ) / (2 * (btProb Δ - 1 / 2) ^ 2) :=
    div_le_div_of_nonneg_left hlog (by have := hm.1; positivity) hsq
  have h2 : Real.log (1 / δ) / (Δ ^ 2 / 8) = 8 * Real.log (1 / δ) / Δ ^ 2 := by
    field_simp [ne_of_gt hΔ]
  linarith


/-- The Bradley–Terry negative log-likelihood `d ↦ ln (1 + exp (-d))` is strictly convex on `ℝ`
(from `ℓ'' = σ (1 - σ) > 0`, `bt_nll_strict_convex`, via Mathlib's second-derivative test). -/
theorem bt_nll_strictConvexOn :
    StrictConvexOn ℝ Set.univ (fun t : ℝ => Real.log (1 + Real.exp (-t))) := by
  have h1 : ∀ t : ℝ, deriv (fun t : ℝ => Real.log (1 + Real.exp (-t))) t = -(1 - btProb t) :=
    fun t => (bt_nll_strict_convex t).1.deriv
  have h2 : ∀ t : ℝ, deriv (deriv (fun t : ℝ => Real.log (1 + Real.exp (-t)))) t =
      btProb t * (1 - btProb t) := by
    intro t
    have : deriv (fun t : ℝ => Real.log (1 + Real.exp (-t))) = fun t => -(1 - btProb t) :=
      funext h1
    rw [this]
    exact (bt_nll_strict_convex t).2.1.deriv
  have hcont : Continuous (fun t : ℝ => Real.log (1 + Real.exp (-t))) :=
    continuous_iff_continuousAt.mpr fun t => (bt_nll_strict_convex t).1.continuousAt
  apply strictConvexOn_of_deriv2_pos convex_univ hcont.continuousOn
  intro t _
  rw [show deriv^[2] (fun t : ℝ => Real.log (1 + Real.exp (-t))) t = _ from h2 t]
  exact (bt_nll_strict_convex t).2.2.1

end Formal.Stats.BradleyTerry
