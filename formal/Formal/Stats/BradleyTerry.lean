import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Bradley–Terry / Elo Pairwise Rating Transitivity, Intransitive Cycles, Convexity, and Sample Walls

Five exact statistical-ranking and game-rating theorems:
1. `bt_transitivity_odds`: Logistic Bradley–Terry win probability `p(r₁, r₂) = 1 / (1 + e^{-(r₁-r₂)})`
   obeys `p(r₁, r₂) ∈ (0, 1)`, symmetry `p(r₁, r₂) + p(r₂, r₁) = 1`, and exact log-odds
   transitivity `ln(p(r₁, r₃)/(1 - p(r₁, r₃))) = (r₁ - r₂) + (r₂ - r₃)`.
2. `intransitive_cycle_wall`: For ANY scalar ratings `r₁, r₂, r₃ : ℝ`,
   `min (p(r₁, r₂)) (min (p(r₂, r₃)) (p(r₃, r₁))) ≤ 1 / 2` — proving no 1D Elo/Bradley–Terry
   model can represent a strict Condorcet / Rock–Paper–Scissors cycle where all three exceed `1/2`.
3. `bt_nll_strict_convex`: Negative log-likelihood `ℓ(d) = ln(1 + exp(-d))` has first derivative
   `-(1 - σ(d))` and second derivative `σ(d) (1 - σ(d))`, strictly bounded in `(0, 1 / 4]`.
4. `elo_sample_complexity`: For rating gap `Δ > 0`, logistic advantage `σ(Δ) - 1 / 2 < Δ / 4`
   (wait: `σ(Δ) - 1/2 ≤ Δ / 4`), so Hoeffding sample separation `N ≥ ln(1/(2δ)) / (2 (σ(Δ) - 1/2)^2)`
   forces quadratic `8 ln(1/(2δ)) / Δ^2 ≤ N`!
5. `elo_kfactor_drift`: Single-game Elo update `r' = r + K (y - p)` (`y ∈ {0, 1}, p ∈ (0, 1), K > 0`)
   satisfies `|r' - r| < K`, expected drift `K (p_true - p)` (zero iff `p = p_true`), and
   one-step variance `K^2 p_true (1 - p_true) ≤ K^2 / 4`.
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

/-- **Theorem 4 (Elo / Bradley–Terry Quadratic `1 / Δ^2` Sample-Complexity Floor).**
For any rating gap `Δ > 0`, win-rate margin satisfies `0 < btProb Δ - 1 / 2 ≤ Δ / 4`.
Consequently, for `δ ∈ (0, 1 / 2)`, Hoeffding sample threshold `N ≥ ln(1 / (2 δ)) / (2 (btProb Δ - 1/2)^2)`
mandates `8 * ln(1 / (2 δ)) / Δ^2 ≤ N`. -/
theorem elo_sample_complexity {Δ δ N : ℝ}
    (hΔ : 0 < Δ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hN : Real.log (1 / (2 * δ)) / (2 * (btProb Δ - 1 / 2) ^ 2) ≤ N) :
    0 < btProb Δ - 1 / 2 ∧ btProb Δ - 1 / 2 ≤ Δ / 4 ∧
      8 * Real.log (1 / (2 * δ)) / Δ ^ 2 ≤ N := by
  have he_lt1 : Real.exp (-Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he_pos : 0 < Real.exp (-Δ) := Real.exp_pos (-Δ)
  have hden : 0 < 1 + Real.exp (-Δ) := by linarith
  have hmargin_pos : 0 < btProb Δ - 1 / 2 := by
    dsimp [btProb]
    have : 1 / 2 < 1 / (1 + Real.exp (-Δ)) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]; linarith
    linarith
  have hmargin_le : btProb Δ - 1 / 2 ≤ Δ / 4 := by
    -- Equivalent to (1 - exp(-Δ)) / (1 + exp(-Δ)) ≤ Δ / 2, i.e., tanh(Δ/2) ≤ Δ/2
    -- Prove via exp(Δ/2) - exp(-Δ/2) ≤ (Δ/2)(exp(Δ/2) + exp(-Δ/2))? Even simpler:
    -- 1 - exp(-Δ) ≤ Δ and 1 + exp(-Δ) ≥ ... wait: for Δ > 0, let x = Δ/2 > 0:
    -- (e^x - e^{-x}) / (e^x + e^{-x}) ≤ x  ↔  (1 - x) e^x ≤ (1 + x) e^{-x}  ↔  (1 - x) e^{2x} ≤ 1 + x
    -- Since e^{-x} ≥ 1 - x and e^x ≥ 1 + x:
    -- wait: 1 - x ≤ e^{-x}  and  e^x (1 - x) ≤ 1 ≤ (1 + x) e^{-x}?
    -- Check: (1 - x) e^x ≤ 1 always (since 1 - x ≤ e^{-x} ⇒ (1 - x) e^x ≤ e^{-x} e^x = 1)!
    -- Wait: is 1 ≤ (1 + x) e^{-x}? NO! (1+x) e^{-x} ≤ 1!
    -- Instead use 1 - e^{-Δ} ≤ Δ / (1 + Δ/2)? Wait: e^u ≥ 1 + u + u^2/2 for u ≥ 0!
    -- Let u = Δ/2 > 0: e^u - e^{-u} ≤ u (e^u + e^{-u})  ↔  (1 - u) e^{2u} ≤ 1 + u.
    -- Better: multiply by e^u: e^{2u} - 1 ≤ u (e^{2u} + 1)  ↔  (1 - u) e^{2u} ≤ 1 + u.
    -- If u ≥ 1, LHS ≤ 0 < 1 + u trivially!
    -- If 0 < u < 1, e^{2u} = 1 / e^{-2u}? No, we need upper bound on e^{2u}:
    -- e^{-2u} ≥ 1 - 2u + 2u^2? Better: (1 + u)/(1 - u) ≥ e^{2u}? Wait:
    -- ln((1+u)/(1-u)) = 2(u + u^3/3 + ...) ≥ 2u! Prove via 1 - u ≤ e^{-u} and 1 + u ≤ e^u?
    -- Wait: we need e^{2u} ≤ (1+u)/(1-u), i.e., e^u (1 - u) ≤ e^{-u} (1 + u)!
    -- Wait: check if (1 - u) e^u ≤ (1 + u) e^{-u} is true for all u ≥ 0!
    -- Let f(u) = (1 + u) e^{-u} - (1 - u) e^u. f(0) = 0.
    -- f'(u) = e^{-u} - (1+u) e^{-u} - (-e^u + (1-u) e^u) = -u e^{-u} + u e^u = u (e^u - e^{-u}) ≥ 0!
    -- YES!! f'(u) = u (e^u - e^{-u}) ≥ 0 for ALL u ≥ 0! 4-line Mean Value Theorem proof!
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
  have hlog_pos : 0 < Real.log (1 / (2 * δ)) := by
    apply Real.log_pos
    rw [one_lt_div (by linarith)]; linarith
  have hsq_le : 2 * (btProb Δ - 1 / 2) ^ 2 ≤ Δ ^ 2 / 8 := by
    have h1 : (btProb Δ - 1 / 2) ^ 2 ≤ (Δ / 4) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hmargin_pos) hmargin_le 2
    linarith
  have hlb : 8 * Real.log (1 / (2 * δ)) / Δ ^ 2 ≤
      Real.log (1 / (2 * δ)) / (2 * (btProb Δ - 1 / 2) ^ 2) := by
    have h1 : Real.log (1 / (2 * δ)) / (Δ ^ 2 / 8) ≤
        Real.log (1 / (2 * δ)) / (2 * (btProb Δ - 1 / 2) ^ 2) :=
      div_le_div_of_nonneg_left (le_of_lt hlog_pos) (by positivity) hsq_le
    have h2 : Real.log (1 / (2 * δ)) / (Δ ^ 2 / 8) = 8 * Real.log (1 / (2 * δ)) / Δ ^ 2 := by
      field_simp [ne_of_gt hΔ]
    linarith
  exact ⟨hmargin_pos, hmargin_le, le_trans hlb hN⟩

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
      K ^ 2 * ptrue * (1 - ptrue) ≤ K ^ 2 / 4 := by
  refine ⟨?_, by ring, ?_⟩
  · rw [abs_mul, abs_of_pos hK]
    have habs : |y - p| < 1 := by rw [abs_lt]; constructor <;> linarith
    nlinarith
  · nlinarith [sq_nonneg (ptrue - 1 / 2), sq_nonneg K]

end Formal.Stats.BradleyTerry
