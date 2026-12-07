import Formal.Stats.ELONDReuse.ContinuumAnalyst
import Formal.Stats.ELONDReuse.ContinuumHarm5

/-!
# For `K ≥ 6` an actual analyst exceeds `α`

On every probability space that has a measurable map `π : Ω → Fin 1024` with fibres of mass `1/1024`
(every atomless space has one by Sierpiński's theorem, not formalized here), there are measurable
nonnegative e-variables with `∫ e_u ≤ 1` at null nodes and a null-flag function whose plain e-LOND
FDR with `K = 6` queries is at least the certified lower bound (`9/160 > 1/20` for the arah gate,
`2311/20480 > 1/10`, `277/5120 > 1/20` for the harmonic settings). The analyst is the explicit grid
policy of `ContinuumData` realized by `exists_analyst_of_partition`.
-/

namespace Formal.Stats.ELONDReuse.ContinuumCert

open Formal.Stats.ELONDReuse.Continuum Formal.Stats.ELONDReuse.ContinuumData MeasureTheory

/-- Cap lookup restricted to the reachable nodes (`0` elsewhere). -/
def capLookup0 (tab : List (List ℕ)) (t r : ℕ) : ℕ :=
  if t < 6 ∧ r ≤ t then capLookup tab t r else 0

theorem exceeds_generic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (α : ℝ) (γ : ℕ → ℝ)
    (hlev : ∀ t r, 0 < lev α r (γ (t + 1))) (tab : List (List ℕ))
    (hcap : ∀ t r, t < 6 → r ≤ t → (capLookup tab t r : ℝ) ≤ lev α r (γ (t + 1)) * 1024)
    (pol : Pol) (hok : polOkG (capLookup0 tab) capA pol 6 0 0 1024 = true) (val : ℕ)
    (hpv : pv 60 pol 6 0 0 1024 = val)
    (π : Ω → Fin 1024) (hπ : Measurable π) (hpart : ∀ i, μ (π ⁻¹' {i}) = ((1024 : ℕ) : ENNReal)⁻¹) :
    ∃ (e : List Bool → Ω → ℝ) (nl : List Bool → Bool), (∀ u, Measurable (e u)) ∧
      (∀ u ω, 0 ≤ e u ω) ∧ (∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) ∧
      ENNReal.ofReal ((val : ℝ) / (60 * 1024)) ≤
        ∫⁻ ω, ENNReal.ofReal (panelFdp α (fun u => γ (u.length + 1)) 6 (fun _ => true) nl e ω)
          ∂μ := by
  have hcn : ∀ t r, (capLookup0 tab t r : ℝ) ≤ lev α r (γ (t + 1)) * ((1024 : ℕ) : ℝ) := by
    intro t r
    by_cases h : t < 6 ∧ r ≤ t
    · simp only [capLookup0, if_pos h]
      have := hcap t r h.1 h.2
      push_cast
      exact this
    · simp only [capLookup0, if_neg h]
      have := hlev t r
      push_cast
      positivity
  obtain ⟨e, nl, hm, he, hn, heq⟩ := exists_analyst_of_partition μ 1024 6 60 (by norm_num)
    (by norm_num) α γ (capLookup0 tab) capA (fun i h1 h2 => dvd60 i h1 h2) hlev hcn π hπ hpart
  refine ⟨e, nl, hm, he, hn, ?_⟩
  rw [heq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := pv_le_GG (capLookup0 tab) capA 60 6 pol 0 0 0 1024 hok
  rw [hpv] at h1
  have h2 : (val : ℝ) ≤ (GG (capLookup0 tab) capA 60 6 0 0 0 1024 : ℝ) := by exact_mod_cast h1
  have : (0 : ℝ) < 60 * ((1024 : ℕ) : ℝ) := by norm_num
  push_cast at this ⊢
  exact div_le_div_of_nonneg_right h2 this.le

lemma arahGamma_pos (s : ℕ) (hs : 0 < s) : 0 < arahGamma s := by
  unfold arahGamma
  have : (0 : ℝ) < s := by exact_mod_cast hs
  positivity

lemma lev_pos {α g : ℝ} (hα : 0 < α) (hg : 0 < g) (r : ℕ) : 0 < lev α r g := by
  unfold lev; exact lt_min one_pos (by positivity)

set_option maxRecDepth 100000 in
lemma arah_pol_ok0 : polOkG (capLookup0 arahCapsF) capA arahPol6 6 0 0 1024 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma harm_pol_ok0 : polOkG (capLookup0 harmCapsF) capA harmPol6 6 0 0 1024 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma harm5_pol_ok0 : polOkG (capLookup0 harm5CapsF) capA harm5Pol6 6 0 0 1024 = true := by
  decide +kernel

/-- **`arah_exceeds_K6`.** `α = 1/20`, `γ_s = 0.382793/s^1.5`, `K = 6`: on every probability space
with an equal-mass partition into `1024` cells there is an analyst with valid e-variables whose plain
e-LOND FDR is at least `9/160 > 1/20`. -/
theorem arah_exceeds_K6 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (π : Ω → Fin 1024) (hπ : Measurable π)
    (hpart : ∀ i, μ (π ⁻¹' {i}) = ((1024 : ℕ) : ENNReal)⁻¹) :
    ∃ (e : List Bool → Ω → ℝ) (nl : List Bool → Bool), (∀ u, Measurable (e u)) ∧
      (∀ u ω, 0 ≤ e u ω) ∧ (∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) ∧
      ENNReal.ofReal (9 / 160) ≤ ∫⁻ ω, ENNReal.ofReal (panelFdp (1 / 20)
        (fun u => arahGamma (u.length + 1)) 6 (fun _ => true) nl e ω) ∂μ := by
  have h := exceeds_generic μ (1 / 20) arahGamma
    (fun t r => lev_pos (by norm_num) (arahGamma_pos _ (by omega)) r) arahCapsF
    (fun t r ht hr => by
      have hh := capsCheck_spec arah_low_caps t r ht hr
      simp only [arahLow, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact arah_cap_ge (t + 1) r _ (by omega) hh.1 hh.2) arahPol6 arah_pol_ok0 3456 arah_pv
    π hπ hpart
  obtain ⟨e, nl, a, b, c, d⟩ := h
  refine ⟨e, nl, a, b, c, ?_⟩
  convert d using 2
  norm_num

/-- Harmonic `γ_s = 1/(s(s+1))`, `α = 1/10`, `K = 6`: some analyst has FDR `≥ 2311/20480 > 1/10`. -/
theorem harm_exceeds_K6 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (π : Ω → Fin 1024) (hπ : Measurable π)
    (hpart : ∀ i, μ (π ⁻¹' {i}) = ((1024 : ℕ) : ENNReal)⁻¹) :
    ∃ (e : List Bool → Ω → ℝ) (nl : List Bool → Bool), (∀ u, Measurable (e u)) ∧
      (∀ u ω, 0 ≤ e u ω) ∧ (∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) ∧
      ENNReal.ofReal (2311 / 20480) ≤ ∫⁻ ω, ENNReal.ofReal (panelFdp (1 / 10)
        (fun u => harmGammaR (u.length + 1)) 6 (fun _ => true) nl e ω) ∂μ := by
  have hg : ∀ s : ℕ, 0 < s → 0 < harmGammaR s := fun s hs => by
    unfold harmGammaR
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  have h := exceeds_generic μ (1 / 10) harmGammaR
    (fun t r => lev_pos (by norm_num) (hg _ (by omega)) r) harmCapsF
    (fun t r ht hr => by
      have hh := capsCheck_spec harm_low_caps t r ht hr
      simp only [harmLow, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact harm_cap_ge (t + 1) r _ (by omega) hh.1 hh.2) harmPol6 harm_pol_ok0 6933 harm_pv
    π hπ hpart
  obtain ⟨e, nl, a, b, c, d⟩ := h
  refine ⟨e, nl, a, b, c, ?_⟩
  convert d using 2
  norm_num

/-- Harmonic `γ_s = 1/(s(s+1))`, `α = 1/20`, `K = 6`: some analyst has FDR `≥ 277/5120 > 1/20`. -/
theorem harm5_exceeds_K6 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (π : Ω → Fin 1024) (hπ : Measurable π)
    (hpart : ∀ i, μ (π ⁻¹' {i}) = ((1024 : ℕ) : ENNReal)⁻¹) :
    ∃ (e : List Bool → Ω → ℝ) (nl : List Bool → Bool), (∀ u, Measurable (e u)) ∧
      (∀ u ω, 0 ≤ e u ω) ∧ (∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) ∧
      ENNReal.ofReal (277 / 5120) ≤ ∫⁻ ω, ENNReal.ofReal (panelFdp (1 / 20)
        (fun u => harmGammaR (u.length + 1)) 6 (fun _ => true) nl e ω) ∂μ := by
  have hg : ∀ s : ℕ, 0 < s → 0 < harmGammaR s := fun s hs => by
    unfold harmGammaR
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  have h := exceeds_generic μ (1 / 20) harmGammaR
    (fun t r => lev_pos (by norm_num) (hg _ (by omega)) r) harm5CapsF
    (fun t r ht hr => by
      have hh := capsCheck_spec harm5_low_caps t r ht hr
      simp only [harm5Low, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact harm5_cap_ge (t + 1) r _ (by omega) hh.1 hh.2) harm5Pol6 harm5_pol_ok0 3324 harm5_pv
    π hπ hpart
  obtain ⟨e, nl, a, b, c, d⟩ := h
  refine ⟨e, nl, a, b, c, ?_⟩
  convert d using 2
  norm_num

end Formal.Stats.ELONDReuse.ContinuumCert
