import Formal.Stats.ELONDReuse.ContinuumConv
import Formal.Stats.ELONDReuse.ContinuumAtomless
import Formal.Stats.ELONDReuse.ContinuumExceeds

/-!
# On an atomless probability space, the worst-case FDR equals `contValue`

`fdr_sup_eq_contValue`: for an atomless probability space, the FDR of every analyst is at most
`contValue (lvR α γ) K`, and for every `ε > 0` some analyst with measurable e-variables (`∫ e_u ≤ 1`
at null nodes) has FDR at least `contValue - ε`. So the supremum of the FDR over all analysts is
`contValue`. `arah_exceeds_K6_atomless` etc. combine the explicit analysts with the equal-mass
partition of an atomless space.
-/

namespace Formal.Stats.ELONDReuse.ContinuumCert

open Formal.Stats.ELONDReuse.Continuum MeasureTheory

theorem fdr_sup_eq_contValue {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hat : Atomless μ) (α : ℝ) (γ : ℕ → ℝ) (hα : 0 < α)
    (hγ : ∀ s, 0 < γ s) (K : ℕ) :
    (∀ (e : List Bool → Ω → ℝ) (nl : List Bool → Bool), (∀ u, Measurable (e u)) →
      (∀ u ω, 0 ≤ e u ω) → (∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) →
      ∫⁻ ω, ENNReal.ofReal (panelFdp α (fun u => γ (u.length + 1)) K (fun _ => true) nl e ω) ∂μ ≤
        ENNReal.ofReal (contValue (lvR α γ) K)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (e : List Bool → Ω → ℝ) (nl : List Bool → Bool),
      (∀ u, Measurable (e u)) ∧ (∀ u ω, 0 ≤ e u ω) ∧
      (∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) ∧
      ENNReal.ofReal (contValue (lvR α γ) K - ε) ≤
        ∫⁻ ω, ENNReal.ofReal (panelFdp α (fun u => γ (u.length + 1)) K (fun _ => true) nl e ω)
          ∂μ) := by
  have hlev : ∀ t r, 0 < lev α r (γ (t + 1)) := fun t r => by
    unfold lev; exact lt_min one_pos (by have := hγ (t + 1); positivity)
  refine ⟨fun e nl hm he hn => fdr_le_contValue μ α γ hα.le (fun s => (hγ s).le) K e nl hm he hn, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 ^ K : ℝ) / ε)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < (2 ^ K : ℝ) / ε := by positivity
    exact_mod_cast this.trans hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  set L := K.factorial with hL
  have hL0 : 0 < L := Nat.factorial_pos K
  have hLK : ∀ i, 1 ≤ i → i ≤ K → i ∣ L := fun i h1 h2 => Nat.dvd_factorial h1 h2
  have hlv : ∀ t r, 0 ≤ lvR α γ t r := fun t r => (hlev t r).le
  obtain ⟨_, hconv⟩ := floor_conv N L K hNpos hL0 hLK (lvR α γ) hlv
  obtain ⟨π, hπ, hpart⟩ := exists_partition hat hNpos
  obtain ⟨e, nl, hm, he, hn, heq⟩ := exists_analyst_of_partition μ N K L hNpos hL0 α γ
    (fun t r => ⌊lvR α γ t r * N⌋₊) (fun _ _ => N) hLK hlev
    (fun t r => Nat.floor_le (mul_nonneg (hlv t r) hNr.le)) π hπ hpart
  refine ⟨e, nl, hm, he, hn, ?_⟩
  rw [heq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (2 ^ K - 1 : ℝ) / N < ε := by
    rw [div_lt_iff₀ hNr]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  linarith

/-- On every atomless probability space, some analyst has FDR at least `9/160 > 1/20` for the arah gate
with `K = 6` queries (and nothing exceeds `contValue`). -/
theorem arah_exceeds_K6_atomless {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hat : Atomless μ) :
    ∃ (e : List Bool → Ω → ℝ) (nl : List Bool → Bool), (∀ u, Measurable (e u)) ∧
      (∀ u ω, 0 ≤ e u ω) ∧ (∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) ∧
      ENNReal.ofReal (9 / 160) ≤ ∫⁻ ω, ENNReal.ofReal (panelFdp (1 / 20)
        (fun u => arahGamma (u.length + 1)) 6 (fun _ => true) nl e ω) ∂μ := by
  obtain ⟨π, hπ, hpart⟩ := exists_partition hat (N := 1024) (by norm_num)
  exact arah_exceeds_K6 μ π hπ (by simpa using hpart)

theorem harm_exceeds_K6_atomless {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hat : Atomless μ) :
    ∃ (e : List Bool → Ω → ℝ) (nl : List Bool → Bool), (∀ u, Measurable (e u)) ∧
      (∀ u ω, 0 ≤ e u ω) ∧ (∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) ∧
      ENNReal.ofReal (2311 / 20480) ≤ ∫⁻ ω, ENNReal.ofReal (panelFdp (1 / 10)
        (fun u => harmGammaR (u.length + 1)) 6 (fun _ => true) nl e ω) ∂μ := by
  obtain ⟨π, hπ, hpart⟩ := exists_partition hat (N := 1024) (by norm_num)
  exact harm_exceeds_K6 μ π hπ (by simpa using hpart)

theorem harm5_exceeds_K6_atomless {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hat : Atomless μ) :
    ∃ (e : List Bool → Ω → ℝ) (nl : List Bool → Bool), (∀ u, Measurable (e u)) ∧
      (∀ u ω, 0 ≤ e u ω) ∧ (∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) ∧
      ENNReal.ofReal (277 / 5120) ≤ ∫⁻ ω, ENNReal.ofReal (panelFdp (1 / 20)
        (fun u => harmGammaR (u.length + 1)) 6 (fun _ => true) nl e ω) ∂μ := by
  obtain ⟨π, hπ, hpart⟩ := exists_partition hat (N := 1024) (by norm_num)
  exact harm5_exceeds_K6 μ π hπ (by simpa using hpart)

end Formal.Stats.ELONDReuse.ContinuumCert
