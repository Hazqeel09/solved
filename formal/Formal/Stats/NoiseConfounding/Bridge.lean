import Mathlib

/-!
# Bridge: i.i.d. pairs versus design-then-noise (companion to `Formal.Stats.NoiseConfounding`)

For a law `P = P_X ⊗ κ` on `𝒳 × ℝ` (`κ` a Markov kernel, e.g. `P.condKernel`), the law of `n`
i.i.d. pairs, reorganised as (design, labels), is the design law `P_X^n` followed by the product
kernel `x ↦ ⨂_i κ(x_i)`:
`(P^n).map (z ↦ ((z_i.1)_i, (z_i.2)_i)) = P_X^n ⊗ η`, `η x = ⨂_i κ(x_i)`.

The product kernel is built from the representation of `κ` by a jointly measurable map of a
uniform variable (`Kernel.exists_measurable_map_eq_unitInterval`), so that its measurability is
automatic.
-/

open MeasureTheory ProbabilityTheory

namespace Formal.Stats.NoiseConfounding

/-- Splitting a sample of pairs into (design, labels). -/
def splitSample {𝒳 : Type*} {n : ℕ} (z : Fin n → 𝒳 × ℝ) : (Fin n → 𝒳) × (Fin n → ℝ) :=
  (fun i => (z i).1, fun i => (z i).2)

theorem measurable_splitSample {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ} :
    Measurable (splitSample (𝒳 := 𝒳) (n := n)) :=
  (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
    (measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i))

/-- **Bridge.** The law of `n` i.i.d. pairs from `P_X ⊗ κ` is, after splitting into design and
labels, the design law `P_X^n` followed by the product kernel `η x = ⨂_i κ(x_i)`. -/
theorem iid_bridge {𝒳 : Type*} [MeasurableSpace 𝒳] (PX : Measure 𝒳) [IsProbabilityMeasure PX]
    (κ : Kernel 𝒳 ℝ) [IsMarkovKernel κ] (n : ℕ) :
    ∃ η : Kernel (Fin n → 𝒳) (Fin n → ℝ), IsMarkovKernel η ∧
      (∀ x, η x = Measure.pi fun i => κ (x i)) ∧
      (Measure.pi fun _ : Fin n => PX ⊗ₘ κ).map splitSample =
        (Measure.pi fun _ : Fin n => PX) ⊗ₘ η := by
  obtain ⟨f, hf, hfκ⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  have hfa : ∀ a, Measurable (f a) := fun a => hf.of_uncurry_left
  set g : 𝒳 × unitInterval → 𝒳 × ℝ := fun p => (p.1, f p.1 p.2) with hg
  have hgm : Measurable g := measurable_fst.prodMk hf
  have hP : PX ⊗ₘ κ = (PX.prod volume).map g := by
    ext S hS
    rw [Measure.compProd_apply hS, Measure.map_apply hgm hS, Measure.prod_apply (hgm hS)]
    refine lintegral_congr fun a => ?_
    have : Prod.mk a ⁻¹' (g ⁻¹' S) = f a ⁻¹' (Prod.mk a ⁻¹' S) := rfl
    rw [this, ← hfκ a, Measure.map_apply (hfa a) (measurable_prodMk_left hS)]
  set Φ : (Fin n → 𝒳) × (Fin n → unitInterval) → (Fin n → ℝ) := fun q i => f (q.1 i) (q.2 i) with hΦ
  have hΦm : Measurable Φ := measurable_pi_iff.2 fun i =>
    hf.comp (f := fun q : (Fin n → 𝒳) × (Fin n → unitInterval) => (q.1 i, q.2 i))
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  let η : Kernel (Fin n → 𝒳) (Fin n → ℝ) :=
    ((Kernel.deterministic (id : (Fin n → 𝒳) → (Fin n → 𝒳)) measurable_id) ×ₖ
      (Kernel.const (Fin n → 𝒳) (Measure.pi fun _ : Fin n => (volume : Measure unitInterval)))).map Φ
  have hη1 : ∀ x, η x = (Measure.pi fun _ : Fin n => (volume : Measure unitInterval)).map (fun u => Φ (x, u)) := by
    intro x
    simp only [η]
    rw [Kernel.map_apply _ hΦm, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hΦm measurable_prodMk_left]
    rfl
  have hη2 : ∀ x, η x = Measure.pi fun i => κ (x i) := by
    intro x
    rw [hη1 x]
    have := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure unitInterval))
      (f := fun i (u : unitInterval) => f (x i) u) (fun i => (hfa (x i)).aemeasurable)
    rw [show (fun u : Fin n → unitInterval => Φ (x, u)) = fun u i => f (x i) (u i) from rfl, this]
    congr 1; funext i; exact hfκ (x i)
  haveI : IsMarkovKernel η := ⟨fun x => by rw [hη2 x]; infer_instance⟩
  refine ⟨η, this, hη2, ?_⟩
  -- the left side
  have hpi : (Measure.pi fun _ : Fin n => PX ⊗ₘ κ) =
      (Measure.pi fun _ : Fin n => PX.prod (volume : Measure unitInterval)).map (fun w i => g (w i)) := by
    rw [hP]
    exact (Measure.pi_map_pi (μ := fun _ : Fin n => PX.prod (volume : Measure unitInterval))
      (f := fun _ => g) (fun _ => hgm.aemeasurable)).symm
  have hΞ := (measurePreserving_arrowProdEquivProdArrow 𝒳 unitInterval (Fin n)
    (fun _ => PX) (fun _ => (volume : Measure unitInterval)))
  have hcomp : splitSample ∘ (fun (w : Fin n → 𝒳 × unitInterval) i => g (w i)) =
      (fun q : (Fin n → 𝒳) × (Fin n → unitInterval) => (q.1, Φ q)) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow 𝒳 unitInterval (Fin n)) := rfl
  have hmeasG : Measurable (fun (w : Fin n → 𝒳 × unitInterval) i => g (w i)) :=
    measurable_pi_iff.2 fun i => hgm.comp (measurable_pi_apply i)
  have hL : (Measure.pi fun _ : Fin n => PX ⊗ₘ κ).map splitSample =
      ((Measure.pi fun _ : Fin n => PX).prod (Measure.pi fun _ : Fin n => (volume : Measure unitInterval))).map
        (fun q => (q.1, Φ q)) := by
    rw [hpi, Measure.map_map measurable_splitSample hmeasG, hcomp,
      ← Measure.map_map (measurable_fst.prodMk hΦm) (MeasurableEquiv.measurable _), hΞ.map_eq]
  rw [hL]
  ext S hS
  have hq : Measurable (fun q : (Fin n → 𝒳) × (Fin n → unitInterval) => (q.1, Φ q)) :=
    measurable_fst.prodMk hΦm
  rw [Measure.map_apply hq hS, Measure.prod_apply (hq hS), Measure.compProd_apply hS]
  refine lintegral_congr fun x => ?_
  have hm : Measurable (fun u : Fin n → unitInterval => Φ (x, u)) := hΦm.comp measurable_prodMk_left
  rw [hη1 x, Measure.map_apply hm (measurable_prodMk_left hS)]
  rfl

end Formal.Stats.NoiseConfounding
