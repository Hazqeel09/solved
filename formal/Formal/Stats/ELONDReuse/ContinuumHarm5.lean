import Formal.Stats.ELONDReuse.ContinuumCert

/-!
# Third setting: `α = 1/20`, `γ_s = 1/(s(s+1))`, threshold `K* = 5`

Same certificates as `ContinuumCert` (`N = 1024`) for the harmonic spending sequence at `α = 1/20`.
-/

namespace Formal.Stats.ELONDReuse.ContinuumCert

open Formal.Stats.ELONDReuse.Continuum Formal.Stats.ELONDReuse.ContinuumData Solved.Cert.Pack
open Formal.Stats.ELONDReuse.Result3Cert (W fld Valid validB validB_spec viol viol_zero allBelow
  allBelow_iff)

noncomputable def lvHarm5 (t r : ℕ) : ℝ := lev (1 / 20) r (harmGammaR (t + 1))

lemma harm5_cap_le (s r cn : ℕ) (hs : 0 < s) (h : (r + 1) * 1024 ≤ cn * 20 * (s * (s + 1))) :
    lev (1 / 20) r (harmGammaR s) * 1024 ≤ cn := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hmin : lev (1 / 20) r (harmGammaR s) * 1024 ≤
      (1 / 20 : ℝ) * ((r : ℝ) + 1) * harmGammaR s * 1024 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine hmin.trans ?_
  unfold harmGammaR
  have h2 : ((r : ℝ) + 1) * 1024 ≤ cn * 20 * ((s : ℝ) * ((s : ℝ) + 1)) := by exact_mod_cast h
  have hp : (0 : ℝ) < (s : ℝ) * ((s : ℝ) + 1) := by positivity
  have : (1 / 20 : ℝ) * ((r : ℝ) + 1) * (1 / ((s : ℝ) * ((s : ℝ) + 1))) * 1024 =
      ((r : ℝ) + 1) * 1024 / (20 * ((s : ℝ) * ((s : ℝ) + 1))) := by field_simp
  rw [this, div_le_iff₀ (by positivity)]
  nlinarith

lemma harm5_cap_ge (s r cl : ℕ) (hs : 0 < s) (hN : cl ≤ 1024)
    (h : cl * 20 * (s * (s + 1)) ≤ (r + 1) * 1024) :
    (cl : ℝ) ≤ lev (1 / 20) r (harmGammaR s) * 1024 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  unfold lev
  rw [min_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1024)]
  refine le_min (by simpa using (by exact_mod_cast hN : (cl : ℝ) ≤ 1024)) ?_
  unfold harmGammaR
  have h2 : (cl : ℝ) * 20 * ((s : ℝ) * ((s : ℝ) + 1)) ≤ ((r : ℝ) + 1) * 1024 := by
    exact_mod_cast h
  have hp : (0 : ℝ) < (s : ℝ) * ((s : ℝ) + 1) := by positivity
  have : (1 / 20 : ℝ) * ((r : ℝ) + 1) * (1 / ((s : ℝ) * ((s : ℝ) + 1))) * 1024 =
      ((r : ℝ) + 1) * 1024 / (20 * ((s : ℝ) * ((s : ℝ) + 1))) := by field_simp
  rw [this, le_div_iff₀ (by positivity)]
  nlinarith

def harm5Up (s r cn : ℕ) : Bool := decide ((r + 1) * 1024 ≤ cn * 20 * (s * (s + 1)))
def harm5Low (s r cl : ℕ) : Bool :=
  decide (cl ≤ 1024) && decide (cl * 20 * (s * (s + 1)) ≤ (r + 1) * 1024)

set_option maxRecDepth 100000 in
lemma harm5_cert : CertOK (capLookup harm5CapsC) 5 60 harm5Dat5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma harm5_top : fld (Uf 60 harm5Dat5 5 0 0 0) 1024 = 3007 := by decide +kernel

set_option maxRecDepth 100000 in
lemma harm5_up_caps : capsCheck harm5CapsC 5 harm5Up = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma harm5_low_caps : capsCheck harm5CapsF 6 harm5Low = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma harm5_pol_ok : polOkG (capLookup harm5CapsF) capA harm5Pol6 6 0 0 1024 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma harm5_pv : pv 60 harm5Pol6 6 0 0 1024 = 3324 := by decide +kernel

/-- **Upper bound, harmonic levels, `K = 5`.** With `α = 1/20`, `γ_s = 1/(s(s+1))`: at most
`581/6144 < 1/20`. -/
theorem harm5_upper_K5 : contValue lvHarm5 5 ≤ 3007 / 61440 := by
  have h := upper_of_cert 5 60 3007 harm5Dat5 (by norm_num) (fun i h1 h2 => dvd60 i h1 (by omega))
    lvHarm5 (capLookup harm5CapsC)
    (fun t r ht hr => by
      have hh := capsCheck_spec harm5_up_caps t r ht hr
      simp only [harm5Up, decide_eq_true_eq] at hh
      exact harm5_cap_le (t + 1) r _ (by omega) hh) harm5_cert harm5_top
  norm_num at h
  exact h

/-- **Lower bound, harmonic levels, `K = 6`.** At least `2311/20480 > 1/20`. -/
theorem harm5_lower_K6 : 277 / 5120 ≤ contValue lvHarm5 6 := by
  have h := pol_lower 1024 60 6 (by norm_num) (by norm_num) dvd60 lvHarm5 (capLookup harm5CapsF)
    capA (fun t r ht hr => by
      have hh := capsCheck_spec harm5_low_caps t r ht hr
      simp only [harm5Low, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact harm5_cap_ge (t + 1) r _ (by omega) hh.1 hh.2) harm5Pol6 harm5_pol_ok
  rw [harm5_pv] at h
  norm_num at h
  exact h

/-- **Threshold `K* = 5` for `α = 1/20`, `γ_s = 1/(s(s+1))`.** -/
theorem harm5_threshold :
    (∀ K, K ≤ 5 → contValue lvHarm5 K < 1 / 20) ∧ (∀ K, 6 ≤ K → 1 / 20 < contValue lvHarm5 K) := by
  refine ⟨fun K hK => ?_, fun K hK => ?_⟩
  · have := (contValue_mono lvHarm5 hK).trans harm5_upper_K5
    linarith
  · have := (contValue_mono lvHarm5 hK)
    have := harm5_lower_K6
    linarith


end Formal.Stats.ELONDReuse.ContinuumCert
