import Formal.Stats.ELONDReuse.ContinuumBellman
import Formal.Stats.ELONDReuse.ContinuumMeas
import Formal.Stats.ELONDReuse.Result3Cert
import Formal.Stats.ELONDReuse.ContinuumData

/-!
# Certified continuum bounds for plain e-LOND: `K = 5` below `α`, `K = 6` above `α`

For `N = 1024` atoms this module checks, by `decide +kernel`,

* an **upper bound** for the continuum value with `K = 5` queries: a packed value function `U`
  (rows `(t, r, v)` of `1025` fields of 24 bits) that satisfies the Bellman inequalities of the grid
  problem with the ceil caps `cn ≥ a N` dominates `GG` (`cert_sound`), and `Continuum.ceil_bound`
  turns `GG / (L N)` into a bound on `contValue`;
* a **lower bound** for `K = 6`: an explicit policy tree respecting caps `cl ≤ a N` achieves
  `pv / (L N)` (`Continuum.pol_lower`).

The levels are `a(t, r) = lev α r (γ (t+1))` with `α = 1/20`, `γ_s = 0.382793 / s^1.5` (`arah`) and
`α = 1/10`, `γ_s = 1/(s (s+1))` (`harm`). The data are untrusted (`ContinuumData`).
-/

namespace Formal.Stats.ELONDReuse.ContinuumCert

open Formal.Stats.ELONDReuse.Continuum Formal.Stats.ELONDReuse.ContinuumData Solved.Cert.Pack
open Formal.Stats.ELONDReuse.Result3Cert (W fld Valid validB validB_spec viol viol_zero allBelow
  allBelow_iff)

/-! ## The packed checker for `N = 1024` -/

def cOO : ℕ := repC W (2 ^ (W - 1)) 2050
def cR1 : ℕ := repC W 1 1025
def cS : ℕ := 2 ^ 22 * 2 ^ (W * 1025) * cR1
def cH1 : ℕ := repC W (2 ^ 23) 1025
def cH2 : ℕ := repC W (2 ^ 22) 1025

lemma cOO_eq : cOO = rep W (1025 + 1025) (2 ^ (W - 1)) := repC_eq _ _ _
lemma cR1_eq : cR1 = rep W 1025 1 := repC_eq _ _ _
lemma cS_eq : cS = 2 ^ 22 * 2 ^ (W * 1025) * cR1 := rfl
lemma cH1_eq : cH1 = rep W 1025 (2 ^ 23) := repC_eq _ _ _
lemma cH2_eq : cH2 = rep W 1025 (2 ^ 22) := repC_eq _ _ _

/-- The value function: the emitted rows for `t < K`, the terminal layer for `t = K`. -/
def Uf (L : ℕ) (dat : List (List (List ℕ))) (K t r v : ℕ) : ℕ :=
  if t < K then ((dat.getD t []).getD r []).getD v 0
  else (v * (L / max r 1)) * packL W (List.range 1025)

/-- Cap lookup in a table `[t][r]` (default `1024`). -/
def capLookup (tab : List (List ℕ)) (t r : ℕ) : ℕ := (tab.getD t []).getD r 1024

/-- The any-node cap `N`. -/
def capA (_t _r : ℕ) : ℕ := 1024

/-- The Bellman inequalities of the node `(t, r, v)`, `t < K`. -/
def stepB (cn : ℕ → ℕ → ℕ) (U : ℕ → ℕ → ℕ → ℕ) (t r v : ℕ) : Bool :=
  allBelow (fun k => decide (viol cOO cR1 cS (U (t + 1) r v) (U t r v)
      (fld (U (t + 1) (r + 1) (v + 1)) k) k = 0)) (min (cn t r) 1024 + 1) &&
  allBelow (fun k => decide (viol cOO cR1 cS (U (t + 1) r v) (U t r v)
      (fld (U (t + 1) (r + 1) v) k) k = 0)) (min (capA t r) 1024 + 1)

/-- The terminal row `c ↦ c · v · (L / max r 1)`. -/
def termB (U : ℕ → ℕ → ℕ) (L r v : ℕ) : Bool :=
  allBelow (fun c => decide (fld (U r v) c = c * (v * (L / max r 1)))) 1025

/-- Check of the whole witness. -/
def CertOK (cn : ℕ → ℕ → ℕ) (K L : ℕ) (dat : List (List (List ℕ))) : Bool :=
  allBelow (fun t => allBelow (fun r => allBelow (fun v =>
    validB 1025 cH1 cH2 (Uf L dat K t r v) &&
      (if t < K then stepB cn (Uf L dat K) t r v else termB (Uf L dat K t) L r v)) (r + 1)) (t + 1))
    (K + 1)

lemma cert_parts {cn : ℕ → ℕ → ℕ} {K L : ℕ} {dat : List (List (List ℕ))}
    (h : CertOK cn K L dat = true) :
    ∀ t r v, t ≤ K → r ≤ t → v ≤ r → Valid 1025 (Uf L dat K t r v) ∧
      (t < K → stepB cn (Uf L dat K) t r v = true) ∧
      (¬ t < K → termB (Uf L dat K t) L r v = true) := by
  intro t r v ht hr hv
  simp only [CertOK, allBelow_iff] at h
  have h1 := h t (by omega) r (by omega) v (by omega)
  simp only [Bool.and_eq_true] at h1
  obtain ⟨hv', hs⟩ := h1
  refine ⟨validB_spec cH1_eq cH2_eq hv', fun hlt => ?_, fun hlt => ?_⟩
  · rwa [if_pos hlt] at hs
  · rwa [if_neg hlt] at hs

/-- Soundness: a passing witness dominates the grid Bellman value, cell by cell. -/
theorem cert_sound {cn : ℕ → ℕ → ℕ} {K L : ℕ} {dat : List (List (List ℕ))}
    (h : CertOK cn K L dat = true) :
    ∀ m t, t + m = K → ∀ r v c, v ≤ r → r ≤ t → c ≤ 1024 →
      GG cn capA L m t r v c ≤ fld (Uf L dat K t r v) c := by
  intro m
  induction m with
  | zero =>
    intro t htm r v c hv hr hc
    have htK : t = K := by omega
    subst htK
    have hp := cert_parts h t r v le_rfl hr hv
    have ht := hp.2.2 (lt_irrefl t)
    simp only [termB, allBelow_iff] at ht
    have := ht c (by omega)
    simp only [decide_eq_true_eq] at this
    simp only [GG]
    omega
  | succ m ih =>
    intro t htm r v c hv hr hc
    have hp := cert_parts h t r v (by omega) hr hv
    have hsteps := hp.2.1 (by omega)
    have hF0 := (cert_parts h (t + 1) r v (by omega) (by omega) hv).1
    have hFn := (cert_parts h (t + 1) (r + 1) (v + 1) (by omega) (by omega) (by omega)).1
    have hFa := (cert_parts h (t + 1) (r + 1) v (by omega) (by omega) (by omega)).1
    simp only [stepB, Bool.and_eq_true, allBelow_iff, decide_eq_true_eq] at hsteps
    obtain ⟨hnull, hany⟩ := hsteps
    rw [GG]
    refine max_le ?_ ?_
    · refine Finset.sup_le fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hkc : k ≤ c := by omega
      have hkcap : k < min (cn t r) 1024 + 1 := by omega
      have h1 := ih (t + 1) (by omega) (r + 1) (v + 1) k (by omega) (by omega) (by omega)
      have h2 := ih (t + 1) (by omega) r v (c - k) hv (by omega) (by omega)
      have h3 := viol_zero cOO_eq cR1_eq cS_eq hF0 hp.1 (hFn.2 k (by omega)) (by omega)
        (hnull k hkcap) c hkc (by omega)
      omega
    · refine Finset.sup_le fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hkc : k ≤ c := by omega
      have hkcap : k < min (capA t r) 1024 + 1 := by simp only [capA]; omega
      have h1 := ih (t + 1) (by omega) (r + 1) v k (by omega) (by omega) (by omega)
      have h2 := ih (t + 1) (by omega) r v (c - k) hv (by omega) (by omega)
      have h3 := viol_zero cOO_eq cR1_eq cS_eq hF0 hp.1 (hFa.2 k (by omega)) (by omega)
        (hany k hkcap) c hkc (by omega)
      omega

/-- A passing witness bounds the continuum value from above. -/
theorem upper_of_cert (K L val : ℕ) (dat : List (List (List ℕ))) (hL : 0 < L)
    (hLK : ∀ i, 1 ≤ i → i ≤ K → i ∣ L) (lv : ℕ → ℕ → ℝ) (cn : ℕ → ℕ → ℕ)
    (hcn : ∀ t r, t < K → r ≤ t → lv t r * 1024 ≤ cn t r) (hc : CertOK cn K L dat = true)
    (htop : fld (Uf L dat K 0 0 0) 1024 = val) :
    contValue lv K ≤ (val : ℝ) / (L * 1024) := by
  have h1 := ceil_bound 1024 L K (by norm_num) hL hLK lv cn capA (by exact_mod_cast hcn)
    (fun _ _ => le_rfl)
  have h2 := cert_sound hc K 0 (by omega) 0 0 1024 le_rfl le_rfl le_rfl
  rw [htop] at h2
  refine h1.trans ?_
  have : (L : ℝ) * 1024 > 0 := by positivity
  exact div_le_div_of_nonneg_right (by exact_mod_cast h2) this.le

/-! ## The levels and the cap checks -/

/-- `γ_s = 0.382793 / s^1.5`. -/
noncomputable def arahGamma (s : ℕ) : ℝ := 382793 / 1000000 / ((s : ℝ) * Real.sqrt s)

/-- `γ_s = 1 / (s (s + 1))`. -/
noncomputable def harmGammaR (s : ℕ) : ℝ := 1 / ((s : ℝ) * ((s : ℝ) + 1))

/-- Levels of the query with `t` earlier queries and `r` commits. -/
noncomputable def lvArah (t r : ℕ) : ℝ := lev (1 / 20) r (arahGamma (t + 1))
noncomputable def lvHarm (t r : ℕ) : ℝ := lev (1 / 10) r (harmGammaR (t + 1))

lemma sqrt_cube (s : ℕ) : ((s : ℝ) * Real.sqrt s) ^ 2 = (s : ℝ) ^ 3 := by
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]; ring

lemma arah_core (s r : ℕ) (hs : 0 < s) :
    (1 / 20 : ℝ) * ((r : ℝ) + 1) * arahGamma s * 1024 =
      ((r + 1) * 382793 * 1024 : ℕ) / ((20000000 : ℝ) * ((s : ℝ) * Real.sqrt s)) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr hs'
  unfold arahGamma
  push_cast
  field_simp
  ring

lemma arah_cap_le (s r cn : ℕ) (hs : 0 < s)
    (h : ((r + 1) * 382793 * 1024) ^ 2 ≤ (cn * 20000000) ^ 2 * s ^ 3) :
    lev (1 / 20) r (arahGamma s) * 1024 ≤ cn := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hS : (0 : ℝ) < (s : ℝ) * Real.sqrt s := by positivity
  have hmin : lev (1 / 20) r (arahGamma s) * 1024 ≤
      (1 / 20 : ℝ) * ((r : ℝ) + 1) * arahGamma s * 1024 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine hmin.trans ?_
  rw [arah_core s r hs, div_le_iff₀ (by positivity)]
  have h' : (((r + 1) * 382793 * 1024 : ℕ) : ℝ) ^ 2 ≤
      ((cn : ℝ) * (20000000 * ((s : ℝ) * Real.sqrt s))) ^ 2 := by
    have : (((r + 1) * 382793 * 1024) ^ 2 : ℕ) ≤ ((cn * 20000000) ^ 2 * s ^ 3 : ℕ) := h
    have h2 : ((((r + 1) * 382793 * 1024) ^ 2 : ℕ) : ℝ) ≤ (((cn * 20000000) ^ 2 * s ^ 3 : ℕ) : ℝ) :=
      by exact_mod_cast this
    push_cast at h2 ⊢
    calc _ ≤ _ := h2
      _ = ((cn : ℝ) * (20000000 * ((s : ℝ) * Real.sqrt s))) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]; ring
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp h'
  nlinarith

lemma arah_cap_ge (s r cl : ℕ) (hs : 0 < s) (hN : cl ≤ 1024)
    (h : (cl * 20000000) ^ 2 * s ^ 3 ≤ ((r + 1) * 382793 * 1024) ^ 2) :
    (cl : ℝ) ≤ lev (1 / 20) r (arahGamma s) * 1024 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hS : (0 : ℝ) < (s : ℝ) * Real.sqrt s := by positivity
  unfold lev
  rw [min_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1024)]
  refine le_min (by simpa using (by exact_mod_cast hN : (cl : ℝ) ≤ 1024)) ?_
  rw [show (1 / 20 : ℝ) * ((r : ℝ) + 1) * arahGamma s * 1024 =
    (1 / 20 : ℝ) * ((r : ℝ) + 1) * arahGamma s * 1024 from rfl, arah_core s r hs,
    le_div_iff₀ (by positivity)]
  have h' : ((cl : ℝ) * (20000000 * ((s : ℝ) * Real.sqrt s))) ^ 2 ≤
      (((r + 1) * 382793 * 1024 : ℕ) : ℝ) ^ 2 := by
    have h2 : (((cl * 20000000) ^ 2 * s ^ 3 : ℕ) : ℝ) ≤ ((((r + 1) * 382793 * 1024) ^ 2 : ℕ) : ℝ) :=
      by exact_mod_cast h
    push_cast at h2 ⊢
    calc ((cl : ℝ) * (20000000 * ((s : ℝ) * Real.sqrt s))) ^ 2
        = ((cl : ℝ) * 20000000) ^ 2 * (s : ℝ) ^ 3 := by
          simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]; ring
      _ ≤ _ := h2
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp h'
  nlinarith

lemma harm_cap_le (s r cn : ℕ) (hs : 0 < s) (h : (r + 1) * 1024 ≤ cn * 10 * (s * (s + 1))) :
    lev (1 / 10) r (harmGammaR s) * 1024 ≤ cn := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hmin : lev (1 / 10) r (harmGammaR s) * 1024 ≤
      (1 / 10 : ℝ) * ((r : ℝ) + 1) * harmGammaR s * 1024 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine hmin.trans ?_
  unfold harmGammaR
  have h2 : ((r : ℝ) + 1) * 1024 ≤ cn * 10 * ((s : ℝ) * ((s : ℝ) + 1)) := by exact_mod_cast h
  have hp : (0 : ℝ) < (s : ℝ) * ((s : ℝ) + 1) := by positivity
  have : (1 / 10 : ℝ) * ((r : ℝ) + 1) * (1 / ((s : ℝ) * ((s : ℝ) + 1))) * 1024 =
      ((r : ℝ) + 1) * 1024 / (10 * ((s : ℝ) * ((s : ℝ) + 1))) := by field_simp
  rw [this, div_le_iff₀ (by positivity)]
  nlinarith

lemma harm_cap_ge (s r cl : ℕ) (hs : 0 < s) (hN : cl ≤ 1024)
    (h : cl * 10 * (s * (s + 1)) ≤ (r + 1) * 1024) :
    (cl : ℝ) ≤ lev (1 / 10) r (harmGammaR s) * 1024 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  unfold lev
  rw [min_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1024)]
  refine le_min (by simpa using (by exact_mod_cast hN : (cl : ℝ) ≤ 1024)) ?_
  unfold harmGammaR
  have h2 : (cl : ℝ) * 10 * ((s : ℝ) * ((s : ℝ) + 1)) ≤ ((r : ℝ) + 1) * 1024 := by
    exact_mod_cast h
  have hp : (0 : ℝ) < (s : ℝ) * ((s : ℝ) + 1) := by positivity
  have : (1 / 10 : ℝ) * ((r : ℝ) + 1) * (1 / ((s : ℝ) * ((s : ℝ) + 1))) * 1024 =
      ((r : ℝ) + 1) * 1024 / (10 * ((s : ℝ) * ((s : ℝ) + 1))) := by field_simp
  rw [this, le_div_iff₀ (by positivity)]
  nlinarith

/-- Boolean cap checks over the table `[t][r]`, `t < K`, `r ≤ t`. -/
def capsCheck (tab : List (List ℕ)) (K : ℕ) (p : ℕ → ℕ → ℕ → Bool) : Bool :=
  allBelow (fun t => allBelow (fun r => p (t + 1) r (capLookup tab t r)) (t + 1)) K

lemma capsCheck_spec {tab : List (List ℕ)} {K : ℕ} {p : ℕ → ℕ → ℕ → Bool}
    (h : capsCheck tab K p = true) : ∀ t r, t < K → r ≤ t → p (t + 1) r (capLookup tab t r) = true := by
  intro t r ht hr
  simp only [capsCheck, allBelow_iff] at h
  exact h t ht r (by omega)

def arahUp (s r cn : ℕ) : Bool := decide (((r + 1) * 382793 * 1024) ^ 2 ≤ (cn * 20000000) ^ 2 * s ^ 3)
def arahLow (s r cl : ℕ) : Bool :=
  decide (cl ≤ 1024) && decide ((cl * 20000000) ^ 2 * s ^ 3 ≤ ((r + 1) * 382793 * 1024) ^ 2)
def harmUp (s r cn : ℕ) : Bool := decide ((r + 1) * 1024 ≤ cn * 10 * (s * (s + 1)))
def harmLow (s r cl : ℕ) : Bool :=
  decide (cl ≤ 1024) && decide (cl * 10 * (s * (s + 1)) ≤ (r + 1) * 1024)

/-! ## The instances -/

-- The packed certificate checks (kernel).
set_option maxRecDepth 100000 in
lemma arah_cert : CertOK (capLookup arahCapsC) 5 60 arahDat5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma arah_top : fld (Uf 60 arahDat5 5 0 0 0) 1024 = 2754 := by decide +kernel

set_option maxRecDepth 100000 in
lemma arah_up_caps : capsCheck arahCapsC 5 arahUp = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma arah_low_caps : capsCheck arahCapsF 6 arahLow = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma arah_pol_ok : polOkG (capLookup arahCapsF) capA arahPol6 6 0 0 1024 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma arah_pv : pv 60 arahPol6 6 0 0 1024 = 3456 := by decide +kernel

set_option maxRecDepth 100000 in
lemma harm_cert : CertOK (capLookup harmCapsC) 5 60 harmDat5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma harm_top : fld (Uf 60 harmDat5 5 0 0 0) 1024 = 5810 := by decide +kernel

set_option maxRecDepth 100000 in
lemma harm_up_caps : capsCheck harmCapsC 5 harmUp = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma harm_low_caps : capsCheck harmCapsF 6 harmLow = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma harm_pol_ok : polOkG (capLookup harmCapsF) capA harmPol6 6 0 0 1024 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma harm_pv : pv 60 harmPol6 6 0 0 1024 = 6933 := by decide +kernel

lemma dvd60 : ∀ i, 1 ≤ i → i ≤ 6 → i ∣ 60 := by
  intro i h1 h2; interval_cases i <;> norm_num

/-! ## The theorems -/

/-- **Upper bound, arah levels, `K = 5`.** The continuum value of plain e-LOND with `α = 1/20`,
`γ_s = 0.382793 / s^1.5` and `5` queries is at most `459/10240 < 1/20`. -/
theorem arah_upper_K5 : contValue lvArah 5 ≤ 459 / 10240 := by
  have h := upper_of_cert 5 60 2754 arahDat5 (by norm_num) (fun i h1 h2 => dvd60 i h1 (by omega))
    lvArah (capLookup arahCapsC)
    (fun t r ht hr => by
      have hh := capsCheck_spec arah_up_caps t r ht hr
      simp only [arahUp, decide_eq_true_eq] at hh
      exact arah_cap_le (t + 1) r _ (by omega) hh) arah_cert arah_top
  norm_num at h
  exact h

/-- **Lower bound, arah levels, `K = 6`.** The continuum value with `6` queries is at least
`9/160 > 1/20`. -/
theorem arah_lower_K6 : 9 / 160 ≤ contValue lvArah 6 := by
  have h := pol_lower 1024 60 6 (by norm_num) (by norm_num) dvd60 lvArah (capLookup arahCapsF)
    capA (fun t r ht hr => by
      have hh := capsCheck_spec arah_low_caps t r ht hr
      simp only [arahLow, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact arah_cap_ge (t + 1) r _ (by omega) hh.1 hh.2) arahPol6 arah_pol_ok
  rw [arah_pv] at h
  norm_num at h
  exact h

/-- **Upper bound, harmonic levels, `K = 5`.** With `α = 1/10`, `γ_s = 1/(s(s+1))`: at most
`581/6144 < 1/10`. -/
theorem harm_upper_K5 : contValue lvHarm 5 ≤ 581 / 6144 := by
  have h := upper_of_cert 5 60 5810 harmDat5 (by norm_num) (fun i h1 h2 => dvd60 i h1 (by omega))
    lvHarm (capLookup harmCapsC)
    (fun t r ht hr => by
      have hh := capsCheck_spec harm_up_caps t r ht hr
      simp only [harmUp, decide_eq_true_eq] at hh
      exact harm_cap_le (t + 1) r _ (by omega) hh) harm_cert harm_top
  norm_num at h
  exact h

/-- **Lower bound, harmonic levels, `K = 6`.** At least `2311/20480 > 1/10`. -/
theorem harm_lower_K6 : 2311 / 20480 ≤ contValue lvHarm 6 := by
  have h := pol_lower 1024 60 6 (by norm_num) (by norm_num) dvd60 lvHarm (capLookup harmCapsF)
    capA (fun t r ht hr => by
      have hh := capsCheck_spec harm_low_caps t r ht hr
      simp only [harmLow, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact harm_cap_ge (t + 1) r _ (by omega) hh.1 hh.2) harmPol6 harm_pol_ok
  rw [harm_pv] at h
  norm_num at h
  exact h

/-- **Threshold `K* = 5` for the arah gate.** For every number `K` of queries, the continuum worst
case FDR of plain e-LOND with `α = 1/20`, `γ_s = 0.382793 / s^1.5` is below `α` if `K ≤ 5` and above
`α` if `K ≥ 6`. -/
theorem arah_threshold :
    (∀ K, K ≤ 5 → contValue lvArah K < 1 / 20) ∧ (∀ K, 6 ≤ K → 1 / 20 < contValue lvArah K) := by
  refine ⟨fun K hK => ?_, fun K hK => ?_⟩
  · have := (contValue_mono lvArah hK).trans arah_upper_K5
    linarith
  · have := (contValue_mono lvArah hK)
    have := arah_lower_K6
    linarith

/-- **Threshold `K* = 5` for `α = 1/10`, `γ_s = 1/(s(s+1))`.** -/
theorem harm_threshold :
    (∀ K, K ≤ 5 → contValue lvHarm K < 1 / 10) ∧ (∀ K, 6 ≤ K → 1 / 10 < contValue lvHarm K) := by
  refine ⟨fun K hK => ?_, fun K hK => ?_⟩
  · have := (contValue_mono lvHarm hK).trans harm_upper_K5
    linarith
  · have := (contValue_mono lvHarm hK)
    have := harm_lower_K6
    linarith

set_option maxRecDepth 100000 in
/-- The checker rejects a lowered top value (the top field of row `(0, 0, 0)` decreased by
`2^(24·1024)`). -/
lemma arah_cert_rejects_lowered_top :
    CertOK (capLookup arahCapsC) 5 60
      ([[[((arahDat5.getD 0 []).getD 0 []).getD 0 0 - 2 ^ (24 * 1024)]]] ++ arahDat5.tail) =
      false := by decide +kernel

/-! ## The FDR of every analyst on every probability space -/

/-- **Arah gate, `K ≤ 5` queries.** On every probability space, for every adaptive analyst with
measurable nonnegative e-variables that have `∫ e_u ≤ 1` at null nodes, the FDR of plain e-LOND with
`α = 1/20`, `γ_s = 0.382793 / s^1.5` and at most `5` queries is at most `459/10240 < 1/20`. -/
theorem arah_fdr_le {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (K : ℕ) (hK : K ≤ 5)
    (e : List Bool → Ω → ℝ) (nl : List Bool → Bool) (hmeas : ∀ u, Measurable (e u))
    (he : ∀ u ω, 0 ≤ e u ω)
    (hnl : ∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (panelFdp (1 / 20) (fun u => arahGamma (u.length + 1)) K
        (fun _ => true) nl e ω) ∂μ ≤ ENNReal.ofReal (459 / 10240) := by
  have hγ : ∀ s, 0 ≤ arahGamma s := fun s => by unfold arahGamma; positivity
  refine (fdr_le_contValue μ (1 / 20) arahGamma (by norm_num) hγ K e nl hmeas he hnl).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact (contValue_mono lvArah hK).trans arah_upper_K5

/-- Same for `α = 1/10`, `γ_s = 1/(s(s+1))`: at most `581/6144 < 1/10`. -/
theorem harm_fdr_le {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (K : ℕ) (hK : K ≤ 5)
    (e : List Bool → Ω → ℝ) (nl : List Bool → Bool) (hmeas : ∀ u, Measurable (e u))
    (he : ∀ u ω, 0 ≤ e u ω)
    (hnl : ∀ u, nl u = true → ∫⁻ ω, ENNReal.ofReal (e u ω) ∂μ ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (panelFdp (1 / 10) (fun u => harmGammaR (u.length + 1)) K
        (fun _ => true) nl e ω) ∂μ ≤ ENNReal.ofReal (581 / 6144) := by
  have hγ : ∀ s, 0 ≤ harmGammaR s := fun s => by unfold harmGammaR; positivity
  refine (fdr_le_contValue μ (1 / 10) harmGammaR (by norm_num) hγ K e nl hmeas he hnl).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact (contValue_mono lvHarm hK).trans harm_upper_K5

end Formal.Stats.ELONDReuse.ContinuumCert
