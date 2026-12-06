import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Mass-Action Reaction Networks: Pseudo-Helmholtz Lyapunov Function and Equilibrium Uniqueness

Setting (formalized in the section "Mass-action networks"): `n` species, `m` complexes with
integer composition `Y a i : ℕ` (copies of species `i` in complex `a`), nonnegative rate constants
`k a b` for the reaction complex `a` → complex `b`. Mass-action kinetics is
`ċ_i = ∑_{a,b} k a b · c^{Y a} · (Y b i - Y a i)` with `c^{Y a} = ∏_j c_j^{Y a j}`.

Results:
1. `pseudo_helmholtz_nonneg`: `G(c, c*) = ∑_i (c_i ln(c_i/c*_i) - c_i + c*_i) ≥ 0`, `= 0 ↔ c = c*`.
2. `detailed_balance_dissip`: `(J⁺ - J⁻) ln(J⁺/J⁻) ≥ 0` with equality iff `J⁺ = J⁻` (scalar fact).
3. `complex_balanced_flux_inequality`: the algebraic inequality
   `∑_{a,b} J_ab e^{ψ_a} (ψ_b - ψ_a) ≤ 0` for complex-balanced fluxes `J ≥ 0`.
4. `mass_action_lyapunov_rate_nonpos`, `pseudo_helmholtz_hasDerivAt`, `horn_jackson_lyapunov`:
   along every positive `C¹` solution of the mass-action ODE of a network with a positive
   complex-balanced steady state `c*`, `dG/dt = ∑_i ln(c_i/c*_i) ċ_i ≤ 0` and `G` is
   non-increasing on `[0, ∞)` (Horn–Jackson 1972 / Feinberg 1972 Lyapunov function).
5. `stoichiometric_invar`, `mass_action_conserved`: linear conservation laws.
6. `complex_balanced_equilibrium_unique`: if `c*` is a positive complex-balanced steady state,
   any positive steady state in the same stoichiometric compatibility class equals `c*`
   (Horn–Jackson 1972; Feinberg 1972). `log_pairing_nonneg_eq_zero_iff` is the scalar lemma used.
Existence of the steady state and global convergence (LaSalle / global attractor) are NOT
formalized.
-/

namespace Formal.Biophysics.CRNLyapunov

open scoped BigOperators

/-- **Theorem 1 (Pseudo-Helmholtz Free Energy Nonnegativity and Rigidity).**
For positive concentration vectors `c, cStar : Fin n → ℝ`,
`G(c, cStar) = ∑ i, (c i * log(c i / cStar i) - c i + cStar i) ≥ 0`,
with `G(c, cStar) = 0 ↔ c = cStar`. -/
theorem pseudo_helmholtz_nonneg {n : ℕ} (c cStar : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (hcS : ∀ i, 0 < cStar i) :
    let G : ℝ := ∑ i : Fin n, (c i * Real.log (c i / cStar i) - c i + cStar i)
    0 ≤ G ∧ (G = 0 ↔ c = cStar) := by
  intro G
  have hterm_nn : ∀ i : Fin n, 0 ≤ c i * Real.log (c i / cStar i) - c i + cStar i := by
    intro i
    have hlog : Real.log (cStar i / c i) ≤ cStar i / c i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hcS i) (hc i))
    have hinv : Real.log (cStar i / c i) = -Real.log (c i / cStar i) := by
      rw [← Real.log_inv, inv_div]
    have hmul : c i * (-Real.log (c i / cStar i)) ≤ c i * (cStar i / c i - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (hc i))
    have heq : c i * (cStar i / c i - 1) = cStar i - c i := by
      field_simp [ne_of_gt (hc i)]
    linarith
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun i _ => hterm_nn i
  refine ⟨hG_nn, ⟨?_, ?_⟩⟩
  · intro hG0
    funext i
    have hzero : c i * Real.log (c i / cStar i) - c i + cStar i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp hG0 i (Finset.mem_univ i)
    by_contra hne
    have hne1 : cStar i / c i ≠ 1 := by
      intro h1
      have : cStar i = c i := (div_eq_one_iff_eq (ne_of_gt (hc i))).mp h1
      exact hne this.symm
    have hlt : Real.log (cStar i / c i) < cStar i / c i - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos (hcS i) (hc i)) hne1
    have hinv : Real.log (cStar i / c i) = -Real.log (c i / cStar i) := by
      rw [← Real.log_inv, inv_div]
    have hmul : c i * (-Real.log (c i / cStar i)) < c i * (cStar i / c i - 1) :=
      mul_lt_mul_of_pos_left (by linarith) (hc i)
    have heq : c i * (cStar i / c i - 1) = cStar i - c i := by
      field_simp [ne_of_gt (hc i)]
    linarith
  · rintro rfl
    dsimp [G]
    apply Finset.sum_eq_zero
    intro i _
    rw [div_self (ne_of_gt (hc i)), Real.log_one]
    ring

/-- **Theorem 2 (Detailed-Balance Elementary Entropy Production Nonnegativity).**
For any positive forward and reverse reaction fluxes `Jp, Jm > 0`,
`0 ≤ (Jp - Jm) * log(Jp / Jm)`, with equality iff `Jp = Jm`. -/
theorem detailed_balance_dissip {Jp Jm : ℝ} (hJp : 0 < Jp) (hJm : 0 < Jm) :
    0 ≤ (Jp - Jm) * Real.log (Jp / Jm) ∧
      ((Jp - Jm) * Real.log (Jp / Jm) = 0 ↔ Jp = Jm) := by
  rcases lt_trichotomy Jp Jm with hlt | rfl | hgt
  · have hlog : Real.log (Jp / Jm) < 0 := Real.log_neg (div_pos hJp hJm) ((div_lt_one hJm).mpr hlt)
    have hpos : 0 < (Jp - Jm) * Real.log (Jp / Jm) := mul_pos_of_neg_of_neg (by linarith) hlog
    exact ⟨le_of_lt hpos, ⟨fun h => absurd h (ne_of_gt hpos), fun h => absurd h (ne_of_lt hlt)⟩⟩
  · simp
  · have hlog : 0 < Real.log (Jp / Jm) := Real.log_pos ((one_lt_div hJm).mpr hgt)
    have hpos : 0 < (Jp - Jm) * Real.log (Jp / Jm) := mul_pos (by linarith) hlog
    exact ⟨le_of_lt hpos, ⟨fun h => absurd h (ne_of_gt hpos), fun h => absurd h (ne_of_gt hgt)⟩⟩

/-- **Theorem 3 (Complex-balanced flux inequality; algebraic core of the Horn–Jackson Lyapunov argument).**
Let `J : Fin m → Fin m → ℝ` be nonnegative equilibrium complex-to-complex fluxes satisfying the
complex-balance condition `∀ a, ∑ b, J a b = ∑ b, J b a`. Then for EVERY complex log-potential
vector `ψ : Fin m → ℝ` (in particular `ψ a = ∑ i, Y a i * log(c i / cStar i)`),
the exact Lyapunov time derivative obeys `∑ a, ∑ b, J a b * exp(ψ a) * (ψ b - ψ a) ≤ 0`. -/
theorem complex_balanced_flux_inequality {m : ℕ} (J : Fin m → Fin m → ℝ)
    (hJ_nn : ∀ a b, 0 ≤ J a b) (hCB : ∀ a, ∑ b : Fin m, J a b = ∑ b : Fin m, J b a)
    (ψ : Fin m → ℝ) :
    ∑ a : Fin m, ∑ b : Fin m, J a b * Real.exp (ψ a) * (ψ b - ψ a) ≤ 0 := by
  have hpt : ∀ a b : Fin m,
      J a b * Real.exp (ψ a) * (ψ b - ψ a) ≤ J a b * (Real.exp (ψ b) - Real.exp (ψ a)) := by
    intro a b
    have hexp : ψ b - ψ a ≤ Real.exp (ψ b - ψ a) - 1 := by
      linarith [Real.add_one_le_exp (ψ b - ψ a)]
    have hmul1 : Real.exp (ψ a) * (ψ b - ψ a) ≤ Real.exp (ψ a) * (Real.exp (ψ b - ψ a) - 1) :=
      mul_le_mul_of_nonneg_left hexp (le_of_lt (Real.exp_pos (ψ a)))
    have hsimp : Real.exp (ψ a) * (Real.exp (ψ b - ψ a) - 1) = Real.exp (ψ b) - Real.exp (ψ a) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    have hmul2 := mul_le_mul_of_nonneg_left (by linarith : Real.exp (ψ a) * (ψ b - ψ a) ≤
        Real.exp (ψ b) - Real.exp (ψ a)) (hJ_nn a b)
    linarith
  have hsum : ∑ a : Fin m, ∑ b : Fin m, J a b * Real.exp (ψ a) * (ψ b - ψ a) ≤
      ∑ a : Fin m, ∑ b : Fin m, J a b * (Real.exp (ψ b) - Real.exp (ψ a)) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
  have hzero : ∑ a : Fin m, ∑ b : Fin m, J a b * (Real.exp (ψ b) - Real.exp (ψ a)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ a : Fin m, ∑ b : Fin m, J a b * Real.exp (ψ b) =
        ∑ b : Fin m, (∑ a : Fin m, J a b) * Real.exp (ψ b) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    have h2 : ∑ a : Fin m, ∑ b : Fin m, J a b * Real.exp (ψ a) =
        ∑ a : Fin m, (∑ b : Fin m, J a b) * Real.exp (ψ a) :=
      Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
    rw [h1, h2]
    have h3 : ∑ b : Fin m, (∑ a : Fin m, J a b) * Real.exp (ψ b) =
        ∑ b : Fin m, (∑ a : Fin m, J b a) * Real.exp (ψ b) :=
      Finset.sum_congr rfl fun b _ => by rw [← hCB b]
    rw [h3, sub_self]
  linarith

/-- **Theorem 4 (Stoichiometric Compatibility Class Conservation Law).**
If `ℓ : Fin n → ℝ` lies in the left kernel of the stoichiometric matrix `S : Fin n → Fin r → ℝ`
(`∀ j, ∑ i, ℓ i * S i j = 0`), then for every reaction velocity vector `v : Fin r → ℝ`,
`∑ i, ℓ i * (∑ j, S i j * v j) = 0`. -/
theorem stoichiometric_invar {n r : ℕ} (S : Fin n → Fin r → ℝ) (ℓ : Fin n → ℝ)
    (hker : ∀ j : Fin r, ∑ i : Fin n, ℓ i * S i j = 0) (v : Fin r → ℝ) :
    ∑ i : Fin n, ℓ i * (∑ j : Fin r, S i j * v j) = 0 := by
  calc ∑ i : Fin n, ℓ i * (∑ j : Fin r, S i j * v j)
      = ∑ i : Fin n, ∑ j : Fin r, (ℓ i * S i j) * v j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin r, ∑ i : Fin n, (ℓ i * S i j) * v j := Finset.sum_comm
    _ = ∑ j : Fin r, (∑ i : Fin n, ℓ i * S i j) * v j :=
      Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin r, 0 * v j := Finset.sum_congr rfl fun j _ => by rw [hker j]
    _ = 0 := by simp

/-- **Theorem 5 (Scalar monotonicity of log; ingredient of equilibrium uniqueness).**
For any two positive concentration vectors `c₁, c₂ : Fin n → ℝ`,
`0 ≤ ∑ i, (log(c₁ i) - log(c₂ i)) * (c₁ i - c₂ i)`, with equality iff `c₁ = c₂`.
Consequently, if `c₁ - c₂` and `log c₁ - log c₂` are orthogonal (as for two complex-balanced
equilibria in the same stoichiometric compatibility class), then `c₁ = c₂`. -/
theorem log_pairing_nonneg_eq_zero_iff {n : ℕ} (c₁ c₂ : Fin n → ℝ)
    (hc₁ : ∀ i, 0 < c₁ i) (hc₂ : ∀ i, 0 < c₂ i) :
    0 ≤ ∑ i : Fin n, (Real.log (c₁ i) - Real.log (c₂ i)) * (c₁ i - c₂ i) ∧
      ((∑ i : Fin n, (Real.log (c₁ i) - Real.log (c₂ i)) * (c₁ i - c₂ i)) = 0 ↔ c₁ = c₂) := by
  have hterm : ∀ i : Fin n,
      0 ≤ (Real.log (c₁ i) - Real.log (c₂ i)) * (c₁ i - c₂ i) ∧
      ((Real.log (c₁ i) - Real.log (c₂ i)) * (c₁ i - c₂ i) = 0 ↔ c₁ i = c₂ i) := by
    intro i
    have hlog : Real.log (c₁ i) - Real.log (c₂ i) = Real.log (c₁ i / c₂ i) :=
      (Real.log_div (ne_of_gt (hc₁ i)) (ne_of_gt (hc₂ i))).symm
    rw [hlog, mul_comm]
    exact detailed_balance_dissip (hc₁ i) (hc₂ i)
  refine ⟨Finset.sum_nonneg fun i _ => (hterm i).1, ⟨?_, ?_⟩⟩
  · intro hsum0
    funext i
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (hterm j).1).mp hsum0 i (Finset.mem_univ i)
    exact (hterm i).2.mp hi0
  · rintro rfl
    simp


/-! ## Mass-action networks -/

section MassAction

variable {n m : ℕ}

/-- Mass-action monomial `c^{Y a} = ∏_j c_j ^ (Y a j)` of complex `a`. -/
noncomputable def monomial (Y : Fin m → Fin n → ℕ) (c : Fin n → ℝ) (a : Fin m) : ℝ :=
  ∏ j, c j ^ Y a j

/-- Mass-action vector field `ċ_i = ∑_{a,b} k a b · c^{Y a} · (Y b i - Y a i)`, where `k a b ≥ 0`
is the rate constant of the reaction `a → b`. -/
noncomputable def massActionField (Y : Fin m → Fin n → ℕ) (k : Fin m → Fin m → ℝ)
    (c : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ a, ∑ b, k a b * monomial Y c a * ((Y b i : ℝ) - (Y a i : ℝ))

/-- `cs` is a complex-balanced steady state: at every complex, total outflow equals total inflow
(`J a b = k a b · cs^{Y a}` is the flux of the reaction `a → b`). The complexes `Y a` are assumed
pairwise distinct (duplicates would be merged first), since balance is imposed per index `a`. -/
def IsComplexBalanced (Y : Fin m → Fin n → ℕ) (k : Fin m → Fin m → ℝ) (cs : Fin n → ℝ) : Prop :=
  ∀ a, ∑ b, k a b * monomial Y cs a = ∑ b, k b a * monomial Y cs b

/-- Complex log-potential `ψ a = ∑_i Y a i · (ln c_i - ln c*_i)`. -/
noncomputable def logPotential (Y : Fin m → Fin n → ℕ) (c cs : Fin n → ℝ) (a : Fin m) : ℝ :=
  ∑ j, (Y a j : ℝ) * (Real.log (c j) - Real.log (cs j))

lemma monomial_eq_mul_exp (Y : Fin m → Fin n → ℕ) (c cs : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (hcs : ∀ i, 0 < cs i) (a : Fin m) :
    monomial Y c a = monomial Y cs a * Real.exp (logPotential Y c cs a) := by
  unfold monomial logPotential
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log (hc j), Real.exp_log (hcs j), div_pow]
  have : cs j ^ Y a j ≠ 0 := pow_ne_zero _ (hcs j).ne'
  field_simp

lemma monomial_pos (Y : Fin m → Fin n → ℕ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (a : Fin m) :
    0 < monomial Y c a :=
  Finset.prod_pos fun j _ => pow_pos (hc j) _

/-- Pairing of the vector field with a vector `μ`: `∑_i μ_i ċ_i = ∑_{a,b} k_ab c^{Y a} ⟨μ, Y b - Y a⟩`. -/
lemma pairing_field (Y : Fin m → Fin n → ℕ) (k : Fin m → Fin m → ℝ) (c μ : Fin n → ℝ) :
    ∑ i, μ i * massActionField Y k c i =
      ∑ a, ∑ b, k a b * monomial Y c a * ∑ i, μ i * ((Y b i : ℝ) - (Y a i : ℝ)) := by
  unfold massActionField
  have h1 : ∀ i, μ i * ∑ a, ∑ b, k a b * monomial Y c a * ((Y b i : ℝ) - (Y a i : ℝ)) =
      ∑ a, ∑ b, μ i * (k a b * monomial Y c a * ((Y b i : ℝ) - (Y a i : ℝ))) := by
    intro i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma log_diff_pairing (Y : Fin m → Fin n → ℕ) (c cs : Fin n → ℝ) (a b : Fin m) :
    ∑ i, (Real.log (c i) - Real.log (cs i)) * ((Y b i : ℝ) - (Y a i : ℝ)) =
      logPotential Y c cs b - logPotential Y c cs a := by
  unfold logPotential
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- With `μ = ln c - ln c*`, the pairing is the weighted flux sum
`∑_{a,b} J_ab e^{ψ_a} (ψ_b - ψ_a)` with `J_ab = k_ab (c*)^{Y a}`. -/
lemma pairing_eq_flux (Y : Fin m → Fin n → ℕ) (k : Fin m → Fin m → ℝ) (c cs : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (hcs : ∀ i, 0 < cs i) :
    ∑ i, (Real.log (c i) - Real.log (cs i)) * massActionField Y k c i =
      ∑ a, ∑ b, (k a b * monomial Y cs a) * Real.exp (logPotential Y c cs a) *
        (logPotential Y c cs b - logPotential Y c cs a) := by
  rw [pairing_field]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [log_diff_pairing, monomial_eq_mul_exp Y c cs hc hcs a]
  ring

lemma balanced_exp_sum_zero {m : ℕ} (J : Fin m → Fin m → ℝ)
    (hCB : ∀ a, ∑ b : Fin m, J a b = ∑ b : Fin m, J b a) (ψ : Fin m → ℝ) :
    ∑ a : Fin m, ∑ b : Fin m, J a b * (Real.exp (ψ b) - Real.exp (ψ a)) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ a : Fin m, ∑ b : Fin m, J a b * Real.exp (ψ b) =
      ∑ b : Fin m, (∑ a : Fin m, J a b) * Real.exp (ψ b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
  have h2 : ∑ a : Fin m, ∑ b : Fin m, J a b * Real.exp (ψ a) =
      ∑ a : Fin m, (∑ b : Fin m, J a b) * Real.exp (ψ a) :=
    Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
  rw [h1, h2]
  have h3 : ∑ b : Fin m, (∑ a : Fin m, J a b) * Real.exp (ψ b) =
      ∑ b : Fin m, (∑ a : Fin m, J b a) * Real.exp (ψ b) :=
    Finset.sum_congr rfl fun b _ => by rw [← hCB b]
  rw [h3, sub_self]

/-- **Lyapunov rate is nonpositive.** If `cs > 0` is a complex-balanced steady state and `k ≥ 0`,
then for every positive concentration vector `c`,
`∑_i (ln c_i - ln c*_i) · ċ_i ≤ 0`, where `ċ` is the mass-action vector field at `c`. -/
theorem mass_action_lyapunov_rate_nonpos (Y : Fin m → Fin n → ℕ) (k : Fin m → Fin m → ℝ)
    (hk : ∀ a b, 0 ≤ k a b) (cs c : Fin n → ℝ) (hcs : ∀ i, 0 < cs i) (hc : ∀ i, 0 < c i)
    (hCB : IsComplexBalanced Y k cs) :
    ∑ i, (Real.log (c i) - Real.log (cs i)) * massActionField Y k c i ≤ 0 := by
  rw [pairing_eq_flux Y k c cs hc hcs]
  exact complex_balanced_flux_inequality (fun a b => k a b * monomial Y cs a)
    (fun a b => mul_nonneg (hk a b) (monomial_pos Y cs hcs a).le) hCB (logPotential Y c cs)

/-- **Chain rule for the pseudo-Helmholtz function along a trajectory.** If each coordinate
`c i` has derivative `massActionField Y k (c · t) i` at `t` and all `c i t > 0`, then
`t ↦ G(c(t), c*) = ∑_i (c_i ln(c_i/c*_i) - c_i + c*_i)` has derivative
`∑_i ln(c_i(t)/c*_i) · ċ_i(t)` at `t`. -/
theorem pseudo_helmholtz_hasDerivAt (Y : Fin m → Fin n → ℕ) (k : Fin m → Fin m → ℝ)
    (cs : Fin n → ℝ) (hcs : ∀ i, 0 < cs i) (c : Fin n → ℝ → ℝ) (t : ℝ)
    (hc : ∀ i, 0 < c i t)
    (hder : ∀ i, HasDerivAt (c i) (massActionField Y k (fun j => c j t) i) t) :
    HasDerivAt (fun s => ∑ i, (c i s * Real.log (c i s / cs i) - c i s + cs i))
      (∑ i, Real.log (c i t / cs i) * massActionField Y k (fun j => c j t) i) t := by
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  have h1 := (hder i).div_const (cs i)
  have h2 := h1.log (ne_of_gt (div_pos (hc i) (hcs i)))
  have h3 := (((hder i).mul h2).sub (hder i)).add_const (cs i)
  convert h3 using 1
  have hci : c i t ≠ 0 := (hc i).ne'
  have hcsi : cs i ≠ 0 := (hcs i).ne'
  field_simp
  ring

/-- **Horn–Jackson / Feinberg Lyapunov theorem for mass-action systems.** Let `k ≥ 0`, let
`cs > 0` be a complex-balanced steady state, and let `c : Fin n → ℝ → ℝ` be positive on
`[0, ∞)` and solve the mass-action ODE `ċ = massActionField Y k c` there. Then
`G(t) = ∑_i (c_i ln(c_i/c*_i) - c_i + c*_i)` has `G'(t) = ∑_i ln(c_i/c*_i) ċ_i ≤ 0` for all
`t ≥ 0`, and `G` is non-increasing on `[0, ∞)`. -/
theorem horn_jackson_lyapunov (Y : Fin m → Fin n → ℕ) (k : Fin m → Fin m → ℝ)
    (hk : ∀ a b, 0 ≤ k a b) (cs : Fin n → ℝ) (hcs : ∀ i, 0 < cs i)
    (hCB : IsComplexBalanced Y k cs) (c : Fin n → ℝ → ℝ)
    (hc : ∀ i t, 0 ≤ t → 0 < c i t)
    (hder : ∀ i t, 0 ≤ t → HasDerivAt (c i) (massActionField Y k (fun j => c j t) i) t) :
    (∀ t, 0 ≤ t → HasDerivAt (fun s => ∑ i, (c i s * Real.log (c i s / cs i) - c i s + cs i))
        (∑ i, Real.log (c i t / cs i) * massActionField Y k (fun j => c j t) i) t ∧
      ∑ i, Real.log (c i t / cs i) * massActionField Y k (fun j => c j t) i ≤ 0) ∧
    AntitoneOn (fun s => ∑ i, (c i s * Real.log (c i s / cs i) - c i s + cs i)) (Set.Ici 0) := by
  have hD : ∀ t, 0 ≤ t → HasDerivAt (fun s => ∑ i, (c i s * Real.log (c i s / cs i) - c i s + cs i))
      (∑ i, Real.log (c i t / cs i) * massActionField Y k (fun j => c j t) i) t := fun t ht =>
    pseudo_helmholtz_hasDerivAt Y k cs hcs c t (fun i => hc i t ht) (fun i => hder i t ht)
  have hnp : ∀ t, 0 ≤ t →
      ∑ i, Real.log (c i t / cs i) * massActionField Y k (fun j => c j t) i ≤ 0 := by
    intro t ht
    have h := mass_action_lyapunov_rate_nonpos Y k hk cs (fun j => c j t) hcs
      (fun i => hc i t ht) hCB
    calc ∑ i, Real.log (c i t / cs i) * massActionField Y k (fun j => c j t) i
        = ∑ i, (Real.log (c i t) - Real.log (cs i)) * massActionField Y k (fun j => c j t) i :=
          Finset.sum_congr rfl fun i _ => by
            rw [Real.log_div (hc i t ht).ne' (hcs i).ne']
      _ ≤ 0 := h
  refine ⟨fun t ht => ⟨hD t ht, hnp t ht⟩, ?_⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
  · exact fun t ht => (hD t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hD t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hD t (le_of_lt ht)).deriv]
    exact hnp t (le_of_lt ht)

/-- **Linear conservation laws of mass-action systems.** If `ℓ` is orthogonal to every reaction
vector `Y b - Y a` of a reaction with `k a b ≠ 0`, then `∑_i ℓ_i c_i(t)` is constant on `[0, ∞)`
along every solution of the mass-action ODE. -/
theorem mass_action_conserved (Y : Fin m → Fin n → ℕ) (k : Fin m → Fin m → ℝ)
    (ℓ : Fin n → ℝ)
    (hℓ : ∀ a b, k a b ≠ 0 → ∑ i, ℓ i * ((Y b i : ℝ) - (Y a i : ℝ)) = 0)
    (c : Fin n → ℝ → ℝ)
    (hder : ∀ i t, 0 ≤ t → HasDerivAt (c i) (massActionField Y k (fun j => c j t) i) t) :
    ∀ t, 0 ≤ t → ∑ i, ℓ i * c i t = ∑ i, ℓ i * c i 0 := by
  intro T hT
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun s => ∑ i, ℓ i * c i s) 0 t := by
    intro t ht
    have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
      (A := fun i s => ℓ i * c i s) (A' := fun i => ℓ i * massActionField Y k (fun j => c j t) i)
      (x := t) (fun i _ => (hder i t ht).const_mul (ℓ i))
    have hz : ∑ i, ℓ i * massActionField Y k (fun j => c j t) i = 0 := by
      rw [pairing_field]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hab : k a b = 0
      · simp [hab]
      · rw [hℓ a b hab, mul_zero]
    rw [hz] at h
    exact h
  have := constant_of_has_deriv_right_zero
    (f := fun s => ∑ i, ℓ i * c i s) (a := 0) (b := T)
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht.1).hasDerivWithinAt) T ⟨hT, le_refl _⟩
  exact this

/-- **Uniqueness of the positive complex-balanced steady state per stoichiometric
compatibility class** (Horn–Jackson 1972; Feinberg 1972). Let `k ≥ 0` and let `cs > 0` be a
complex-balanced steady state. If `c2 > 0` is any steady state (`massActionField Y k c2 = 0`)
with `c2 - cs` in the stoichiometric subspace, i.e. `c2 i - cs i = ∑_{a,b} z a b (Y b i - Y a i)`
with `z a b = 0` whenever `k a b = 0`, then `c2 = cs`. -/
theorem complex_balanced_equilibrium_unique (Y : Fin m → Fin n → ℕ) (k : Fin m → Fin m → ℝ)
    (hk : ∀ a b, 0 ≤ k a b) (cs c2 : Fin n → ℝ) (hcs : ∀ i, 0 < cs i) (hc2 : ∀ i, 0 < c2 i)
    (hCB : IsComplexBalanced Y k cs) (hss : ∀ i, massActionField Y k c2 i = 0)
    (z : Fin m → Fin m → ℝ) (hz : ∀ a b, k a b = 0 → z a b = 0)
    (hdiff : ∀ i, c2 i - cs i = ∑ a, ∑ b, z a b * ((Y b i : ℝ) - (Y a i : ℝ))) :
    c2 = cs := by
  set ψ := logPotential Y c2 cs with hψ
  set J : Fin m → Fin m → ℝ := fun a b => k a b * monomial Y cs a with hJ
  have hJnn : ∀ a b, 0 ≤ J a b := fun a b => mul_nonneg (hk a b) (monomial_pos Y cs hcs a).le
  have hflux : ∑ a, ∑ b, J a b * Real.exp (ψ a) * (ψ b - ψ a) = 0 := by
    have := pairing_eq_flux Y k c2 cs hc2 hcs
    rw [← hψ] at this
    have h0 : ∑ i, (Real.log (c2 i) - Real.log (cs i)) * massActionField Y k c2 i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hss i, mul_zero]
    rw [h0] at this
    exact this.symm
  have hbal := balanced_exp_sum_zero J hCB ψ
  -- slack terms
  have hslack_nn : ∀ a b, 0 ≤ J a b * (Real.exp (ψ b) - Real.exp (ψ a) -
      Real.exp (ψ a) * (ψ b - ψ a)) := by
    intro a b
    refine mul_nonneg (hJnn a b) ?_
    have hx : ψ b - ψ a + 1 ≤ Real.exp (ψ b - ψ a) := by linarith [Real.add_one_le_exp (ψ b - ψ a)]
    have h1 : Real.exp (ψ a) * (ψ b - ψ a + 1) ≤ Real.exp (ψ a) * Real.exp (ψ b - ψ a) :=
      mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
    rw [← Real.exp_add] at h1
    have h2 : ψ a + (ψ b - ψ a) = ψ b := by ring
    rw [h2] at h1
    linarith
  have hslack_sum : ∑ a, ∑ b, J a b * (Real.exp (ψ b) - Real.exp (ψ a) -
      Real.exp (ψ a) * (ψ b - ψ a)) = 0 := by
    have : ∀ a b, J a b * (Real.exp (ψ b) - Real.exp (ψ a) - Real.exp (ψ a) * (ψ b - ψ a)) =
        J a b * (Real.exp (ψ b) - Real.exp (ψ a)) - J a b * Real.exp (ψ a) * (ψ b - ψ a) :=
      fun a b => by ring
    simp_rw [this, Finset.sum_sub_distrib]
    rw [hbal, hflux]; ring
  have hslack0 : ∀ a b, J a b * (Real.exp (ψ b) - Real.exp (ψ a) -
      Real.exp (ψ a) * (ψ b - ψ a)) = 0 := by
    intro a b
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg fun b _ => hslack_nn a b)).mp hslack_sum a (Finset.mem_univ a)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hslack_nn a b)).mp hrow b
      (Finset.mem_univ b)
  -- ψ constant along every reaction with positive rate
  have hψeq : ∀ a b, k a b ≠ 0 → ψ b = ψ a := by
    intro a b hab
    have hkpos : 0 < k a b := lt_of_le_of_ne (hk a b) (Ne.symm hab)
    have hJpos : 0 < J a b := mul_pos hkpos (monomial_pos Y cs hcs a)
    have hs := hslack0 a b
    have hs' : Real.exp (ψ b) - Real.exp (ψ a) - Real.exp (ψ a) * (ψ b - ψ a) = 0 :=
      (mul_eq_zero.mp hs).resolve_left hJpos.ne'
    by_contra hne
    have hx : ψ b - ψ a ≠ 0 := sub_ne_zero.mpr hne
    have hlt := Real.add_one_lt_exp hx
    have h1 : Real.exp (ψ a) * (ψ b - ψ a + 1) < Real.exp (ψ a) * Real.exp (ψ b - ψ a) :=
      mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
    rw [← Real.exp_add] at h1
    have h2 : ψ a + (ψ b - ψ a) = ψ b := by ring
    rw [h2] at h1
    linarith
  -- orthogonality of ln c2 - ln cs to the stoichiometric subspace
  have horth : ∑ i, (Real.log (c2 i) - Real.log (cs i)) * (c2 i - cs i) = 0 := by
    have hexp : ∀ i, (Real.log (c2 i) - Real.log (cs i)) * (c2 i - cs i) =
        ∑ a, ∑ b, z a b * ((Real.log (c2 i) - Real.log (cs i)) *
          ((Y b i : ℝ) - (Y a i : ℝ))) := by
      intro i
      rw [hdiff i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.mul_sum, log_diff_pairing]
    by_cases hab : k a b = 0
    · rw [hz a b hab, zero_mul]
    · have := hψeq a b hab
      simp only [hψ] at this
      rw [this, sub_self, mul_zero]
  have := (log_pairing_nonneg_eq_zero_iff c2 cs hc2 hcs).2.mp horth
  exact this

end MassAction

end Formal.Biophysics.CRNLyapunov
