import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Chemical Reaction Network Horn-Jackson Lyapunov Dissipation and Birch Uniqueness

Five exact algebraic and variational theorems governing mass-action chemical reaction networks:
1. `pseudo_helmholtz_nonneg`: The shear/pseudo-Helmholtz free energy
   `G(c, c*) = ∑_i (c_i ln(c_i / c_i*) - c_i + c_i*)` is globally nonnegative and vanishes iff `c = c*`.
2. `detailed_balance_dissip`: For positive forward/reverse fluxes `J+, J-`, the entropy-production
   rate `(J+ - J-) ln(J+ / J-)` is nonnegative and vanishes iff `J+ = J-`.
3. `complex_balanced_lyap`: Horn-Jackson (1972) global Lyapunov dissipation theorem: for any
   complex-balanced network (`∑_b J_{ab} = ∑_b J_{ba}`), the time derivative
   `∑_{a,b} J_{ab} exp(ψ_a) (ψ_b - ψ_a) ≤ 0` globally for all positive concentrations.
4. `stoichiometric_invar`: Any left conservation vector `ℓ ∈ ker(Sᵀ)` yields exact invariance
   `∑_i ℓ_i (∑_j S_{ij} v_j) = 0` for every reaction flux vector `v`.
5. `birch_equilib_unique`: Birch's uniqueness theorem: for positive `c₁, c₂`,
   `∑_i (ln c₁_i - ln c₂_i)(c₁_i - c₂_i) ≥ 0` with equality iff `c₁ = c₂`, ruling out multiple
   complex-balanced equilibria within any stoichiometric compatibility class.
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

/-- **Theorem 3 (Horn–Jackson 1972 Global Complex-Balanced Lyapunov Dissipation).**
Let `J : Fin m → Fin m → ℝ` be nonnegative equilibrium complex-to-complex fluxes satisfying the
complex-balance condition `∀ a, ∑ b, J a b = ∑ b, J b a`. Then for EVERY complex log-potential
vector `ψ : Fin m → ℝ` (in particular `ψ a = ∑ i, Y a i * log(c i / cStar i)`),
the exact Lyapunov time derivative obeys `∑ a, ∑ b, J a b * exp(ψ a) * (ψ b - ψ a) ≤ 0`. -/
theorem complex_balanced_lyap {m : ℕ} (J : Fin m → Fin m → ℝ)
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

/-- **Theorem 5 (Birch's Uniqueness of Positive Complex-Balanced Equilibria).**
For any two positive concentration vectors `c₁, c₂ : Fin n → ℝ`,
`0 ≤ ∑ i, (log(c₁ i) - log(c₂ i)) * (c₁ i - c₂ i)`, with equality iff `c₁ = c₂`.
Consequently, if `c₁ - c₂` and `log c₁ - log c₂` are orthogonal (as for two complex-balanced
equilibria in the same stoichiometric compatibility class), then `c₁ = c₂`. -/
theorem birch_equilib_unique {n : ℕ} (c₁ c₂ : Fin n → ℝ)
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

end Formal.Biophysics.CRNLyapunov
