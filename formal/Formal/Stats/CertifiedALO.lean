import Mathlib
import Formal.Stats.CertifiedALO.Softmax
import Formal.Stats.CertifiedALO.Objective
import Formal.Stats.CertifiedALO.LinAlg
import Formal.Stats.CertifiedALO.Setting
import Formal.Stats.CertifiedALO.Localize
import Formal.Stats.CertifiedALO.Theorem1
import Formal.Stats.CertifiedALO.Theorem2
import Formal.Stats.CertifiedALO.Loss
import Formal.Stats.CertifiedALO.Woodbury
import Formal.Stats.CertifiedALO.Extras

/-!
# A computable certificate for approximate leave-one-out in L2-penalised multinomial logistic regression

Formalization of `results/certified-alo-multinomial/PROOF.md` for general `n, m, K ≥ 1`, labels
`y_j`, design blocks `A_j ∈ R^{K×m}` and diagonal penalty `Λ = diag(lam) ≥ 0`, over the real
objective `F(φ) = ∑_j (lse(A_j φ) - (A_j φ)_{y_j}) + ½ φ'Λφ`.

* `Softmax.lean`: Lemma 1 (`lemma1_softmax_derivatives`).
* `Objective.lean`: objective, gradient, Hessian, derivatives along lines, Lemma 2
  (`lemma2_hessian_sandwich`), strict convexity from a positive Hessian.
* `LinAlg.lean`: Cauchy-Schwarz in the `N` geometry, inverse order reversal, the spectrum-free
  second-step bound (`second_step_norm_bound`).
* `Setting.lean`: `H, N, Γ_j, q_j, η_i, q, γ, ρ, a, τ, κ`, Lemma 3(a), (d).
* `Localize.lean`, `Theorem1.lean`: Theorem 1(i) (`thm1_i`), from the 1-D localisation.
* `Theorem2.lean`: Theorem 1(ii) (`thm1_ii`) via a mean-value Hessian.
* `Loss.lean`: Theorem 1(iii) (`thm1_iii`).
* `Woodbury.lean`: Lemma 3(b)-(c) and Result 3 (`lemma3_bc_result3`).
* `Extras.lean`: `η_i = λ_max(S_iΓ_i)` (`eta_isGreatest_eigenvalue`), Result 2, the headline bound.

Parts of the pure 1-D / matrix algebra are ported from `arah/lean/Arah/CertifiedAlo.lean`
(credited in the individual files); all derivative hypotheses there are derived here from the
real objective.
-/

namespace Formal.Stats.CertifiedALO

open Matrix

variable {n m K : ℕ} [NeZero K] {A : Fin n → Matrix (Fin K) (Fin m) ℝ} {y : Fin n → Fin K}
  {lam : Fin m → ℝ} {i : Fin n} {φh : Fin m → ℝ}

/-- **Certified ALO (Theorem 1, headline form).** Let `H = Hess F(φ̂) ≻ 0`, `Λ ≥ 0`, `η_i < 1` and
`a = q γ e^ρ < 1`. Then the leave-`i`-out objective `G` has a unique minimiser `φ*`; it satisfies
`‖φ* - φ~‖_N ≤ τ = -ln(1-a)/q` (`τ = γe^ρ` if `q = 0`); the exact leave-one-out logits obey
`‖z*_i - z~_i‖₂ ≤ √λ_max(M) τ`, and the second Newton step is accurate to `r₂`:
`‖z*_i - (z~_i - c)‖₂ ≤ r₂`, hence `‖c‖ - r₂ ≤ ‖z*_i - z~_i‖₂ ≤ ‖c‖ + r₂`. -/
theorem certified_alo (hlam : ∀ a, 0 ≤ lam a) (hH : (Hfull A lam φh).PosDef)
    (hη : eta A lam i φh < 1) (ha : acert A y lam i φh < 1) :
    ∃ φs : Fin m → ℝ, (∀ φ, Gobj A y lam i φs ≤ Gobj A y lam i φ) ∧
      (∀ φ', (∀ φ, Gobj A y lam i φ' ≤ Gobj A y lam i φ) → φ' = φs) ∧
      nnorm (Nmat A lam i φh) (φs - phiT A y lam i φh) ≤ tau A y lam i φh ∧
      l2 (A i *ᵥ φs - A i *ᵥ phiT A y lam i φh) ≤
        Real.sqrt (lmax (Mmat A lam i φh)) * tau A y lam i φh ∧
      l2 (A i *ᵥ φs - (A i *ᵥ phiT A y lam i φh - cvec A y lam i φh)) ≤ rTwo A y lam i φh ∧
      l2 (cvec A y lam i φh) - rTwo A y lam i φh ≤
        l2 (A i *ᵥ φs - A i *ᵥ phiT A y lam i φh) ∧
      l2 (A i *ᵥ φs - A i *ᵥ phiT A y lam i φh) ≤ l2 (cvec A y lam i φh) + rTwo A y lam i φh := by
  obtain ⟨_, ⟨φs, hφs, huniq⟩, hloc⟩ := thm1_i (y := y) hlam hH hη ha
  have h2 := thm1_ii hlam hH hη ha φs hφs
  exact ⟨φs, hφs, fun φ' hφ' => huniq φ' hφ', hloc φs hφs,
    logit_error_le_tau hlam hH hη ha φs hφs, h2.1, h2.2.1, h2.2.2⟩

end Formal.Stats.CertifiedALO
