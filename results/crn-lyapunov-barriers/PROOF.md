# Mass-action reaction networks: the Horn–Jackson Lyapunov function and uniqueness of the complex-balanced steady state

## Setting

- `n` species, `m` complexes. Complex `a` has integer composition `Y a ∈ ℕⁿ`. Reaction `a → b` has rate constant `k a b ≥ 0`.
- Concentrations `c ∈ (0,∞)ⁿ`. Monomial `c^{Y a} = Π_j c_j^{Y a j}`.
- **Mass-action ODE** (definition `massActionField`): `ċ_i = Σ_{a,b} k_ab c^{Y a} (Y b i − Y a i)`.
- `c*` is **complex-balanced** (`IsComplexBalanced`) if `Σ_b k_ab (c*)^{Y a} = Σ_b k_ba (c*)^{Y b}` for every complex `a`. A complex-balanced `c*` is a steady state (summing the balance with weights `Y a i` gives `ċ_i = 0`; this is used only in the informal remarks, not in the Lean results below, which take what they need as hypotheses).
- `G(c; c*) = Σ_i (c_i ln(c_i/c*_i) − c_i + c*_i)`. `ψ_a = Σ_i Y a i (ln c_i − ln c*_i)`.
- Stoichiometric subspace: span of `Y b − Y a` over reactions with `k_ab > 0`. A *compatibility class* is a coset of it.
- The complexes `Y a` are assumed pairwise distinct (duplicates merged first), since complex balance is imposed per index.
- A trajectory is a map `c : Fin n → ℝ → ℝ` with `c_i(t) > 0` and `HasDerivAt (c i) (ċ_i(c(t))) t` for all `t ≥ 0`. `HasDerivAt` is two-sided, so at `t = 0` the solution must be differentiable on a neighbourhood of `0` (e.g. defined for slightly negative times).

## Results

1. `pseudo_helmholtz_nonneg`: for `c, c* > 0`, `G ≥ 0` and `G = 0 ↔ c = c*`.
2. `detailed_balance_dissip`: for `J⁺, J⁻ > 0`, `(J⁺ − J⁻) ln(J⁺/J⁻) ≥ 0`, with equality iff `J⁺ = J⁻`. (Scalar fact.)
3. `complex_balanced_flux_inequality`: for `J ≥ 0` with `Σ_b J_ab = Σ_b J_ba` for all `a` and any `ψ`, `Σ_{a,b} J_ab e^{ψ_a}(ψ_b − ψ_a) ≤ 0`.
4. (Horn–Jackson 1972; Feinberg 1972.) `mass_action_lyapunov_rate_nonpos`: if `k ≥ 0`, `c* > 0` complex-balanced, `c > 0`, then `Σ_i (ln c_i − ln c*_i) ċ_i(c) ≤ 0`. `pseudo_helmholtz_hasDerivAt`: along a trajectory `dG/dt = Σ_i ln(c_i/c*_i) ċ_i` (chain rule). `horn_jackson_lyapunov`: for a trajectory on `[0,∞)` and complex-balanced `c*`, `dG/dt ≤ 0` for all `t ≥ 0` and `G(c(t); c*)` is non-increasing on `[0,∞)`.
5. `stoichiometric_invar`: `ℓ ∈ ker Sᵀ ⇒ Σ_i ℓ_i (Sv)_i = 0`. `mass_action_conserved`: if `ℓ ⊥ (Y b − Y a)` for every reaction with `k_ab ≠ 0`, then `Σ_i ℓ_i c_i(t)` is constant on `[0,∞)` along every trajectory.
6. (Horn–Jackson 1972; Feinberg 1972.) `complex_balanced_equilibrium_unique`: let `k ≥ 0`, `c* > 0` complex-balanced, `c₂ > 0` with `ċ(c₂) = 0` and `c₂ − c* = Σ_{a,b} z_ab (Y b − Y a)` with `z_ab = 0` whenever `k_ab = 0`. Then `c₂ = c*`. Supporting scalar lemma `log_pairing_nonneg_eq_zero_iff`: `Σ_i (ln c₁_i − ln c₂_i)(c₁_i − c₂_i) ≥ 0`, with equality iff `c₁ = c₂`.

## Proofs

1. `x ln(x/y) − x + y = x(−ln(y/x) + y/x − 1) ≥ 0` from `ln t ≤ t − 1`, strict unless `t = 1`.
2. Trichotomy on `J⁺ ⋚ J⁻` and monotonicity of `ln`.
3. `x ≤ e^x − 1` gives `J_ab e^{ψ_a}(ψ_b − ψ_a) ≤ J_ab (e^{ψ_b} − e^{ψ_a})`; the sum of the right side is `Σ_b (Σ_a J_ab) e^{ψ_b} − Σ_a (Σ_b J_ab) e^{ψ_a} = 0` by complex balance.
4. Pairing the field with `μ_i = ln c_i − ln c*_i` and exchanging sums: `Σ_i μ_i ċ_i = Σ_{a,b} k_ab c^{Y a} (ψ_b − ψ_a)`. Since `c^{Y a} = (c*)^{Y a} e^{ψ_a}` (product of `(c_j/c*_j)^{Y a j} = exp(Y a j · ln(c_j/c*_j))`), this is Result 3 with `J_ab = k_ab (c*)^{Y a}`. For the derivative, each term `c_i ln(c_i/c*_i) − c_i + c*_i` has derivative `ċ_i ln(c_i/c*_i)` (product and log rules; the `+ċ_i − ċ_i` cancel). Monotonicity: `antitoneOn_of_deriv_nonpos` on the convex set `[0,∞)`.
5. Exchange of finite sums. For `mass_action_conserved`, `Σ ℓ_i ċ_i = Σ_{a,b} k_ab c^{Y a} ⟨ℓ, Y b − Y a⟩ = 0`, so the derivative vanishes and the function is constant on `[0,T]` (`constant_of_has_deriv_right_zero`).
6. Put `μ = ln c₂ − ln c*`, `ψ = ψ(c₂)`, `J_ab = k_ab (c*)^{Y a}`. `Σ J_ab e^{ψ_a}(ψ_b − ψ_a) = Σ μ_i ċ_i(c₂) = 0`, and `Σ J_ab(e^{ψ_b} − e^{ψ_a}) = 0` by balance. So `Σ J_ab s_ab = 0` with the slack `s_ab = e^{ψ_b} − e^{ψ_a} − e^{ψ_a}(ψ_b − ψ_a) ≥ 0`, hence every `J_ab s_ab = 0`. If `k_ab > 0` then `J_ab > 0` so `s_ab = 0`, and strictness of `e^x > 1 + x` for `x ≠ 0` forces `ψ_b = ψ_a`. Then `Σ_i μ_i (c₂_i − c*_i) = Σ z_ab (ψ_b − ψ_a) = 0` (terms with `k_ab = 0` have `z_ab = 0`). By the scalar lemma `c₂ = c*`.

## Novelty and prior work

Everything above is classical. Sources: Horn and Jackson 1972, *Arch. Ration. Mech. Anal.* 47:81–116 (the pseudo-Helmholtz Lyapunov function for complex-balanced systems and uniqueness of the steady state per compatibility class; theorem numbers not verified here); Feinberg 1972, *ARMA* 49:187–194 (complex balancing); Horn 1972, *ARMA* 49:172–186 (necessary and sufficient conditions for complex balancing); Feinberg, *Foundations of Chemical Reaction Network Theory* (Springer 2019; the chapters on complex-balanced networks); Gopalkrishnan, arXiv:1312.3043 (a short proof of the Lyapunov property via the log-sum inequality). The Lean statements formalize the Lyapunov-rate computation and the uniqueness argument for integer-complex mass-action networks; novelty is `known`. Search record (2026-12-06): a web search for Isabelle/Coq/Lean developments of complex-balanced CRN theory found none (a 2026 Lean CRN-computation framework, "Ripple", has a different scope); the search may be incomplete. Previous versions of this entry named a scalar log inequality "Birch's theorem" and an inequality on an arbitrary balanced matrix "Horn–Jackson"; those names are withdrawn for the scalar statements and attached to Results 4 and 6.

## Verification

Lean module `formal/Formal/Biophysics/CRNLyapunov.lean`. `tests/test_crn_lyapunov.py` checks, with exact `Fraction` arithmetic: the steady states and complex balance of `2A ⇌ B`, `A→B→C→A` (complex-balanced, not detailed-balanced) and `A+B ⇌ C`; conservation laws; and, with independent oracles, exact `sympy` solving of the steady-state equations in each stoichiometric class (unique positive solution, equal to `c*`), a grid scan of sign changes of the steady-state residual, a float check of the field/flux identity, and RK4 integration showing `G` non-increasing (labelled non-certificate sanity check). A non-complex-balanced flux matrix violates the inequality (hypothesis needed).

## Scope and limitations

- Existence of a complex-balanced steady state, global convergence/LaSalle and the deficiency-zero theorem are not claimed. No strict decrease of `G` is proved.
- Result 6 assumes the other steady state `c₂` lies in the stoichiometric coset with coefficients supported on reactions with `k_ab > 0`.
- Exponents `Y a i` are natural numbers. General (non-mass-action) kinetics is not treated.
- The ODE existence/uniqueness theory is not used; trajectories are hypotheses.
