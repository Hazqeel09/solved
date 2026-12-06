# Statement Correspondence — `markov-mixing-spectral-gap`

Modules: [MarkovMixing.lean](../../formal/Formal/Stats/MarkovMixing.lean) (namespace `Formal.Stats.MarkovMixing`) and [MarkovCheeger.lean](../../formal/Formal/Stats/MarkovCheeger.lean) (namespace `Formal.Stats.MarkovCheeger`, importing [SpectralCheeger.lean](../../formal/Formal/Geometry/SpectralCheeger.lean)).  Toolchain: Lean 4.34.1 with Mathlib (pinned by `formal/lake-manifest.json`).

Objects: `RevChain n` is the structure with fields `P : Matrix (Fin n) (Fin n) ℝ`, `pi : Fin n → ℝ`, `nonneg`, `row_sum`, `pi_pos`, `pi_sum`, `rev` (detailed balance).  `ip`, `mean`, `dev`, `var`, `dirichlet`, `gapVar` are the objects `⟨·,·⟩_π`, `π f`, `f − π f`, `Var`, `ℰ`, `γ` of PROOF.md (`gapVar` is an `sInf` over the Rayleigh quotients of mean-zero vectors of positive norm; empty infimum is `0`).

| PROOF.md result | Lean theorem | Exact content of the Lean statement |
|---|---|---|
| 1(a) one-step contraction | `Formal.Stats.MarkovMixing.l2_step_contraction` | `C : RevChain n`, `0 ≤ c`, `∀ g, mean g = 0 → |ip g (P g)| ≤ c · ip g g`, `mean g = 0` ⊢ `ip (P g) (P g) ≤ c² · ip g g`. |
| 1(b) `t`-step contraction | `Formal.Stats.MarkovMixing.l2_contraction_pow` | same `c` hypotheses, any `f`, `t` ⊢ `var ((P^t) f) ≤ (c²)^t · var f` (matrix power). |
| (helper for 1(b)) | `Formal.Stats.MarkovMixing.var_step` | `var (P f) ≤ c² · var f` under the same hypotheses. |
| 2(a) CS bridge | `Formal.Stats.MarkovMixing.tv_l2_cauchy_schwarz` | any finite type, `0 < pi i`, `Σ pi = 1`, any `mu` ⊢ `(Σ|mu i − pi i|)² ≤ Σ pi i (mu i/pi i − 1)²`. |
| 2(b) TV bound | `Formal.Stats.MarkovMixing.tv_bound_pow` | same `c` hypotheses, any `x`, `t` ⊢ `(Σ_y |(P^t) x y − π y|)² ≤ (c²)^t (1/π x − 1)`. |
| (helper) power reversibility | `Formal.Stats.MarkovMixing.pow_rev` | `π i (P^t) i j = π j (P^t) j i`. |
| 3(a) ceiling | `Formal.Stats.MarkovMixing.mixing_time_ceiling` | reals `γ, p, ε > 0`, any `t`: `exp(−tγ)/(2√p) ≤ ε ↔ log(1/(2ε√p))/γ ≤ t`. |
| 3(b) TV mixing time | `Formal.Stats.MarkovMixing.tv_mixing_time` | `0 < γ ≤ 1`, `∀ g, mean g = 0 → |⟨g,Pg⟩| ≤ (1−γ)⟨g,g⟩`, `0 < pmin ≤ π x ∀ x`, `ε > 0`, `x`, `t : ℕ`, `log(1/(2ε√pmin))/γ ≤ t` ⊢ `½ Σ_y |(P^t) x y − π y| ≤ ε`. |
| 4(a) Dirichlet identity | `Formal.Stats.MarkovMixing.dirichlet_eq` | `dirichlet f = ip f f − ip f (P f)`. |
| 4(b) laziness gives PSD | `Formal.Stats.MarkovMixing.lazy_ip_nonneg` | `∀ i, 1/2 ≤ P i i` ⊢ `0 ≤ ip g (P g)`. (Uses `neg_ip_le`: `−ip g g ≤ ip g (P g)` for every `RevChain`, and the lazy transform `unlazy`.) |
| 4(c) Poincaré | `Formal.Stats.MarkovMixing.gapVar_le_dirichlet`, `Formal.Stats.MarkovMixing.gapVar_nonneg` | `mean f = 0 → gapVar · ip f f ≤ dirichlet f`; `0 ≤ gapVar`. |
| 4(d) spectral bound | `Formal.Stats.MarkovMixing.lazy_spectral_bound` | lazy, `∀ g, mean g = 0 → γ ip g g ≤ dirichlet g` ⊢ `∀ g, mean g = 0 → |ip g (P g)| ≤ (1−γ) ip g g`. |
| 4(e) lazy mixing | `Formal.Stats.MarkovMixing.lazy_tv_mixing_time` | lazy, `0 < gapVar ≤ 1`, `pmin`, `ε`, `x`, `t`, `log(1/(2ε√pmin))/gapVar ≤ t` ⊢ `½ Σ_y |(P^t) x y − π y| ≤ ε`. |
| 5(a) eigenpairs | `Formal.Stats.MarkovMixing.two_state_eigen` | `0 < p ≤ 1/2`: `P ![1,1] = ![1,1]` and `P ![1,−1] = (1−2p) • ![1,−1]` for `twoState p`. |
| 5(b) exact gap | `Formal.Stats.MarkovMixing.two_state_gap` | `gapVar (twoState p _ _) = 2p`. |
| 6(a) gap = λ₂ | `Formal.Stats.MarkovCheeger.gapVar_eq_lambda2` | `gapVar C = Formal.Geometry.SpectralCheeger.lambda2 (fun i j => π i · P i j)`. |
| 6(b) Cheeger | `Formal.Stats.MarkovCheeger.chain_cheeger` | `2 ≤ n` ⊢ `gapVar C / 2 ≤ Φ* ∧ Φ*² / 2 ≤ gapVar C ∧ Φ* ≤ √(2 · gapVar C)`, with `Φ* = SpectralCheeger.cheegerConst (fun i j => π i · P i j)`. |
| 6(c) relaxation sandwich | `Formal.Stats.MarkovCheeger.chain_relaxation_sandwich` | `2 ≤ n`, `0 < Φ*`, `0 < gapVar` ⊢ `1/(2Φ*) ≤ 1/gapVar ∧ 1/gapVar ≤ 2/Φ*²`. |

## Modelling assumptions taken as hypotheses

* The spectral input `(H_c)` of items 1–3 (`|⟨g,Pg⟩| ≤ c‖g‖²` on mean-zero `g`) is a hypothesis; it is the variational definition of "spectral radius at most `c`", not a derived fact, except that item 4 derives `(H_{1−γ})` for lazy chains from the variational gap.
* Positivity of the gap and of `Φ*` (irreducibility) is a hypothesis wherever it is used (3(b), 4(e), 6(c)).

## Not formalized

* Identification of `gapVar` with `1 − λ₂` for the second-largest eigenvalue (Courant–Fischer / spectral theorem), and of `(H_c)` with `max{|λ| : λ ≠ 1}`; the Python tests check this on examples only.
* Irreducibility ⇒ `gapVar > 0` and aperiodicity; convergence `P^t(x,·) → π`.
* Infinite or continuous state spaces; continuous-time chains; sharpness of the TV bound (observed in tests for the two-state chain, not proved).
* The Cheeger inequality is not proved in this entry: it is reused from `Formal.Geometry.SpectralCheeger` (its own proof status is recorded with that module).

## Trust

All theorems are checked by the Lean kernel.  `#print axioms` for `tv_mixing_time`, `lazy_tv_mixing_time`, `two_state_gap`, `l2_contraction_pow`, `chain_cheeger`, `chain_relaxation_sandwich` reports only `propext`, `Classical.choice`, `Quot.sound` (checked 2026-12-06).  The registered theorems are audited in the generated [formal/FormalTests/Axioms.lean](../../formal/FormalTests/Axioms.lean).
