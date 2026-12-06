# Discrete-Time Thermodynamic Uncertainty Relations: Violation of the Continuous-Time Form, Triangular-Discrimination Hierarchy, and a Multi-Current SNR Ceiling

**Status:** proof-draft (Lean-checked; independent mathematical review pending).

## Setting

`Ω` is a finite set with an involution `τ`, `P > 0` a probability vector on `Ω` (the path law),
`P̃(ω) = P(τω)`. An antisymmetric current is `J : Ω → ℝ` with `J(τω) = −J(ω)`. Write
`μ_J = Σ P J`, `M_2 = Σ P J²`, `V_J = M_2 − μ_J²`, `Σ = KL(P‖P̃) = Σ P ln(P/P̃)`,
`Δ(P,P̃) = Σ (P(ω) − P(τω))²/(P(ω) + P(τω))` (triangular discrimination), and the symmetrized
measure `μ_sym = (P + P̃)/2`. The path law is arbitrary; no Markov structure is assumed, so these
are inequalities for finite path ensembles, not statements about a particular dynamics.

## Results

1. **(Proesmans–Van den Broeck 2017, discrete-time TUR)** On `Ω = Bool`, `τ = not`,
   `P(true) = p ∈ (1/2,1)`, `J(true) = 1 = −J(false)`, `u = ½ ln(p/(1−p))`:
   `(V_J/μ_J²) Σ = 4u/sinh(2u) < 2`, and `< 1` at `p = 9/10`. So the continuous-time form
   `(V_J/μ_J²) Σ ≥ 2` does not hold for discrete-time ensembles. This does not contradict the
   continuous-time TUR, which concerns continuous-time Markov jump processes.
   `Formal.Physics.DiscreteTUR.continuous_tur_counterexample`.
2. **(Vincze–Le Cam discrimination; Cauchy–Schwarz)** for any antisymmetric `J`:
   `μ_J² ≤ ½Δ(P,P̃)(V_J + μ_J²)`. The current `J* = (P − P̃)/(P + P̃)` is antisymmetric with
   `μ_{J*} = M_{2,J*} = ½Δ`, so the inequality is an equality for `J*`.
   `Formal.Physics.DiscreteTUR.triangular_discrimination_tur`. (Whether `J*` is the unique
   maximizer up to scaling is not claimed.)
3. **(this form of the linear bound)** `½Δ(P,P̃) ≤ Σ/2`, hence `μ_J² ≤ (Σ/2)(V_J + μ_J²)`.
   `Formal.Physics.DiscreteTUR.linear_second_moment_tur`.
4. **(Timpanaro–Guarnieri–Goold–Landi 2019; here via tangent-line concavity)** if `u_0 ≥ 0` and
   `Σ ≤ 2u_0 tanh u_0` (and `ΣP=1`) then `½Δ ≤ tanh²u_0`, `μ_J² ≤ tanh²u_0 (V_J + μ_J²)` and
   `μ_J² ≤ sinh²u_0 V_J`. The 2-state ensemble `p = e^{u_0}/(e^{u_0}+e^{−u_0})` has
   `Σ = 2u_0 tanh u_0` and `μ_J² = sinh²u_0 V_J`, so the bound is attained. Uniqueness of the
   attaining ensemble is not claimed. `Formal.Physics.DiscreteTUR.tight_fluctuation_tur`.
5. **(Hasegawa–Van Vu 2019, `μ²/V ≤ (e^Σ−1)/2`)** for `V_J > 0`:
   `μ_J² ≤ ((e^Σ − 1)/2) V_J` and `Σ ≥ ln(1 + 2μ_J²/V_J)`.
   `Formal.Physics.DiscreteTUR.discrete_exponential_tur`.
6. **(multi-current ceiling; see Novelty)** Let `J_1..J_k` be antisymmetric, pairwise
   `μ_sym`-orthogonal (`Σ μ_sym J_aJ_b = 0`, `a ≠ b`), with `M_{2,a} > 0`. Then
   `Σ_a μ_a²/(V_a + μ_a²) ≤ ½Δ < 1`; under `Σ ≤ 2u_0 tanh u_0` the sum is `≤ tanh²u_0`; and if
   `k ≥ 2`, `V_a > 0` and `μ_a²/V_a ≥ s ≥ 0` for all `a`, then
   `s ≤ tanh²u_0/(k − tanh²u_0) < 1/(k−1)`.
   `Formal.Physics.DiscreteTUR.multi_current_snr_ceiling`.
7. **(attainment of the ceiling in the limit)** For `k ≥ 2` and `ε > 0` there is `p ∈ (1/2,1)` and an
   ensemble of `k` disjoint binary channels (probability `1/k` each, jump law `(p,1−p)` within a
   channel) with the `k` channel currents satisfying every hypothesis of 6 and
   `μ_a²/V_a > 1/(k−1) − ε` for all `a`. Hence, among finite ensembles with `k` pairwise `μ_sym`-orthogonal antisymmetric currents,
   `1/(k−1)` is the supremum of simultaneous SNR², and by 6 it is not attained. (Orthogonality is
   essential: `k` copies of one current in a single biased channel have SNR² = r/(1−r) → ∞.)
   `Formal.Physics.DiscreteTUR.multi_channel_snr_approaches_ceiling`.

## Proofs

1. `μ_J = 2p−1`, `V_J = 4p(1−p)`, `Σ = (2p−1) ln(p/(1−p))`; with `sinh(2u) = (2p−1)/(2p(1−p))`
   the product is `4u/sinh 2u`, and `sinh x > x` for `x > 0` gives `< 2`.
2. Antisymmetry gives `μ_J = Σ ((P−P̃)/2) J = Σ μ_sym (J*)J` and `M_2 = Σ μ_sym J²`. Cauchy–Schwarz in
   `L²(μ_sym)` gives `μ_J² ≤ (Σ μ_sym J*²) M_2`, and `Σ μ_sym J*² = ½Δ`.
3. `½Δ = Σ μ_sym tanh²(σ/2)` with `σ = |ln(P/P̃)|`; `Σ = Σ μ_sym σ tanh(σ/2)` and
   `tanh²x ≤ x tanh x` for `x ≥ 0`.
4. The function `t = 2u tanh u ↦ tanh²u` is concave and increasing; its tangent line at `t_0`
   dominates it. Averaging the tangent over `μ_sym` and using `Σ ≤ t_0` gives `½Δ ≤ tanh²u_0`;
   `μ² ≤ tanh²(V+μ²)` rearranges to `μ² ≤ sinh² V` since `tanh²/(1−tanh²) = sinh²`.
5. `ln cosh(2u) ≤ 2u tanh u` (derivative comparison), `1 + 2sinh²u = cosh 2u`, and 4 with
   `u_0` chosen so that `Σ = 2u_0 tanh u_0`, giving `μ²/V ≤ sinh²u_0 ≤ (e^Σ−1)/2`.
6. Bessel's inequality in `L²(μ_sym)` for the orthogonal family against the vector `J*`:
   `Σ_a ⟨J*,J_a⟩²/‖J_a‖² ≤ ‖J*‖² = ½Δ`, with `⟨J*,J_a⟩ = μ_a`, `‖J_a‖² = M_{2,a}`.
   If every `μ_a²/V_a ≥ s` then `μ_a²/M_{2,a} ≥ s/(1+s)`, so `k s/(1+s) ≤ tanh²u_0`, i.e.
   `s ≤ tanh²u_0/(k − tanh²u_0)`, and `tanh²u_0 < 1` gives `< 1/(k−1)`.
7. In the channel ensemble `μ_a = (2p−1)/k`, `M_{2,a} = 1/k`, `V_a = (k−r)/k²` with
   `r = (2p−1)²`, so `μ_a²/V_a = r/(k−r)` and `1/(k−1) − r/(k−r) = k(1−r)/((k−r)(k−1))`,
   which tends to `0` as `p → 1` (`1 − r = 4p(1−p)`).

## Novelty and prior work

* 1: known (Proesmans–Van den Broeck, EPL 119, 20001; arXiv version "Discrete-time thermodynamic
  uncertainty relation"; also Shiraishi's discrete-time counterexample, arXiv:1706.00892).
* 4: known (Timpanaro et al., PRL 123, 090604). 5: known: the bound `μ²/V ≤ (e^Σ−1)/2` is
  Proesmans–Van den Broeck 2017, Eq. (2) for discrete-time chains and Hasegawa–Van Vu, PRL 123,
  110602 in general. The proofs here are independent elementary derivations in the discrete
  setting.
* 2, 3: Cauchy–Schwarz against `J*`; the quantity `Δ` is the Vincze–Le Cam triangular
  discrimination (Topsøe 2000). Bounds of this type for discrete-time or finite-trajectory
  ensembles are close to known variance-based TURs (information-inequality approaches, e.g.
  Hasegawa–Van Vu 2019 PRE; Dechant 2018); no source stating exactly 2–3 was identified.
* 6: parts 2–3 (`Σ_a μ_a²/(V_a+μ_a²) ≤ tanh²u_0` and the bound on `s`) are an immediate corollary
  of the matrix TUR of Timpanaro et al. 2019 (main text after their Eq. (10): the covariance
  matrix `C` of the currents satisfies `C ⪰ f(⟨Σ⟩) q qᵀ`), which a finite path ensemble satisfies
  because it obeys the joint fluctuation theorem: for `μ_sym`-orthogonal currents the second-moment
  matrix is diagonal, and Sherman–Morrison gives `Σ_a μ_a²/M_a ≤ tanh²u_0`. Only the Bessel form
  `Σ_a μ_a²/(V_a+μ_a²) ≤ Δ/2 < 1` with its direct proof, the explicit `1/(k−1)` formulation, and
  result 7 (approach by `k` channels) were not located in the literature.
* 6, 7: the multi-current (Bessel) bound is a straightforward use of multidimensional-TUR ideas
  (Dechant, "Multidimensional thermodynamic uncertainty relations", arXiv:1809.10414; Yan et al.,
  arXiv:1905.00929, on the impossibility of simultaneous saturation for two currents).
  Search record (2026-12-06; web search on arXiv and general web, queries combining
  "discrete-time TUR", "multidimensional", "multiple currents", "orthogonal currents", "SNR ceiling"):
  no earlier statement of the dissipation-independent `1/(k−1)` ceiling for orthogonal antisymmetric
  currents was found. This is not a proof of novelty: the search is limited and may be incomplete,
  and the result may follow from known multidimensional or discrete-time TURs.
* Additional searches (2026-12-06, web): (a) "thermodynamic uncertainty relation" with "triangular
  discrimination"/"Vincze-Le Cam" and signal-to-noise: found Proesmans-Van den Broeck
  (arXiv:1708.07032), TURs for non-steady discrete-time chains and quantum f-divergence TURs, none
  stating results 2-3 with triangular discrimination in this form; (b) "simultaneous precision of
  multiple currents / number of currents": found Yan (arXiv:1905.00929), Koyuk-Seifert
  (arXiv:2202.12220, multidimensional TUR in many-body systems) and Saulo et al. (arXiv:2411.09088,
  quantum multidimensional TUR); none gives an explicit dissipation-independent bound as a function
  of the number of orthogonal currents; (c) GitHub/Lean registry search ("Lean formalization
  thermodynamic uncertainty relation"): no existing formalization found (the search tool is
  general-purpose, not a code search). Google Scholar itself was not queried.
* Entry classification: **mixed** (1, 4, 5 and 6 parts 2–3 known; 2, 3 and the Bessel form of 6,
  the `1/(k−1)` formulation and 7 elementary and not found stated in this form).

## Verification

* Lean: `formal/Formal/Physics/DiscreteTUR.lean`.
* Python (`solved/discrete_tur.py`, `tests/test_discrete_tur.py`): exact rational moments for the
  2-state family (`4u/sinh 2u`), saturation by `J*` in exact arithmetic, random brute-force
  ensembles with involution checking 2–5 (floats only in the `sinh/exp` comparisons, labelled
  tolerance checks), exact Gram–Schmidt orthogonalization under `μ_sym` for the Bessel bound,
  closed form `r/(k−r)` and monotone approach to `1/(k−1)` for the channel family, boundary cases
  (`p = 1/2`, `k = 1`) and input validation.

## Scope and limitations

* Finite ensembles with arbitrary positive path law; no claim about Markov dynamics, steady states,
  or continuous time. The continuous-time TUR is not refuted.
* Uniqueness of the maximizing current `J*` and of the ensemble attaining result 4 are not claimed.
* The `k=1` case has no ceiling (SNR² unbounded as `p → 1`).
