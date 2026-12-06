# Discrete transition path theory: committor, Thomson duality, cut-set bound, and a replica-exchange inequality

## Setting

- `V` is a finite set; `c : V × V → ℝ` satisfies `c_ij = c_ji ≥ 0` (conductances of a reversible network). `A, B ⊆ V` are the reactant and product sets; where stated they are disjoint.
- Dirichlet energy: `E(q) = (1/2) Σ_{i,j} c_ij (q_i − q_j)²`. Flow energy: `D(f) = (1/2) Σ_{c_ij>0} f_ij² / c_ij`.
- A function `q` is a *committor-type solution* if `q = 0` on `A`, `q = 1` on `B` and `Σ_j c_ij (q_i − q_j) = 0` at every `i ∉ A ∪ B`. In the Lean development this is the definition of the committor. That it equals the hitting probability `P_i(τ_B < τ_A)` of the reversible chain with `c_ij = π_i k_ij` is the standard interpretation (Metzner, Schütte, Vanden-Eijnden 2009) and is **not** formalized here.
- *Reachability hypothesis* (`ReachesBoundary`): every `i ∉ A ∪ B` is joined to `A ∪ B` by a path of edges with `c > 0`. It is used in Results 5 and 6 only.
- Result 7 is conditional on an assumed moment-generating-function bound (a modelling hypothesis, not derived).

## Results

1. (Dirichlet principle; Doyle–Snell 1984; E–Vanden-Eijnden 2006; Metzner et al. 2009) If `q*` is a committor-type solution and `q` has the same boundary values, then `E(q) = E(q*) + E(q − q*) ≥ E(q*)`. Lean: `Formal.Physics.TransitionPath.committor_dirichlet_min`.
2. (Thomson principle; Doyle–Snell 1984) For `f` antisymmetric, supported on `c > 0`, divergence-free off `A ∪ B`, with total inflow `1` into `B`, and any `q` with `q|_A = 0`, `q|_B = 1`: `1 ≤ E(q) D(f)`. Lean: `thomson_dual_flux_lower`.
3. (Cut-set bound; Doyle–Snell 1984) For `S ⊇ A` with `S ∩ B = ∅`, a committor-type solution has `E(q*) ≤ Σ_{i∈S, j∉S} c_ij`. Lean: `cutset_conductance_upper`.
4. (Clamping invariance) For a committor-type solution, `E(clamp₀¹ q*) = E(q*)` and `E(clamp₀¹ q* − q*) = 0`. Lean: `committor_max_principle`.
5. (Dirichlet problem on a finite network; standard) Assume `A ∩ B = ∅` and reachability. Then a committor-type solution **exists** (`committor_exists`), is **unique** (`committor_unique`), and takes values in `[0, 1]` (`committor_bounds`; the last one needs only reachability and any committor-type solution).
6. (Attainment in Thomson's principle; Doyle–Snell 1984) Let `q*` be a committor-type solution and suppose some `a ∈ A` and `b ∈ B` are joined by positive-conductance edges. Then `E(q*) > 0`, and the flow `committorFlow c q* i j = c_ij (q*_j − q*_i)/E(q*)` is antisymmetric, supported on `c > 0`, divergence-free off `A ∪ B`, has unit inflow into `B`, and satisfies `E(q*) · D(f) = 1`. With Result 2 (taking `q = q*`) this makes `1/E(q*)` the minimum of `D` over unit flows, attained at this flow. Lean: `thomson_flow_attained`.
7. (Bhattacharyya-type inequality; conditional) For every real `x`, `min(1, e^x) ≤ e^{x/2}`. If, for a finite weighted ensemble `p_i ≥ 0`, `Σ p_i exp((Δβ/2)(E₂ᵢ − E₁ᵢ)) ≤ exp(−(Δβ/2)Δμ + (Δβ/2)² v/2)` (assumed), then `Σ p_i min(1, exp(Δβ(E₂ᵢ − E₁ᵢ))) ≤ exp(−Δβ Δμ/2 + Δβ² v/8)`. Lean: `remd_acceptance_ceiling`. No sign condition on `Δβ` is needed (the earlier hypothesis `0 ≤ Δβ` was unused and was removed).

## Proofs

*Green's identity.* For symmetric `c`, `B(f, g) := (1/2) Σ c_ij (f_i − f_j)(g_i − g_j) = Σ_i f_i Σ_j c_ij (g_i − g_j)`.

*Result 1.* With `h = q − q*`, `h = 0` on `A ∪ B` and the Laplacian of `q*` vanishes off `A ∪ B`, so `B(h, q*) = 0`. Expanding `E(q* + h)` gives the identity; `E(h) ≥ 0` gives the inequality.

*Result 2.* Antisymmetry, divergence-freeness and the boundary values give `(1/2) Σ f_ij (q_j − q_i) = Σ_{j∈B} Σ_i f_ij = 1`. Cauchy–Schwarz with `u_ij = √c_ij (q_j − q_i)` and `v_ij = f_ij/√c_ij` (on `c_ij > 0`; `f_ij = 0` where `c_ij = 0`) gives `4 ≤ (2E(q))(2D(f))`.

*Result 3.* Apply Result 1 to `q = 1_{S^c}`, which has `E = Σ_{i∈S, j∉S} c_ij`.

*Result 4.* Clamping is 1-Lipschitz and fixes `0, 1`, so `E(clamp q*) ≤ E(q*)`; Result 1 for `q = clamp q*` gives the reverse inequality and `E(clamp q* − q*) = E(clamp q*) − E(q*) = 0`.

*Result 5.* Key lemma: if `E(h) = 0` then `h_i = h_j` across every edge with `c_ij > 0` (each summand is non-negative), hence along paths; with reachability and `h = 0` on `A ∪ B`, `h = 0`. *Uniqueness:* the difference `h` of two solutions vanishes on `A ∪ B` and is harmonic off it, so `E(h) = B(h, h) = Σ h_i (Lh)_i = 0` and `h = 0`. *Existence:* on the space of functions vanishing on `A ∪ B`, the map `g ↦ (Lg)|_{interior}` is a linear endomorphism of a finite-dimensional space; it is injective by the argument just given, hence surjective. Choose `g` with `(Lg)|_{interior} = −(L 1_B)|_{interior}`; then `q = 1_B + g` is a solution (`A ∩ B = ∅` gives `q|_A = 0`). *Bounds:* by Result 4, `E(clamp q* − q*) = 0`, and the key lemma gives `clamp q* = q*`, i.e. `0 ≤ q* ≤ 1`.

*Result 6.* If `E(q*) = 0`, the key-lemma path argument forces `q*_a = q*_b`, contradicting `0 ≠ 1`. Green's identity with `f = g = q*` gives `E = Σ_i q*_i (Lq*)_i = Σ_{i∈B} (Lq*)_i` (the terms in `A` have `q* = 0`, the interior terms have `Lq* = 0`). Hence unit inflow. Antisymmetry and support are immediate, divergence-freeness is harmonicity, and `D(f) = (1/2) Σ c_ij (q_i − q_j)²/E² = 1/E`.

*Result 7.* If `x ≥ 0`, `min(1, e^x) = 1 ≤ e^{x/2}`; if `x < 0`, `min = e^x ≤ e^{x/2}`. Apply with `x = Δβ(E₂ − E₁)`, average with weights `p_i`, and apply the assumed bound; `(Δβ/2)² v/2 = Δβ² v/8`.

## Novelty and prior work

Status: **known**. Results 1–6 are the standard Dirichlet/Thomson theory of reversible networks (Doyle–Snell 1984, arXiv:math/0001057; E–Vanden-Eijnden 2006; Metzner–Schütte–Vanden-Eijnden 2009), reproved for a finite network with explicit hypotheses. Result 7 is an elementary inequality in the setting of replica-exchange acceptance analysis (cf. Predescu–Predescu–Ciobanu 2004).

Searches, 2026-12-06 (no claim of novelty is made): web search for a Lean/Mathlib formalization of committors or the finite Dirichlet problem found none; the existing repository module was inspected before editing. The search may be incomplete.

## Verification

- Lean: `formal/Formal/Physics/TransitionPath.lean` (checked on the project pod; no `sorry`).
- Python (`solved/transition_path.py`, `tests/test_transition_path.py`): exact `Fraction` committor solver checked against (a) a sympy rational linear solve, (b) star-mesh network reduction (effective conductance equals `E(q*)`), (c) closed forms for series/diamond networks; Pythagorean identity and strict inequality for random competitors; Thomson equality for the committor flow and strict inequality after adding a cycle flow; all cut sets of a random network; the maximum principle; failure cases (unreachable vertices, overlapping `A`, `B`, disconnected `A`/`B`); `min(1, e^x) ≤ e^{x/2}` on a grid with `mpmath.iv` intervals. The REMD ceiling function is a float sanity value only.

## Scope and limitations

- The identification of the committor with a hitting probability, and of `E(q*)` with a reactive rate, is not formalized.
- Existence and uniqueness require the reachability hypothesis; without it the Dirichlet problem can be singular (isolated interior vertex).
- Result 7 assumes the moment-generating-function bound; it is not derived from any energy distribution.
