# Error floor of the reversible one-stage Hopfield-Ninio scheme, and yield-error inequalities for irreversible proofreading cascades

## Setting

### Part 1: reversible one-stage scheme (a model)

Substrate concentration `S > 0` is held fixed (pseudo-first-order binding). States: free enzyme-substrate `F` (at concentration `S`), initial complex `C_0`, proofread complex `C_1`, product `P`. Reactions and rate constants, all `> 0` except `v >= 0`:

```
F -> C_0 : k_on S      C_0 -> F  : k_off
C_0 -> C_1 : m_+       C_1 -> C_0 : m_-
C_1 -> F  : d_+        F -> C_1  : d_- S
C_1 -> P  : v   (catalysis)
```

Cycle affinity factor `a = exp(F_aff) = k_on m_+ d_+/(k_off m_- d_-)` (product of forward over backward rates around `F -> C_0 -> C_1 -> F`). **Modelling assumption**: the non-cognate substrate `W` has the same rates as the cognate `R` except `k_off -> gamma k_off` and `d_+ -> gamma d_+` (`gamma > 1`); the affinity `a` is then the same for both. The error is `eta = [C_1,W]/[C_1,R]` at steady state (the ratio of production rates, since both are `v C_1`). Dimensionless parameters: `x = m_+/k_off`, `y = d_+/m_-`, `w = v/m_-`.

Closed form used: `eta(gamma, a; x, y, w) = [(a + y(gamma + x))/(a + y(1 + x))] * [((1 + x)(y + w) + 1)/((gamma + x)(gamma y + w) + gamma)]`.

### Part 2: irreversible cascade (a model)

`M >= 1` checkpoints in series. **Modelling assumptions**: (i) at checkpoint `j` the complex either commits (rate `kf_j > 0`) or is discarded (rate `kd_j >= 0` for the cognate substrate, `gamma kd_j` for the non-cognate one); (ii) the forward rate is the same for both substrates; (iii) stages are independent and irreversible; (iv) the entry flux into the first checkpoint is the same for both substrates (any initial binding discrimination is not included in `eta`). The cognate commitment probability is `f_j = kf_j/(kf_j + kd_j)` in `(0, 1]`, the total cognate yield is `Y = prod f_j`, and the error ratio is `eta(f) = P(W passes all)/P(R passes all)`. If discarded complexes are recycled and retried independently, the mean number of discarded attempts per success is `1/Y - 1` (call it the futile-cycling waste; this interpretation is part of the model).

## Results

**Theorem 1** (Part 1, rate balance and reduction; `S, rates > 0`, `v >= 0`, `gamma > 0`). The concentrations `C_0 = S(k_on(m_- + d_+ + v) + d_- m_-)/Delta_0`, `C_1 = S(k_on m_+ + d_-(k_off + m_+))/Delta_0` (`Delta_0 = k_off(m_- + d_+ + v) + m_+(d_+ + v)`) satisfy `(k_off + m_+) C_0 - m_- C_1 = k_on S` and `-m_+ C_0 + (m_- + d_+ + v) C_1 = d_- S`, and `C_1,W/C_1,R = eta(gamma, a; x, y, w)`. Lean: `Solved.Biophysics.KPR.kpr1_steady_state`. (This verifies rate balance of the two intermediates at fixed `S`; it is not a statement about uniqueness of a full-chain stationary law.)

**Theorem 2** (`gamma > 1`, `x, y > 0`). `eta(gamma, 1; x, y, 0) = 1/gamma`; and for `w > 0`, `eta(gamma, 1; x, y, w) > 1/gamma`. Lean: `Solved.Biophysics.KPR.kpr1_equilibrium_identity`. (Equilibrium discrimination `1/gamma` is classical, Hopfield 1974.)

**Theorem 3** (`gamma > 1`, `a > 0`, `x, y > 0`, `0 <= w_1 < w_2`). `eta(gamma, a; x, y, w_1) < eta(gamma, a; x, y, w_2)`. Lean: `Solved.Biophysics.KPR.kpr1_speed_monotone`.

**Theorem 4** (error floor of the scheme; `gamma > 1`, `a >= 1`, `x, y > 0`, `w >= 0`). With `eta_min(gamma, a) = gamma^{-1}((sqrt a + sqrt gamma)/(1 + sqrt(a gamma)))^2`: `eta >= eta_min`, strictly if `a > 1` or `w > 0`. Moreover for `a > 1`, `eta_min > max(gamma^{-2}, (gamma a)^{-1})`. Lean: `Solved.Biophysics.KPR.kpr1_exact_error_floor`.

**Theorem 5** (the floor is the infimum; `gamma > 1`, `a >= 1`). `lim_{x -> 0+} eta(gamma, a; x, sqrt(a/gamma), 0) = eta_min(gamma, a)`. Lean: `Solved.Biophysics.KPR.kpr1_floor_sharp`. Since the inequality of Theorem 4 is strict for `a > 1`, the floor is an infimum that is not attained.

**Theorem 6** (inverse; `gamma > 1`, `F >= 0`, `x, y > 0`, `w >= 0`, `0 < eta_req < 1/gamma`). If `eta(gamma, e^F; x, y, w) <= eta_req` then `eta_req > gamma^{-2}` and `F > 2 ln((sqrt gamma - sqrt(gamma eta_req))/(gamma sqrt(eta_req) - 1))`. Lean: `Solved.Biophysics.KPR.kpr1_min_affinity`. (The statement `eta_req > gamma^{-2}` for this scheme is Hopfield's limit.)

**Theorem 7** (derivation of the cascade factor). For `gamma > 0`, `kf > 0`, `kd >= 0`, with `f = kf/(kf + kd)` and `g = kf/(kf + gamma kd)`: `g/f = (gamma - (gamma - 1) f)^{-1}`. Every `f` in `(0, 1]` arises this way. For `M` independent stages, `prod_j g_j / prod_j f_j = prod_j (gamma - (gamma - 1) f_j)^{-1} = eta(f)`. Lean: `Solved.Biophysics.KPR.stage_error_ratio`, `Solved.Biophysics.KPR.stageCommit_surjective`, `Solved.Biophysics.KPR.cascade_error_derivation`. The formula for `eta(f)` follows from the splitting probabilities `kf/(kf + kd)` and `kf/(kf + gamma kd)` under assumptions (i)-(iv); that these are the exit probabilities of a competition between a commit clock and a discard clock is standard but not formalized (the probabilities are definitions in Lean).

**Theorem 8** (cascade frontier; `M >= 1`, `gamma > 1`, `f_j` in `(0, 1]`, `Y = prod f_j`). `eta(f) >= (gamma - (gamma - 1) Y^{1/M})^{-M}`, with equality iff all `f_j = Y^{1/M}`. Lean: `Solved.Biophysics.KPR.kpr_cascade_pareto_frontier` (with `Solved.Biophysics.KPR.cascadeError`, `Solved.Biophysics.KPR.cascadeYield`).

**Theorem 9** (yield and waste bounds). If `eta(f) <= eta` with `gamma^{-M} < eta <= 1`, then `Y <= ((gamma - eta^{-1/M})/(gamma - 1))^M` and `1/Y - 1 >= ((gamma - 1)/(gamma - eta^{-1/M}))^M - 1`. Lean: `Solved.Biophysics.KPR.kpr_yield_waste_bounds`.

**Theorem 10** (stage-independent inequality; every `M >= 1`). `Y^{gamma - 1} <= (gamma - (gamma - 1) Y^{1/M})^{-M} <= eta(f)`, hence `Y <= eta(f)^{1/(gamma - 1)}` and `1/Y >= eta(f)^{-1/(gamma - 1)}`. Lean: `Solved.Biophysics.KPR.kpr_universal_yield_error_law`.

**Theorem 11** (asymptotic sharpness of Theorem 10; `gamma > 1`, `Y` in `(0, 1]`). `(gamma - (gamma - 1) Y^{1/M})^{-M} -> Y^{gamma - 1}` as `M -> infinity`. Lean: `Solved.Biophysics.KPR.kpr_pareto_tendsto_universal`.

## Proofs

**Theorem 1.** Substituting the closed forms into the two balance equations is a rational-function identity. The `W` version replaces `(k_off, d_+)` by `(gamma k_off, gamma d_+)`, which leaves `a` unchanged; the ratio `C_1,W/C_1,R` reduces by clearing denominators to `eta(gamma, a; x, y, w)`.

**Theorem 2, 3.** With `a = 1`, `w = 0`: `eta = (1 + y(gamma + x))(1 + y(1 + x))^{-1} * [(1 + x) y + 1]/[(gamma + x) gamma y + gamma] `, and `(gamma + x) gamma y + gamma = gamma (y(gamma + x) + 1)`, `(1 + x) y + 1 = y(1 + x) + 1`, so the factors cancel to `1/gamma`. The `w`-difference `eta(w_2) - eta(w_1)` has numerator `(w_2 - w_1)(gamma - 1)((1 + x)(gamma + x) y + x) > 0` over a positive denominator.

**Theorem 4.** For `w = 0` put `A = y(1 + x)`, `B = y(gamma + x) < gamma A`. Then `eta = (1/gamma)(1 + A)(a + B)/((a + A)(1 + B))`. For `a >= 1` the map `B -> (a + B)/(1 + B)` is non-increasing, since its derivative is `(1 - a)/(1 + B)^2 <= 0`; as `B < gamma A`, `eta >= (1/gamma)(1 + A)(a + gamma A)/((a + A)(1 + gamma A))`; and `(1 + A)(a + gamma A)(1 + sqrt(a gamma))^2 - (sqrt a + sqrt gamma)^2 (a + A)(1 + gamma A) = (a - 1)(gamma - 1)(sqrt a - sqrt gamma A)^2 >= 0`. Positive `w` increases `eta` (Theorem 3). Strictness and the comparison with `gamma^{-2}`, `(gamma a)^{-1}` are algebraic (formalized).

**Theorem 5.** At `x = 0`, `y = sqrt(a/gamma)`, `eta = eta_min` by direct substitution; `eta` is continuous in `x` at `0`.

**Theorem 6.** `eta_req >= eta >= eta_min(gamma, e^F) > gamma^{-2}`; solving `eta_min(gamma, e^F) < eta_req` for `sqrt a = e^{F/2}` gives the stated bound.

**Theorem 7.** `gamma - (gamma - 1) f = (kf + gamma kd)/(kf + kd)`, so `(gamma - (gamma - 1) f)^{-1} = (kf + kd)/(kf + gamma kd) = g/f`. For `f` in `(0,1]` take `kf = f`, `kd = 1 - f`. The product statement is `Finset.prod_div_distrib`.

**Theorem 8.** Put `f_j = e^{t_j}`, `t_j <= 0`, and `h(t) = ln(gamma - (gamma - 1) e^t)`. Then `h'(t) = -(gamma - 1)e^t/(gamma - (gamma - 1)e^t)` is strictly decreasing on `(-infinity, 0]` (h is strictly concave), so `h(t) <= h(t_0) + h'(t_0)(t - t_0)` with equality iff `t = t_0` (tangent-line inequality, Jensen). Summing over `j` with `t_0 = (1/M) ln Y` gives the frontier and the equality case.

**Theorem 9.** Invert Theorem 8: `eta >= (gamma - (gamma - 1) Y^{1/M})^{-M}` is equivalent to `Y^{1/M} <= (gamma - eta^{-1/M})/(gamma - 1)`.

**Theorem 10.** With `z = -ln(Y)/M >= 0` we have `Y^{1/M} = e^{-z}`, `1 - e^{-z} <= z` and `1 + (gamma - 1) z <= e^{(gamma - 1)z}`; so `gamma - (gamma - 1) e^{-z} = 1 + (gamma - 1)(1 - e^{-z}) <= 1 + (gamma - 1) z <= e^{(gamma - 1) z}`, and the `(-M)`-th power of the right side is `e^{-(gamma - 1) M z} = Y^{gamma - 1}`.

**Theorem 11.** `M ln(gamma - (gamma - 1) e^{(ln Y)/M})` is the difference quotient of `u(z) = ln(gamma - (gamma - 1) e^{z ln Y})` at `0` with step `1/M`, and `u(0) = 0`, `u'(0) = -(gamma - 1) ln Y`; hence the logarithm of the `(-M)`-th power converges to `(gamma - 1) ln Y`.

## Novelty and prior work

Search record (2026-12-06; the search may be incomplete): arXiv API and web search for the primary papers below; full-text reading of Sartori and Pigolotti, arXiv:1209.4566, and of Murugan, Huse and Leibler, arXiv:1312.2286 (PRX 2014); abstract-level reading of the PNAS papers.
- Hopfield, PNAS 71 (1974), doi:10.1073/pnas.71.10.4135, and Ninio, Biochimie 57 (1975), doi:10.1016/S0300-9084(75)80139-8: the scheme; equilibrium discrimination `1/gamma`; the minimum error `~ 1/gamma^2` for one proofreading step, reached at zero velocity with unbounded dissipation. **Known**: Theorem 2 (`1/gamma`) and the limit in Theorem 6 (`eta_req > gamma^{-2}`).
- Murugan, Huse and Leibler, "Speed, dissipation, and error in kinetic proofreading", PNAS 109 (2012), doi:10.1073/pnas.1119911109: speed-dissipation-error trade-offs in Hopfield-Ninio-type networks (not read in full by me; only the published abstract and the companion PRX 2014 paper arXiv:1312.2286 were consulted). I did not obtain a closed-form finite-affinity floor from it, and cannot state whether a comparable bound appears there
- Sartori and Pigolotti, "Kinetic versus energetic discrimination in biological copying", PRL 110 (2013), doi:10.1103/PhysRevLett.110.188101 (arXiv:1209.4566): for single-step copying the minimum error is reached at diverging velocity and dissipation in the kinetic regime; the minimum error is `f(delta)` or `f(gamma)` (the larger discrimination); an extra proofreading pathway reduces the error by its own discrimination factor. Same qualitative picture as Theorem 5 (the floor is only approached as `x -> 0`).
- Sartori and Pigolotti, "Thermodynamics of error correction", PRX 5 (2015), doi:10.1103/PhysRevX.5.041039: shows, for any effective proofreading scheme, that error reduction is limited by the chemical driving of the proofreading reaction. A bound of this type (`eta >= gamma^{-1} e^{-F}` in the notation here) is therefore known; Theorem 4 gives, for the specific scheme of Part 1 with the stated rate assumptions, a closed-form floor strictly above `max(gamma^{-2}, (gamma a)^{-1})`.
- Banerjee, Kolomeisky and Igoshin, PNAS 114 (2017), doi:10.1073/pnas.1614838114: speed-accuracy interplay; minimum error attained at vanishing catalytic rate; speed and accuracy can be balanced under tolerable error. Compatible with Theorem 3; no closed form for the floor was extracted from the abstract-level reading.
- Ehrenberg and Blomberg, "Thermodynamic constraints on kinetic proofreading in biosynthetic pathways", Biophys. J. 31 (1980) 333-358, doi:10.1016/S0006-3495(80)85063-6 (PMC1328794). **Only the abstract could be read** (the full text was not available to me). The abstract treats an arbitrary number of checking steps, says the ultimate accuracy is set by the displacement from equilibrium, relates the minimum free-energy dissipation to a given error, and concludes that all checking steps should contribute equally to the accuracy. So the qualitative content of the equal-allocation optimum (Theorem 8) and of a driving-limited error limit is known, and I cannot rule out that closed-form bounds of the kind in Theorems 4 and 8 appear in the full text. Other checked papers: Rao and Peliti, arXiv:1504.02494 (numerical minima and asymptotics, per the reviewer), Wong, Amir and Gunawardena, arXiv:1710.06038 (asymptotic scalings, no closed form seen by the reviewer); I did not read them in full.
- Cascades: the multiplicative structure of an `M`-checkpoint cascade (error `~ gamma^{-M}` as the stage yields `f_j -> 0`) is Hopfield's. Theorems 8-11 trade the yield against the error; I found no earlier statement of the closed-form frontier or of the stage-independent inequality `eta >= Y^{gamma - 1}` in the papers above, and the proofs are elementary convexity arguments.

Novelty decision: **mixed**. Known: the scheme, `1/gamma`, `gamma^{-2}`, qualitative speed-accuracy and dissipation trade-offs, a driving-limited error floor of the form `e^{-F}/gamma`, and the qualitative equal-allocation optimum over checking steps (Ehrenberg-Blomberg abstract). Candidate contributions, no earlier treatment found but with the Ehrenberg-Blomberg full text unread (the search may be incomplete): the closed-form floor `eta_min(gamma, a)` for the specific scheme with its attainment as an infimum; the frontier and the inequality `eta >= Y^{gamma - 1}` for the cascade model; the derivation of the cascade factor from stage kinetics (Theorem 7) is routine.

## Verification

- Lean: `formal/Formal/Biophysics/KineticProofreading.lean` (see `FORMALIZATION.md`).
- Python `solved/kinetic_proofreading.py`, `tests/test_kinetic_proofreading.py`. Independent oracles: (i) `C_1` of the one-stage scheme obtained by assembling the balance equations from the reaction list and solving the linear system exactly in rationals, compared with the closed form `eta` for random rate sets (and the equal affinity of `R` and `W` checked); (ii) exact-rational approach of `eta` to `eta_min = 25/196` at `gamma = 4`, `a = 9`, `y = 3/2`, `x = 10^{-k}`; (iii) a grid search over `(x, y, w)` for several `(gamma, a)` with the floor computed in mpmath interval arithmetic; (iv) mpmath interval check that the floor exceeds `gamma^{-2}` and `(gamma a)^{-1}`; (v) the absorbing-chain pass probabilities of `M`-stage cascades computed by solving the linear system, giving exactly `Y` and `eta`; (vi) a negative test showing the cascade factor fails when the non-cognate forward rate also differs (assumption (ii) is needed); (vii) an exhaustive two-stage grid against the frontier and `Y^{gamma - 1}` (mpmath intervals), and exact equality for equal allocation. The older float checks remain as non-certificate sanity checks.

## Scope and limitations

- The results concern the two models of the Setting. Nothing is claimed for general proofreading networks, multi-cycle or multi-stage reversible schemes, or measured systems.
- The affinity enters through `a` only; no statement is made on the dissipation rate or on the energy cost per product.
- `eta_min` is an infimum that is not attained for `a > 1`. The inequality `eta >= Y^{gamma - 1}` is approached only as `M -> infinity`; for finite `M` the exact frontier is Theorem 8.
- The yield/waste interpretation (recycled retries) is a modelling assumption.
