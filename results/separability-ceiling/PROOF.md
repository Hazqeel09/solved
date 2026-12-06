# Ranking-metric ceilings under total variation overlap: finite-distribution ROC-AUC bound and curve-level PR-AUC, enrichment and BEDROC envelopes

## Setting

- `P, Q` are the positive- and negative-class laws; `δ = TV(P,Q) = ½ Σ|P−Q| ∈ [0,1]` on a **finite** space; `π ∈ (0,1)` is the positive prevalence. A *test* is `φ : X → [0,1]` (a threshold on any score, with arbitrary tie-breaking, is a special case); its operating point is `(t, r) = (Σφ Q, Σφ P)` (false- and true-positive rate).
- Mann–Whitney AUC with tie credit ½: `AUC(P,Q,s) = Σ_{x,y} P(x) Q(y) K(s(x), s(y))`, `K = 1, ½, 0` for `>`, `=`, `<`.
- **Curve level.** An FPR-vs-recall curve `t : [0,1] → ℝ` (minimal FPR at recall `r`), with `ROC-AUC(t) = ∫₀¹ (1−t)`, precision `prec(r) = πr/(πr+(1−π)t(r))`, `PR-AUC(π,t) = ∫₀¹ prec`. The curve results below take the feasibility constraint as a **hypothesis about the curve**:
  - (F1) `t(r) ≥ 0` and `t(r) ≥ r − δ` on `[0,1]` (used for upper bounds);
  - (F2) convex `t` with `t(0)=0`, `t(1) ≤ 1` and `t(r₀) = r₀ − δ` for some `r₀ ∈ [δ,1]` (used for lower bounds; the likelihood-ratio curve of a finite pair has this form, but that fact is **not formalized**).
- Recall-vs-fraction curve `R(x)` (fraction `x = πr + (1−π)t` selected) with the hypothesis (F3) `R ≤ rMax(x) = min(1, x/π, x + (1−π)δ)`; Boltzmann recall `I(α,R) = e^{−α} + α∫₀¹ e^{−αx}R(x)dx`.
- Definitions (not theorems): `I_perf(α,π) = (1−e^{−απ})/(απ)`, `I_min(α,π) = (e^{−α(1−π)} − e^{−α})/(απ)`, `BEDROC(α,π,R) = (I(α,R) − I_min)/(I_perf − I_min)`. Result 9 shows `I_perf` and `I_min` equal `I(α,·)` of the perfect and worst rankings.

The link "score on finite `P, Q` ⇒ whole curve satisfies (F1)/(F3)" is proved here only **pointwise at operating points** (Result 3). The statement that the polyline ROC curve of a score satisfies (F1), and the realisation of the extremal curves `t_min`, `t_lin`, `R_max` by actual distributions, are **not formalized**; they are checked numerically (see Verification).

## Results

1. (ROC-AUC ceiling for every score; equivalent to a Pietra–Gini type bound) For finite `P,Q` and every score `s`: `AUC(P,Q,s) ≤ ½ + δ − δ²/2`. Lean: `Solved.Stats.Ranking.finAUC_le_tv_ceiling`.
2. (Attainment) For every `δ ∈ [0,1]`, `P = (0,1−δ,δ)`, `Q = (δ,1−δ,0)`, `s = (0,1,2)` have `TV = δ` and `AUC = ½ + δ − δ²/2`. Lean: `Solved.Stats.Ranking.finAUC_ceiling_attained`.
3. (Operating points are TV-feasible; Le Cam two-point inequality) For finite `P,Q` and every `φ : X → [0,1]`: `t ≥ 0`, `r ≤ 1`, `r − t ≤ TV(P,Q)`; and with `χ = πr + (1−π)t`, `r ≤ rMax(π, TV, χ)`. Lean: `Solved.Stats.Ranking.test_operating_point_feasible`, `Solved.Stats.Ranking.recall_le_rMax_of_test`.
4. (Curve-level ROC-AUC upper bound) Under (F1) on an integrable curve: `ROC-AUC(t) ≤ ½ + δ − δ²/2`; the curve `t_min(r) = max(0, r−δ)` has exactly this AUC. Lean: `Solved.Stats.Ranking.rocAUC_le_ceiling`, `Solved.Stats.Ranking.rocAUC_tMin`.
5. (Curve-level ROC-AUC lower bound) For `δ > 0` and under (F2): `ROC-AUC(t) ≥ (1+δ)/2`; `t_lin(r) = (1−δ)r` has exactly this AUC. Lean: `Solved.Stats.Ranking.rocAUC_ge_lower`, `Solved.Stats.Ranking.rocAUC_tLin`. (`(1+δ)/2` is a lower bound for such curves, not an upper bound on AUC.)
6. (Curve-level PR-AUC upper bound) Under (F1) with integrable precision, `δ ∈ (0,1]`: `PR-AUC(π,t) ≤ Φ_max(π,δ) := δ + π(1−δ) + π(1−π)δ ln((1−(1−π)δ)/(πδ))`; `t_min` has exactly this PR-AUC. Lean: `Solved.Stats.Ranking.prAUC_le_max`, `Solved.Stats.Ranking.prAUC_tMin`.
7. (Curve-level PR-AUC lower bound, **restricted to `δ > 0`, (F2) and `t ≥ 0`**) `∫₀¹ t(r)/r dr ≤ 1−δ` and `PR-AUC(π,t) ≥ Φ_min(π,δ) := π/(1−(1−π)δ)`; `t_lin` has exactly this PR-AUC. Lean: `Solved.Stats.Ranking.secant_integral_le`, `Solved.Stats.Ranking.prAUC_ge_min`, `Solved.Stats.Ranking.prAUC_tLin`. This is not a lower bound for arbitrary feasible curves (under (F1) alone the PR-AUC can be smaller).
8. (Enrichment factor, operating-point level) For `π ∈ (0,1)`, `χ ∈ (0,1]`, `0 ≤ t`, `r ≤ 1`, `r − t ≤ δ`, `πr+(1−π)t = χ`: `r/χ ≤ min(1/χ, 1/π, 1+(1−π)δ/χ)`; the bound is attained by `r = min(1, χ/π, χ+(1−π)δ)`, `t = (χ−πr)/(1−π)`, which is a feasible operating point (`t ≥ 0`, `r − t ≤ δ`); it need not lie on `t_min` (for `π = ½, δ = 0.2, χ = 0.95` it is `r = 1`, `t = 0.9 > t_min(1) = 0.8`) (an abstract point, not exhibited as the operating point of a pair of distributions). Lean: `Solved.Stats.Ranking.ef_le_max`, `Solved.Stats.Ranking.ef_max_attained`.
9. (Population BEDROC) Under (F3) and `α > 0`: `BEDROC(α,π,R) ≤ BEDROC_max := (I_max − I_min)/(I_perf − I_min)` with `I_max = (1−e^{−απδ})/(απ) + (e^{−απδ} − e^{−α(1−(1−π)δ)})/α`; `I(α, R_max) = I_max`; `I_perf = I(α, min(1,x/π))`, `I_min = I(α, max(0,(x−(1−π))/π))`; and `BEDROC_max → ½ + δ − δ²/2` as `α → 0⁺`. Lean: `Solved.Stats.Ranking.boltzRecall_rMax_eq`, `Solved.Stats.Ranking.popBEDROC_le_max`, `Solved.Stats.Ranking.popBEDROC_rMax_eq`, `Solved.Stats.Ranking.boltzRecall_rPerf_eq`, `Solved.Stats.Ranking.boltzRecall_rWorst_eq`, `Solved.Stats.Ranking.bedrocMax_tendsto_rocAUC_ceiling`.

"Attained" for 4–9 means attained by the named abstract curve (4–7, 9) or, for 8, by the stated feasible operating point (not necessarily on `t_min`); it does not mean attained by a pair of finite distributions (not formalized).

## Proofs

**1.** Let `m = min(P,Q)`, `a = P−m`, `b = Q−m`; `Σm = 1−δ`, `Σa = Σb = δ`. Expand `P(x)Q(y) = (m+a)(x)(m+b)(y)`. Since `K(s(x),s(y)) + K(s(y),s(x)) = 1`, `Σ m(x)m(y)K = ½(1−δ)²`. The other three sums are at most `(1−δ)δ, δ(1−δ), δ²` as `K ≤ 1`. Total `≤ ½(1−δ)² + 2δ(1−δ) + δ² = ½ + δ − δ²/2`.

**2.** Direct computation on three atoms: `δ² + δ(1−δ) + (1−δ)δ + ½(1−δ)² = ½ + δ − δ²/2`.

**3.** `Σφ(P−Q) = Σ(φ−½)(P−Q) ≤ ½Σ|P−Q|` since `|φ−½| ≤ ½` and `Σ(P−Q) = 0`. `r ≤ Σ P = 1`. For `rMax`: `r ≤ 1`; `πr ≤ χ` since `t ≥ 0`; `χ + (1−π)δ − r = (1−π)(t + δ − r) ≥ 0`.

**4.** Pointwise `t ≥ t_min` and `∫(1−t_min) = ½ + δ − δ²/2` by splitting at `δ`.

**5.** By convexity `t` lies below the chord through `(0,0)`, `(r₀, r₀−δ)`, `(1,1)` (using `t(1) ≤ 1`); its integral is `(1−δ)/2` for every `r₀`. `∫(1−t_lin) = (1+δ)/2`.

**6.** `u ↦ πr/(πr+(1−π)u)` is decreasing, so `PR-AUC(t) ≤ PR-AUC(t_min)`; on `(0,δ]` precision is 1, on `[δ,1]` the integrand is `π + π(1−π)δ/(r−(1−π)δ)`, integrated exactly.

**7.** The secant slope `t(r)/r` is non-decreasing; with the chord bound and `ln r₀ ≤ r₀ − 1`, `∫ t/r ≤ 1 + δ ln r₀/(1−r₀) ≤ 1−δ`. With `ψ(u) = π/(π+(1−π)u)` and `u₀ = ∫ t/r`, the tangent-line inequality `ψ(u) ≥ ψ(u₀) + ψ'(u₀)(u − u₀)` (`ψ` convex; the difference equals `π(1−π)²(u−u₀)²/((π+(1−π)u)(π+(1−π)u₀)²) ≥ 0`) integrates to `PR-AUC ≥ ψ(u₀) ≥ ψ(1−δ) = Φ_min`, `ψ` decreasing.

**8.** As in the proof of 3: `r ≤ 1`; `πr ≤ χ`; `r ≤ χ + (1−π)δ`. Substitution checks the attaining point.

**9.** Piecewise integration of `e^{−αx}R_max(x)` on `[0,πδ]`, `[πδ, 1−(1−π)δ]`, `[1−(1−π)δ, 1]` gives `I_max`; `e^{−αx} > 0` gives domination. `R_perf = R_max` with `δ = 1` gives `I_perf`. For `R_worst`, `∫_{1−π}^1 e^{−αx}(x−(1−π))/π dx` is evaluated with the antiderivative `−e^{−αx}((x−c)/(απ) + 1/(α²π))`, `c = 1−π`, giving `I_min`. The limit is two applications of L'Hôpital to the `0/0` form.

## Novelty and prior work

- The ROC-AUC statements are, in the original draft's account, equivalent to Pietra–Gini type bounds (`Gini = 2AUC−1`, Pietra index `=` TV). That identification was not re-checked against the cited texts (Arnold 1987; Gastwirth 1972 is an estimation paper). Result 3 is the standard Le Cam two-point inequality.
- Related prior work on PR space: Boyd et al., arXiv:1206.4667 (unachievable region in precision–recall space, given skew); no search specific to the TV-parameterised PR-AUC envelope, the enrichment-factor ceiling or the BEDROC ceiling was recorded, so no claim about their priority is made.
- Search record (2026-12-06, web search, standard mode: "AUC upper bound total variation class-conditional distributions"): found Bayes-error/TV identities and KL-based AUC bounds (e.g. via Pinsker), but not the closed form `½ + TV − TV²/2`; the search may be incomplete. GitHub and Mathlib were not searched for prior formalizations. Novelty recorded as `mixed`: result 1 is probably classical in disguise, results 6–9 are derivations whose priority was not searched.

## Verification

Lean module `formal/Formal/Stats/RankingEnvelopes.lean` (imports `Formal.Stats.Divergence`, which supplies `finTV` and the Le Cam inequality `sum_sub_le_finTV`). Python `solved/separability.py` and `tests/test_separability_ceiling.py`, independent of the Lean proofs:
- exact rational distributions: Mann–Whitney AUC against the ceiling, 3-point attainment (exact equality) for 21 values of `δ`;
- the actual polyline ROC curve of random scores (with ties) built from first principles: its exact area equals the Mann–Whitney AUC (links the AUC definition to `∫(1−t)`), every vertex has `r − t ≤ TV`, the likelihood-ratio curve is convex and attains `TV` at a vertex;
- PR-AUC of those actual curves, computed exactly per segment with `mpmath.iv`: never above `Φ_max` (any score) and not below `Φ_min` (likelihood-ratio score); equality of `Φ_min` for the two-point law;
- every subset of a finite space (brute force) respects the enrichment ceiling, and a two-atom distribution realises it in one case;
- BEDROC of those curves against the ceiling, and the closed-form normalisers `I_perf`, `I_min` against the Boltzmann recall of the perfect and worst curves (interval arithmetic).
Float helpers and the worked-table values in the tests are labelled non-certificate sanity checks.

## Scope and limitations

- Not formalized: (a) that the ROC polyline of a score on finite `(P,Q)` satisfies (F1), and the likelihood-ratio curve (F2); (b) realisation of `t_min`, `t_lin`, `R_max` (and the enrichment extremal point) by pairs of distributions; (c) general (non-finite) measure spaces; (d) the identification with Pietra–Gini bounds.
- The PR-AUC lower bound needs (F2). The catalogue's earlier phrase "sharp two-sided envelope for PR-AUC*" is withdrawn in favour of this statement.
- No application claim (virtual screening, drug discovery) is made; those are motivation only.

## References

- Arnold, *Majorization and the Lorenz Order: A Brief Introduction*, Springer 1987. doi:10.1007/978-1-4615-7379-1
- Gastwirth, *The Estimation of the Lorenz Curve and Gini Index*, Rev. Econ. Stat. 54 (1972). doi:10.2307/1937992
- Youden, *Index for rating diagnostic tests*, Cancer 3 (1950). doi:10.1002/1097-0142(1950)3:1<32::AID-CNCR2820030106>3.0.CO;2-3
- Truchon, Bayly, *Evaluating Virtual Screening Methods: Good and Bad Metrics for the "Early Recognition" Problem*, J. Chem. Inf. Model. 47 (2007). doi:10.1021/ci600426e
- Boyd, Costa, Davis, Page, *Unachievable Region in Precision-Recall Space and Its Effect on Empirical Evaluation*, ICML 2012. arXiv:1206.4667
- Cover, Thomas, *Elements of Information Theory*, 2nd ed., Wiley 2006. doi:10.1002/047174882X
