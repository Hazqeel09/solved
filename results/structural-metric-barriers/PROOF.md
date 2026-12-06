# Elementary bounds relating TM-score, GDT-TS and mean-square deviation of a fixed deviation profile

## Setting

Throughout, `s` is a finite nonempty index set of aligned residues, `L = |s|`, and
`d : s → [0, ∞)` is a **fixed per-residue deviation profile**: `d_i` is the distance between
residue `i` of the model and of the target *after one fixed superposition*. The scale `d₀ > 0` is
a free parameter. Write `w(t) = (1 + (t/d₀)²)⁻¹`, which is non-increasing on `[0, ∞)` with
values in `(0, 1]`, and define

- `TM(d, d₀) = (1/L) Σ_i w(d_i)`;
- `MSD(d) = (1/L) Σ_i d_i²` (the squared RMSD of this superposition);
- `f_t = |{i : d_i ≤ t}| / L` (cutoff fraction);
- `GDT_TS(d) = (f₁ + f₂ + f₄ + f₈) / 4`, the single-superposition variant with cutoffs 1, 2, 4, 8.

**These are not the published scores.** The published TM-score (Zhang and Skolnick 2004) is the
maximum over superpositions of `(1/L_target) Σ_{aligned i} w(d_i)`, normalised by the target length
with the length-dependent scale `d₀(L_target) = 1.24 (L_target − 15)^{1/3} − 1.8`. Published GDT_TS
(Zemla 2003) takes a separate maximum over superpositions for each cutoff, so published `GDT_TS ≥
gdtOpt` (the single-superposition variant below); a strict gap for `gdtOpt` therefore does not by
itself give a gap for published GDT_TS. This entry proves statements about the score of one given
profile with free `d₀`, where the aligned length and the normalisation length coincide, and (Result
5) about suprema over an explicit family of superpositions of those fixed-profile scores.

For a family `d_a`, `a ∈ A`, of profiles (one per superposition `a`) put
`tmOpt = sup_a TM(d_a, d₀)` and `gdtOpt = sup_a GDT_TS(d_a)` (both ≤ 1, so the suprema exist).

## Results

All statements: `s` finite nonempty, `d_i ≥ 0`, `d₀ > 0` unless stated.

1. (Layer-cake sandwich; elementary, see Novelty.)
   `f₁ w(1) + (f₂−f₁) w(2) + (f₄−f₂) w(4) + (f₈−f₄) w(8) ≤ TM(d, d₀) ≤
   f₁ + (f₂−f₁) w(1) + (f₄−f₂) w(2) + (f₈−f₄) w(4) + (1−f₈) w(8)`.
   `Formal.Geometry.StructMetric.gdt_ts_tm_bridge_bounds`. The word "sharp" is not claimed.
2. (Single-cutoff sandwich.) For `t ≥ 0`:
   `f_t · w(t) ≤ TM(d, d₀) ≤ f_t + (1 − f_t) w(t)`.
   `Formal.Geometry.StructMetric.tm_cutoff_upper_bound`.
3. (Markov-inequality floor.) `GDT_TS(d) ≥ 1 − (85/256) MSD(d)`, `85/256 = (1 + 1/4 + 1/16 + 1/64)/4`.
   `Formal.Geometry.StructMetric.gdt_ts_rmsd_markov_floor`. Not claimed to be best possible.
4. (Single-outlier decoupling.) For every `L ≥ 2`, `d₀ > 0`, `M > 0` there is a profile
   `d : Fin L → [0, ∞)` with `MSD(d) ≥ M²`, `TM(d, d₀) ≥ 1 − 1/L` and `GDT_TS(d) ≥ 1 − 1/L`.
   `Formal.Geometry.StructMetric.outlier_rmsd_tm_decoupling`.
5. (RMSD-optimal translation is not TM- or single-superposition-GDT-optimal; one example.) Let
   `r = (0, 0, 0, 12)` (the Lean definition `conflictR`)
   and let superpositions be the translations `t ∈ ℝ` with profile `d_t,i = |r_i − t|`. Then
   (i) for every `t ≠ 3`, `MSD(d_3) < MSD(d_t)` (so `t = 3` is the unique RMSD-minimising
   translation; the identity `MSD(d_t) − MSD(d_3) = (t−3)²` for all `t` is proved in Lean); (ii) with `d₀ = 1`,
   `TM(d_3) < TM(d_0)` and `GDT_TS(d_3) < GDT_TS(d_0)`; consequently
   `TM(d_3) < tmOpt` and `GDT_TS(d_3) < gdtOpt` for the family of all translations (the latter is
   the single-superposition GDT_TS variant, not published GDT_TS).
   `Formal.Geometry.StructMetric.superposition_conflict`.
   This is a one-dimensional translation-only example; rotations are not modelled.

## Proofs

Notation: `b_k(i) = 1[d_i ≤ k]`, so `f_k = (1/L) Σ_i b_k(i)`.

**1.** Fix `i`. Since `w` is non-increasing, positive and `≤ 1`, a case split on the band that
contains `d_i` (`[0,1], (1,2], (2,4], (4,8], (8,∞)`) gives pointwise
`b₁ w(1) + (b₂−b₁) w(2) + (b₄−b₂) w(4) + (b₈−b₄) w(8) ≤ w(d_i) ≤ b₁ + (b₂−b₁) w(1) + (b₄−b₂) w(2) +
(b₈−b₄) w(4) + (1−b₈) w(8)`: for `d_i` in the band `(a, b]` the left side is `w(b) ≤ w(d_i)` and
the right side is `w(a) ≥ w(d_i)` (with `w(0)`-term replaced by `1` for the first band and `w(b)`
by `0` beyond 8). Average over `i`.

**2.** Pointwise `w(d_i) ≥ w(t)` if `d_i ≤ t` and `w(d_i) ≥ 0` otherwise; and `w(d_i) ≤ 1` if
`d_i ≤ t`, `w(d_i) ≤ w(t)` otherwise. Average.

**3.** For `t > 0`, `|{i : d_i > t}| t² ≤ Σ_i d_i²`, so `1 − f_t ≤ MSD/t²`. Add the four
inequalities for `t = 1, 2, 4, 8` and divide by 4.

**4.** Take `d_0 = M √L` and `d_i = 0` otherwise. Then `MSD = M²`. All `i ≠ 0` have `w = 1`, so
`TM ≥ (L−1)/L`; for every `t ≥ 0` at least `L−1` entries are `≤ t`, so every `f_t ≥ 1 − 1/L`.

**5.** `MSD(d_t) = (3t² + (12 − t)²)/4 = (t − 3)² + 27`, which gives (i). The profiles are
`d_3 = (3, 3, 3, 9)` and `d_0 = (0, 0, 0, 12)`. With `d₀ = 1`, `w(3) = 1/10`, `w(9) = 1/82`,
`w(12) = 1/145`, so `TM(d_3) = (3/10 + 1/82)/4 < 1/12 < 3/4 < (3 + 1/145)/4 = TM(d_0)`. For
GDT-TS, `d_3` has fractions `(f₁, f₂, f₄, f₈) = (0, 0, 3/4, 3/4)` and `GDT_TS = 3/8`, while `d_0`
has `(3/4, 3/4, 3/4, 3/4)` and `GDT_TS = 3/4`. Since `d_0` is one of the superpositions,
`tmOpt ≥ TM(d_0) > TM(d_3)` and `gdtOpt ≥ GDT_TS(d_0) > GDT_TS(d_3)` (the suprema exist because
all scores are `≤ 1`).

## Novelty and prior work

TM-score: Zhang and Skolnick (2004), doi:10.1002/prot.20264. GDT: Zemla (2003), LGA,
doi:10.1093/nar/gkg571. RMSD optimal superposition: Kabsch (1976), doi:10.1107/S0567739476001873
and (1978), doi:10.1107/S0567739478001680. Results 1 to 4 are elementary finite-sum
inequalities (monotonicity of `w`, Markov's inequality). Recorded searches (2026-12-06, web search, standard mode; no
arXiv-API, Scholar or GitHub-specific searches beyond these): (i) "TM-score RMSD relationship bound
Jensen inequality Lorentzian"; (ii) "arxiv TM-score lower bound upper bound RMSD proof deviation
profile Jensen"; (iii) "GDT_TS RMSD inequality bound relation theorem protein structure comparison
measures mathematical relationship"; (iv) "dRMSD distance matrix RMSD versus coordinate RMSD
inequality bound proof". Hits were definitions of the scores, empirical correlations (e.g.
GDT_TS versus RMSD tables) and the remark that TM-score fails the metric axioms (arXiv:2410.08203);
no statement of a sandwich, layer-cake, Markov-floor or outlier-decoupling inequality was found;
the search may be incomplete. Recorded as `mixed`: the scores and the observation that
RMSD-optimal superposition need not optimise TM-score or GDT are known in the literature
(Zhang and Skolnick 2004 motivate TM-score by RMSD's sensitivity to outliers); the displayed
inequalities are elementary consequences and no earlier statement was found.

## Verification

Lean module `formal/Formal/Geometry/StructMetric.lean`; see `FORMALIZATION.md`. The Python module
`solved/structural_metrics.py` and tests `tests/test_structural_metrics.py` check, with exact
`Fraction` arithmetic and fixed seeds: the sandwiches and the Markov floor on random profiles; the
1D conflict example by grid search over translations (unique argmin `t = 3`, identity
`MSD(d_t) − MSD(d_3) = (t−3)²`); an independent exhaustive search over exact rational
rotation-plus-translation superpositions of a planar 6-point example (RMSD-argmin loses TM and
GDT inside that finite family); and boundary and invalid inputs.

## Scope and limitations

Not claimed: any statement about the published TM-score (maximum over superpositions with
`d₀(L)`) or GDT (per-cutoff maximum), other than Result 5's family-supremum statement for 1D
translations. Not claimed: uniqueness of the RMSD optimum under rotations in dimension ≥ 2,
sharpness of Results 1 to 3, or any statement about protein quality assessment.
