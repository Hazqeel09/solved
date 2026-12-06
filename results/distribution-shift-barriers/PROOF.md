# Finite-space distribution-shift bounds: TV, importance weights, anchoring, and a Ben-David d_HΔH bound

## Setting

`X` is a finite set; `P, Q` are probability vectors on `X`. `TV(P,Q) = (1/2) sum |P-Q|`,
`KL(Q||P) = sum Q ln(Q/P)`, `chi2(Q||P) = sum P (Q/P - 1)^2` (for `P > 0` where stated).
`E_P, Var_P` are finite sums. Losses are real functions on `X`. For absolute loss,
`R_P(h,f) = E_P|h - f|`. For `{0,1}`-valued `g, g'`, `P(g != g') = sum_{g(x) != g'(x)} P(x)`.
Nothing here depends on a learning algorithm, sample, or model class beyond the finite class
`H` in Result 4.

## Results

1. **TV risk-shift envelope with attainment (standard; total variation as a supremum over
   bounded test functions).** If `a <= l <= b`: `|E_Q l - E_P l| <= (b-a) TV(P,Q)`. The two-level
   loss `l*(x) = b` if `P(x) <= Q(x)`, else `a`, attains `E_Q l* - E_P l* = (b-a) TV(P,Q)`.
   Lean: `tv_risk_shift_envelope`.
2. **Importance weighting (Kish 1965; Cortes, Mansour, Mohri 2010).** For `P > 0`, `w = Q/P`:
   `E_P[w l] = E_Q[l]`; `E_P[(w l)^2] = E_Q[w l^2]`; `Var_P(w l) = E_Q[(w-1) l^2] + Var_Q(l)`;
   if `0 <= c <= l` then `E_P[(w l)^2] >= c^2 (1 + chi2(Q||P))`; and `Var_P(w) = chi2(Q||P)`.
   Lean: `iw_variance_explosion`.
3. **Domain-adaptation bounds from the TV inequality (this is NOT the Ben-David d_HΔH bound).**
   For `P, Q` and target functions `f_P, f_Q`, absolute loss:
   (a) for `h, h* : X -> [0,1]`, `R_Q(h,f_Q) <= R_P(h,f_P) + TV(P,Q) + R_P(h*,f_P) + R_Q(h*,f_Q)`;
   (b) if moreover `f_P : X -> [0,1]`, `R_Q(h,f_P) <= R_P(h,f_P) + TV(P,Q)` (covariate shift; compare
   Ben-David et al. 2010, Theorem 1, whose `d_1 = 2 TV` bound carries the factor 2 and an
   additional `min{E_P|f_P-f_Q|, E_Q|f_P-f_Q|}` term; (b) improves `2 TV` to `TV` in this
   special case, and (d) shows the constant 1 cannot be lowered);
   (c) for every `h : X -> R`, `R_P(h,f_P) + R_Q(h,f_Q) >= sum min(P,Q) |f_P - f_Q|`, with
   equality for `h(x) = f_P(x)` if `Q(x) <= P(x)`, else `f_Q(x)`.
   (d) The constant 1 in front of `TV` in (b) cannot be lowered: for all `P, Q` there are
   `[0,1]`-valued `h, f` with `R_Q(h,f) = R_P(h,f) + TV(P,Q)`.
   Lean: (a)-(c) `tv_domain_adapt_bound` (renamed from `ben_david_domain_adapt_bound`);
   (d) `covariate_shift_tv_attained`.
4. **Ben-David et al. bound for a finite class (Ben-David, Blitzer, Crammer, Kulesza, Pereira,
   Vaughan 2010, Lemma 3 combined with the proof of Theorem 2, pp. 157-158), finite space, 0-1 risk.** Let `H` be a finite nonempty set of
   `{0,1}`-valued hypotheses, `f_P, f_Q : X -> {0,1}`, `eps_P(h) = P(h != f_P)`,
   `eps_Q(h) = Q(h != f_Q)`, and
   `(1/2) d_HΔH(P,Q) := max_{g,g' in H} | Q(g != g') - P(g != g') |`
   (the sets `{g != g'}` are exactly the sets of `HΔH`). Then for all `h, h* in H`:
   `eps_Q(h) <= eps_P(h) + (1/2) d_HΔH(P,Q) + eps_P(h*) + eps_Q(h*)`.
   Lean: `ben_david_hdh_bound` (with `disagree`, `halfDHH`).
   Only the upper bound is proved; no lower bound or tightness of the `d_HΔH` form is claimed.
5. **Kantorovich-Rubinstein type bound.** For every coupling `pi >= 0` of `P, Q`, cost `d`,
   and `L`-Lipschitz loss (`|l(y) - l(x)| <= L d(x,y)`): `|E_Q l - E_P l| <= L sum pi d`. For
   every `P, Q` there is a coupling with `sum_{x != y} pi(x,y) = TV(P,Q)`.
   Lean: `wasserstein1_risk_shift`.
6. **Multi-target decomposition.** With weights `pi_s`, marginals `P_s`, targets `y_s`,
   pooled `Pbar = sum pi_s P_s`, consensus `ybar = sum pi_s P_s y_s / Pbar`, and
   `C = sum_s pi_s E_{P_s}[(y_s - ybar)^2]`: for every `h`,
   `sum_s pi_s E_{P_s}[(h-y_s)^2] = E_Pbar[(h-ybar)^2] + C`; hence the average and the maximum
   over `s` of the target risks are `>= C`; if all `P_s = P_0`, `C = (1/2) sum_{s,t} pi_s pi_t E_{P_0}[(y_s - y_t)^2]`.
   Lean: `multi_target_bayes_conflict`.
7. **Anchoring on a defensive mixture (Hesterberg 1995).** For `P_lam = (1-lam) P + lam Q`,
   `lam in (0,1]` and arbitrary `P, Q`: (a) `chi2(Q||P_lam) <= (1-lam)/lam`; (b) for `lam < 1`,
   equality iff `P(x) Q(x) = 0` for all `x`; (c) for `0 < lam1 <= lam2 <= 1`, `lam1 < 1`:
   `chi2(Q||P_lam2) <= ((1-lam2)/(1-lam1)) chi2(Q||P_lam1)`; (d) if `P > 0`,
   `chi2(Q||P_lam) <= (1-lam) chi2(Q||P)`.
   Lean: `active_anchoring_chi2_collapse`.
8. **Clipped weights (Ionides 2008, Truncated Importance Sampling).** For `P > 0`,
   `0 <= l <= B`, `M > 0`, `w_M = min(Q/P, M)`: `0 <= E_Q l - E_P[w_M l] <= (B/(4M)) (1 + chi2(Q||P))`
   and `Var_P(w_M l) <= E_P[(w_M l)^2] <= B^2 M`. No attainment is claimed.
   Lean: `clipped_iw_bias_variance_tradeoff`.
9. **Envelope hierarchy.** For `P > 0`, `l in [a,b]`: `|E_Q l - E_P l| <= (b-a) TV <= (b-a) sqrt(KL(Q||P)/2)`
   and `|E_Q l - E_P l| <= sqrt(Var_P l) sqrt(chi2) <= ((b-a)/2) sqrt(chi2)`.
   Lean: `shift_envelope_hierarchy`.

## Proofs

1. Write `E_Q l - E_P l = sum (Q-P)(l - m)` with `m = (a+b)/2`; `|l - m| <= (b-a)/2` and
   `sum |Q-P| = 2 TV`. For `l*`, `(Q-P)(l*-m) = |Q-P|(b-a)/2` pointwise.
2. Direct computation: `sum P (Q/P) l = sum Q l`, etc.; `Var_P(w l) = E_Q[w l^2] - (E_Q l)^2`
   and `E_Q[w l^2] = E_Q[(w-1) l^2] + E_Q l^2`. `E_P w^2 = 1 + chi2`.
3(a). Triangle inequality `|h - f_Q| <= |h - h*| + |h* - f_Q|` under `Q`; apply Result 1 with
`l = |h - h*| in [0,1]`; then `|h - h*| <= |h - f_P| + |f_P - h*|` under `P`. (b) Result 1 with
`l = |h - f_P|`. (c) Pointwise `min(P,Q)|f_P - f_Q| <= P|h - f_P| + Q|h - f_Q|`, with equality
for the stated `h`. (d) Take `f = 0` and `h = l*` of Result 1 with `a=0`, `b=1`.
4. Triangle inequality for disagreement probabilities (`g != g''` implies `g != g'` or `g' != g''`):
`eps_Q(h) <= Q(h != h*) + eps_Q(h*)`; `Q(h != h*) <= P(h != h*) + (1/2) d_HΔH` by definition of the
maximum; `P(h != h*) <= eps_P(h) + eps_P(h*)`. Add.
5. `l(y) - l(x)` integrated against the coupling. The explicit coupling is
   `pi(x,y) = min(P(x),Q(x))[x=y] + (P(x)-Q(x))_+ (Q(y)-P(y))_+ / TV`.
6. Weighted-average (Pythagorean) identity, expanded pointwise. 7. Perspective convexity of
`(u,v) -> v^2/u` and the identity `chi2 = sum q^2/p - 1`. 8. `(w - M)_+ <= w^2/(4M)` from
`(w - 2M)^2 >= 0`, and `w_M^2 <= M w`. 9. Results 1, Pinsker (`TV <= sqrt(KL/2)`), Cauchy-Schwarz,
and Popoviciu (`Var <= (b-a)^2/4`).

## Novelty and prior work

Status: **mixed**, with almost everything known.
- Known: Result 1 (total variation as a supremum over bounded functions; standard); Result 2
  (Kish 1965; Cortes, Mansour, Mohri 2010); Result 3(a),(b) (Ben-David et al. 2010, Theorem 1
  in a weaker/other form, see above); Result 4 (Ben-David et al. 2010, Lemma 3 and proof of
  Theorem 2); Result 5 (Villani 2009, Kantorovich-Rubinstein duality; the coupling `pi*` is the
  maximal coupling); Result 6 is the weighted-mean decomposition of a second moment (the same
  algebra as the law of total variance); Result 7 (Hesterberg 1995 for the mixture and the
  weight bound `Q/P_lam <= 1/lam`); Result 8 (Ionides 2008, truncation); Result 9 (Pinsker
  1964, Cauchy-Schwarz, Popoviciu).
- Possibly new as stated, all elementary: the concept-drift floor of 3(c) with its attaining
  `h`, the attainment statement 3(d), the contraction 7(c), and the `1/(4M)` form in Result 8.
  Search record (2026-12-06): arXiv API queries (domain adaptation / joint error / concept shift;
  defensive mixture / chi-squared) returned no matching titles; one web search (standard mode)
  on the concept-drift joint-risk floor found Zhao, Tachet des Combes, Zhang and Gordon,
  "On Learning Invariant Representation for Domain Adaptation" (arXiv:1901.09453), which proves
  related information-theoretic lower bounds on the joint source+target error under label-marginal
  shift. Their bound is of a different form; the pointwise `min(P,Q)|f_P - f_Q|` floor with an
  attaining `h` was not located elsewhere. The search may be incomplete.
Corrections to an earlier version: the theorem formerly labelled "Ben-David" was a TV triangle
inequality (Result 3); the genuine bound is Result 4. "Sharp constant 1" is now only claimed
where Result 3(d) proves attainment. "4x tighter than Markov" and the MSE-optimal clipping
threshold were removed (not proved).

## Verification

Lean: `formal/Formal/Stats/DistributionShift.lean` (imports `Divergence`, `GoodhartBounds`); see
FORMALIZATION.md. Python (`solved/distribution_shift.py`, `tests/test_distribution_shift.py`):
exact-Fraction checks plus brute-force oracles: TV as a maximum over all events and all `0/1`
losses; attainment in 3(d); exhaustive verification of Result 4 over all labelings and random
finite classes on a 3-point space; the concept-drift floor by exhaustive minimisation over
integer-valued `h`; the anchoring cap and clipped bias bound computed directly from definitions.

## Scope and limitations

- Finite spaces only; all risks are exact expectations, not empirical risks or generalization
  bounds (no VC or sampling term).
- Result 4 is the one-sided bound with `0-1` risk and deterministic labelling functions; the
  `d_HΔH` version for stochastic labels and the empirical estimate are not formalized.
- Results 5-9 are upper bounds; tightness is claimed only where "attained" or "equality" appears.

## References

- Ben-David et al., "A theory of learning from different domains", Mach. Learn. 79 (2010), doi:10.1007/s10994-009-5152-4.
- Cortes, Mansour, Mohri, "Learning Bounds for Importance Weighting", NeurIPS 2010.
- Hesterberg, "Weighted Average Importance Sampling and Defensive Mixture Distributions", Technometrics 37 (1995), doi:10.1080/00401706.1995.10484303.
- Ionides, "Truncated Importance Sampling", J. Comput. Graph. Statist. 17 (2008), doi:10.1198/106186008X320456.
- Villani, "Optimal Transport", Springer 2009, doi:10.1007/978-3-540-71050-9.
- Kish, "Survey sampling" (1965), https://openlibrary.org/works/OL2512606W; Pinsker 1964, https://openlibrary.org/works/OL160665W.
