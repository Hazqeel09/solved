# Proper scoring rules, Brier calibration decomposition, log-loss clipping, ECE sandwich, and temperature scaling

## Setting

- Binary events. A forecaster reports `p ∈ [0,1]` for an event of true probability `q ∈ [0,1]`. Brier loss `(p - y)²`; log loss `-(y ln p + (1-y) ln(1-p))`; expectations over `y ~ Bernoulli(q)`.
- **Binned calibration (Murphy–Sanders form).** `B` bins with weights `w_b ≥ 0`; in bin `b` every forecast equals `p_b` and the empirical event rate is `q_b ∈ [0,1]`. `Σ_b w_b(q_b(1-p_b)² + (1-q_b)p_b²)` is the mean Brier score over all rows when `w_b` is the fraction of rows in bin `b` and `q_b` the fraction of events in it (checked by the Python tests; in Lean `q_b` is a parameter).
- **ECE.** For bin weights summing to `1` and bin errors `e_b ∈ [0,1]` (typically `e_b = |q_b - p_b|`): `ECE = Σ w_b e_b` and `Cal₂ = Σ w_b e_b²`, the reliability term of the Brier decomposition when `e_b = |q_b - p_b|`.
- **Clipping.** `0 < ε < 1/2`; predictions clipped to `[ε, 1-ε]`.
- **Temperature.** `T > 0` rescales logits `z ↦ z/T`.

## Results

1. (Brier 1950; Sanders 1963, "On subjective probability forecasting"; Murphy 1973, "A new vector partition of the probability score"; DeGroot and Fienberg 1983, "The comparison and evaluation of forecasters".) For all real weights `w_b ≥ 0` and `q_b, p_b`: `Σ w_b(q_b(1-p_b)² + (1-q_b)p_b²) = Σ w_b q_b(1-q_b) + Σ w_b(q_b - p_b)²`, so the binned Brier loss is at least the refinement term `Σ w_b q_b(1-q_b)`, and strictly greater if some bin with `w_b > 0` has `p_b ≠ q_b`. Lean: `Formal.Stats.ProperScoring.brier_calib_refine`, `Formal.Stats.ProperScoring.brier_calib_strict`.
   - This is the two-term calibration–refinement partition of the Brier score for bin-constant forecasts. The three-term Murphy form (reliability − resolution + uncertainty) is the same identity after splitting `Σ w_b q_b(1-q_b)` as uncertainty minus resolution; that split is not stated.
2. (Brier 1950; Gneiting and Raftery 2007, §3.) The expected Brier loss `q(1-p)² + (1-q)p² = q(1-q) + (q-p)²` is minimised exactly at `p = q`, i.e. Brier is strictly proper, for every real `q` and `p`. Lean: `Formal.Stats.ProperScoring.brier_strict_prop`.
3. (Gibbs inequality; Gneiting and Raftery 2007, §3, log score.) For `q, p ∈ (0,1)`, `H(q,p) = -(q ln p + (1-q) ln(1-p)) ≥ H(q,q)`, with equality iff `p = q`; i.e. log loss is strictly proper. Lean: `Formal.Stats.ProperScoring.log_loss_strict_prop`. The endpoint cases `q ∈ {0,1}` are not covered.
4. (Elementary.) For `0 < ε < 1/2` and `ε ≤ p ≤ 1-ε`: `-ln p ≤ ln(1/ε)`, `-ln(1-p) ≤ ln(1/ε)`, and `-ln(1-ε) ≤ ε/(1-ε)`. So clipping caps log loss at `ln(1/ε)` and the loss on a certain event predicted at `1-ε` is at most `ε/(1-ε)`. Lean: `Formal.Stats.ProperScoring.eps_clip_regret_ceil`.  The claim concerns only the loss, not the effect of clipping on average performance.
5. (Jensen; elementary.) For weights `w_b ≥ 0` summing to `1` and `e_b ∈ [0,1]`: `ECE² ≤ Cal₂ ≤ ECE`. Lean: `Formal.Stats.ProperScoring.ece_brier_sandwich`; for bin errors `|q_b - p_b|` with `q_b, p_b ∈ [0,1]` and `Cal₂ = Σ w_b(q_b-p_b)²`: `Formal.Stats.ProperScoring.ece_brier_sandwich_rates`.
6. (Elementary; the use for calibration is Guo et al. 2017.) For `T > 0`: `z₁ < z₂ ↔ z₁/T < z₂/T` and `z₂/T - z₁/T = (z₂ - z₁)/T`. So temperature scaling does not change the ordering of logits, and rescales margins by `1/T`. Lean: `Formal.Stats.ProperScoring.temp_scale_rank_invar`. The statement is for two real logits; it does not mention softmax or AUROC.

## Proofs

1. Pointwise `q(1-p)² + (1-q)p² = q(1-q) + (q-p)²` (`ring`); sum with weights. Strictness: one summand `w_{b₀}(q_{b₀}-p_{b₀})² > 0` is bounded by the nonnegative sum of such terms.
2. The identity in 1 with one bin; `(q - p)² = 0` iff `p = q`.
3. `H(q,p) - H(q,q) = -(q ln(p/q) + (1-q)ln((1-p)/(1-q)))`. Use `ln x ≤ x - 1` with equality iff `x = 1`: `q ln(p/q) + (1-q) ln((1-p)/(1-q)) ≤ (p - q) + (q - p) = 0`; equality forces `p/q = 1`.
4. `ε ≤ p ≤ 1-ε` gives `ε ≤ p` and `ε ≤ 1-p`, so `-ln p, -ln(1-p) ≤ -ln ε = ln(1/ε)`. And `ln(1/(1-ε)) ≤ 1/(1-ε) - 1 = ε/(1-ε)`.
5. `Cal₂ - ECE² = Σ w_b(e_b - ECE)² ≥ 0` (variance); `e_b² ≤ e_b` on `[0,1]`.
6. Dividing by `T > 0` preserves strict order.

## Novelty and prior work

Known. Results 1–3 are classical (Brier 1950; Sanders 1963; Murphy 1973; Gneiting and Raftery 2007). Result 5 is the Jensen/variance argument behind the standard bounds relating expected calibration error to squared calibration error (the quantities are as used by Guo et al. 2017 for ECE); result 6 is elementary and its calibration use is from Guo et al. 2017. This entry is a formalization; it makes no novelty claim and no claim about the quality of ECE as a calibration measure (binning dependence is not addressed).

## Verification

- Lean: `formal/Formal/Stats/ProperScoring.lean`. See [FORMALIZATION.md](FORMALIZATION.md).
- Python: `tests/test_proper_scoring.py` against `solved/proper_scoring.py`. Independent oracles:
  - the Brier decomposition checked against the row-level mean squared error of explicit synthetic outcome data (random bins, fixed seed), not against the decomposition formula;
  - Brier strict propriety on an exact rational grid, including `q ∈ {0,1}`;
  - log-loss propriety with interval arithmetic (`mpmath.iv`), rigorous strict positivity for `p ≠ q`;
  - clipping bounds by interval arithmetic, with the endpoint cases;
  - ECE sandwich on random exact weights/errors and the two equality cases; zero-weight bins;
  - temperature scaling on random exact logits; non-positive `T` rejected.

## Python-checked remarks (not Lean statements, not Results)

- The clipping cap is attained at `p = ε` or `p = 1-ε` (`-ln ε = ln(1/ε)`).
- Consequence not in Lean: scores that are strictly increasing functions of the logit (e.g. top-1 choice, AUROC) are unchanged by temperature scaling with `T > 0`.
- ECE sandwich equality: `ECE² = Cal₂` when all `e_b` are equal, `Cal₂ = ECE` when every `e_b ∈ {0,1}`.

## Scope and limitations

- Binary outcomes and finite bins only. `q_b` is a parameter in Lean; the identification with the empirical rate of a dataset is tested, not formalized.
- ECE and Brier reliability are properties of the chosen binning; nothing is claimed about their estimation error or consistency.
- No claim about log-loss clipping improving or harming accuracy.
