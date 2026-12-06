# Holdout statistics: inverse-variance blending, public/private split variance, sub-Gaussian selection bias, leakage, and update counts

## Setting

- **Blending and splits.** Estimates of a common quantity are independent and unbiased, with variances `σ²/n_cv`, `σ²/n_pub`, `σ²/n_priv` (`σ² > 0`, sizes `> 0`; real-valued sizes are allowed).
- **Selection bias.** `Ω` is a finite set with probability weights `w` (`w ≥ 0`, `Σ w = 1`). `X_0, …, X_{M-1}` are real random variables on it (`M ≥ 1`), standing for the holdout-minus-true score deviation of `M` candidate submissions. Dependence among the `X_j` is allowed.
  - **Modelling assumption (a hypothesis in Lean, not derived):** each `X_j` is sub-Gaussian with variance proxy `v > 0`, i.e. `E exp(r X_j) ≤ exp(r² v/2)` for all `r ≥ 0`. For `n` holdout samples with losses in an interval of length `L`, Hoeffding's lemma gives `v = L²/(4n)` for a *fixed* candidate when the `n` holdout samples are independent; for the bound to apply to the *selected* candidate the `M` candidates must be fixed before the holdout is used (non-adaptive selection).
- **Leakage.** A fraction `ρ ∈ (0,1]` of out-of-fold rows have expected loss `L_leak`, the rest `L_true`, with `L_leak < L_true` (two-population mixture model, assumed).
- **Updates.** A reported best score sequence `f(0), f(1), …` in `[0, B]` that drops by at least `η > 0` at each of the first `k` updates.

## Results

1. (Cochran 1954; inverse-variance weighting.) With `V(w) = w² σ²/n_cv + (1-w)² σ²/n_pub` and `w* = n_cv/(n_cv + n_pub)`: `V(w) = V(w*) + σ²(1/n_cv + 1/n_pub)(w - w*)²`, `V(w*) = σ²/(n_cv + n_pub)`, `V(w*)` is strictly below `σ²/n_cv` and `σ²/n_pub`, and `V(w) = V(w*)` only for `w = w*`. Lean: `Formal.Stats.LeaderboardFit.cv_pub_inv_var_opt`, `Formal.Stats.LeaderboardFit.cv_pub_unique_min`.
2. (Elementary; AM–HM.) `σ²(1/n_pub + 1/n_priv)` exceeds `σ²/n_pub` and `σ²/n_priv`, is at least `4σ²/(n_pub + n_priv)`, with equality when `n_pub = n_priv`. Lean: `Formal.Stats.LeaderboardFit.public_private_shakeup`, `Formal.Stats.LeaderboardFit.shakeup_floor_attained`.
3. (Maximal inequality for sub-Gaussian variables; see Boucheron, Lugosi and Massart 2013, Ch. 2; proof below.) Under the sub-Gaussian modelling assumption, for `M` variables on a finite probability space:
   a. `E max_j X_j ≤ √(2 v ln M)`. Lean: `Formal.Stats.LeaderboardFit.max_subgaussian_expectation`.
   b. For every `t ≥ 0`, `P(max_j X_j ≥ t) ≤ M exp(-t²/(2v))`. Lean: `Formal.Stats.LeaderboardFit.max_subgaussian_tail`.
   c. With `v = σ²/n`: `E max_j X_j ≤ σ √(2 ln M / n)`, and `E max_j X_j < ε` whenever `M < exp(n ε²/(2σ²))`. Lean: `Formal.Stats.LeaderboardFit.selection_bias_lt`.
   d. Pure algebra: for `σ, n, ε > 0` and `M ≥ 1`, `σ√(2 ln M/n) < ε ↔ M < exp(n ε²/(2σ²))`. Lean: `Formal.Stats.LeaderboardFit.probe_ceiling_threshold_iff`.
4. (Elementary arithmetic of the mixture model.) The reported loss `(1-ρ) L_true + ρ L_leak` understates `L_true` by `ρ(L_true - L_leak) > 0`. Lean: `Formal.Stats.LeaderboardFit.oof_leakage_bias_lb`. This is a one-line identity given the assumed model; it says nothing about how large `L_true - L_leak` is in practice.
5. (Counting argument.) If `f(i+1) ≤ f(i) - η` for `i < k`, `0 ≤ f(i)` and `f(0) ≤ B`, then `k ≤ B/η`. Lean: `Formal.Stats.LeaderboardFit.ladder_update_count_le`.

## Proofs

1. Expanding the square gives the completion-of-squares identity (`field_simp; ring`). Uniqueness: the coefficient `σ²(1/n_cv + 1/n_pub)` is positive, so the square term vanishes only at `w*`. Strictness: `σ²/(n_cv+n_pub) < σ²/n_cv` because `n_cv + n_pub > n_cv`.
2. `σ²(1/a + 1/b) = σ²(a+b)/(ab)` and `4ab ≤ (a+b)²`; equality when `a = b` is direct substitution.
3. (a) For `s > 0` let `E = E max_j X_j`. By Jensen (`exp` convex, finite weights), `exp(sE) ≤ E exp(s max_j X_j) ≤ Σ_j E exp(s X_j) ≤ M exp(s² v/2)` (using `exp(s max) = exp(s X_j)` for the maximising `j`, a term of the sum). Taking logs: `sE ≤ ln M + s² v/2` for all `s > 0`. If `E ≤ 0` the claim is trivial; otherwise take `s = E/v` to get `E²/(2v) ≤ ln M`, i.e. `E ≤ √(2 v ln M)`. This also covers `M = 1` (bound `0`).
   (b) For `s = t/v ≥ 0`, `1[max ≥ t] ≤ exp(s(max - t)) ≤ Σ_j exp(s(X_j - t))`; taking expectations, `≤ M exp(s²v/2 - st) = M exp(-t²/(2v))`.
   (c) Substitute `v = σ²/n` and `√(2(σ²/n) ln M) = σ√(2 ln M/n)`; combine with (d).
   (d) Square both sides (all quantities nonnegative) and use that `exp` and `ln` are strictly increasing.
4. `ring`.
5. By induction `f(m) ≤ f(0) - mη` for `m ≤ k`; with `f(k) ≥ 0` this gives `kη ≤ B`.

## Novelty and prior work

Known. Result 1 is classical inverse-variance weighting (Cochran 1954). Result 2 is AM–HM. Result 3 is the standard maximal inequality for sub-Gaussian variables (Boucheron, Lugosi and Massart 2013, Ch. 2) specialised to variance proxy `σ²/n`. Results 4 and 5 are elementary arithmetic. The entry's contribution is a checked formalization over a finite probability space, not new mathematics.

Related work that this entry does **not** formalize or reproduce: the Ladder mechanism and its accuracy guarantee (Blum and Hardt 2015, arXiv:1502.04585) and the reusable-holdout mechanism (Dwork et al. 2015, Science 349:636, DOI 10.1126/science.aaa9375; Dwork et al. 2015, arXiv:1411.2664). Result 3 concerns a fixed set of `M` candidates chosen independently of the holdout; it gives no bound for adaptively chosen submissions, which is the setting of those papers. Result 5 is only the counting step for a score sequence that must drop by `η`.

## Verification

- Lean: `formal/Formal/Stats/LeaderboardFit.lean`. See [FORMALIZATION.md](FORMALIZATION.md).
- Python: `tests/test_leaderboard_fit.py` against `solved/leaderboard_fit.py`. Independent oracles:
  - blend and split variances by enumerating all outcomes of small ±1 samples (exact `Fraction`s), including strict-minimiser grids and the equal-split case;
  - the expected maximum of `M` i.i.d. Rademacher variables by enumerating all `2^M` sign vectors, compared with `√(2 ln M)` by interval arithmetic (`M` up to `10^4`; `M = 1` is the equality case);
  - threshold equivalence on random rational data with interval-arithmetic thresholds;
  - leakage by averaging an explicit list of row losses; update counts by explicit attaining sequences.

## Python-checked remarks (not Lean statements, not Results)

- Equality `σ²(1/n_pub + 1/n_priv) = 4σ²/(n_pub + n_priv)` holds only if `n_pub = n_priv` (the "if" direction is Lean; "only if" is checked exhaustively on small cases).
- The count `⌊B/η⌋` is attained by `f(i) = B - iη`.
- No equality case of 3a is claimed (for `M = 1` the bound is `0`, which holds only for mean-zero variables; the hypothesis allows e.g. `X ≡ -1`).

## Scope and limitations

- Sub-Gaussianity of the candidate deviations is assumed, not derived. No adaptivity is covered. Nothing about Dwork et al. or the Ladder's accuracy is proved.
- Result 3 is an upper bound; no lower bound on selection bias is claimed.
- Result 2's use of "irreducible" in older text is dropped: the quantity is the variance of a difference of two independent estimates and is *not* a statement about leaderboard rank changes.
