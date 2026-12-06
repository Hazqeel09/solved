# Opinion pools over finite outcomes: Brier ambiguity, logarithmic and linear pool KL identities, prior-shift recalibration

## Setting

- Finite outcome set `X`. Predictors `P_1,…,P_M` are probability vectors with `P_m(x) > 0`. Weights `w_m` with `Σ w_m = 1` (`w_m ≥ 0`, strictly positive where stated). `Q` is any probability vector (the "truth").
- Linear pool `P_lin = Σ w_m P_m`. Geometric weights `G(x) = Π_m P_m(x)^{w_m}`, affinity `Z_w = Σ_x G(x)`, `C_w = −ln Z_w`, logarithmic pool `P_log = G/Z_w`, AM–GM log-ratio `δ(x) = ln(P_lin(x)/G(x)) ≥ 0`.
- Expected Brier score `B(Q,R) = Σ_x Q(x)(1 − 2R(x)) + Σ_x R(x)²` (equal to `E_{y∼Q} Σ_x (1[x=y] − R(x))²`).
- `JSD_w = Σ w_m KL(P_m‖P_lin)`, `H` Shannon entropy, `H(w) = −Σ w_m ln w_m`.
- Prior shift: class-conditional likelihood ratio `L > 0` fixed; `p(π, L) = πL/(πL + 1 − π)`. Invariance of `L` under the shift (label shift) is a modelling assumption.

## Results

All results here are classical or elementary consequences of classical identities.

1. (Brier 1950; Gneiting–Raftery 2007, Section 3; Krogh–Vedelsby 1995.) `Formal.Stats.Consensus.brier_ambiguity_and_propriety`. `B(Q,R) − B(Q,Q) = Σ (Q−R)² ≥ 0` with equality iff `R = Q`; and `B(Q,P_lin) = Σ w_m B(Q,P_m) − Σ w_m Σ_x (P_m(x) − P_lin(x))²`.
2. (Abbas 2009; Heskes 1998.) `Formal.Stats.Consensus.logpool_chernoff_ambiguity`. `0 < Z_w ≤ 1`; `KL(Q‖P_log) = Σ w_m KL(Q‖P_m) − C_w ≤ Σ w_m KL(Q‖P_m)`; `Σ w_m KL(P_log‖P_m) = C_w`; `C_w ≤ Σ w_m KL(Q‖P_m)`.
3. (Elementary combination of the two decompositions; compare Abbas 2009.) `Formal.Stats.Consensus.linpool_vs_logpool_exact_gap`. `δ ≥ 0`; `KL(Q‖P_lin) − KL(Q‖P_log) = C_w − Σ Q δ`; `KL(P_log‖P_lin) ≤ C_w ≤ Σ P_lin δ`; `KL(P_log‖P_lin) + KL(P_lin‖P_log) = Σ P_lin δ − Σ P_log δ`. Consequence (not a separate theorem): `P_log` has strictly smaller KL to `Q` iff `Σ Qδ < C_w`.
4. (Lin 1991, Thm 4 for the ceiling; Abbas 2009 for the centroid.) `Formal.Stats.Consensus.linpool_jsd_centroid_ceiling`: for `w_m > 0` and positive `R`, `Σ w_m KL(P_m‖R) = JSD_w + KL(P_lin‖R)`, `JSD_w = H(P_lin) − Σ w_m H(P_m) ≥ 0`, and `JSD_w ≤ H(w)`.
5. `Formal.Stats.Consensus.pool_centroid_unique`: for `w_m > 0`: among probability vectors `Q`, `Σ w_m KL(Q‖P_m) = C_w` iff `Q = P_log` (so `P_log` is the unique minimiser of the forward-KL average, with minimum `C_w`); among positive probability vectors `R`, `Σ w_m KL(P_m‖R) = JSD_w` iff `R = P_lin` (unique reverse-KL minimiser).
6. (Saerens–Latinne–Decaestecker 2002.) `Formal.Stats.Consensus.bayes_prior_shift_logit_law`. For `π₀,π₁ ∈ (0,1)`, `L, L' > 0`: `logit p(π₁,L) = logit p(π₀,L) + ln(π₁(1−π₀)/(π₀(1−π₁)))`, and `p(π₀,L) < p(π₀,L') ↔ p(π₁,L) < p(π₁,L')`.

## Proofs

1. Expand `B(Q,R) − B(Q,Q) = Σ(R² − 2QR + Q²)`. Equality case: a sum of squares vanishes iff each term does. For the ambiguity identity apply the bias–variance identity `Σ w_m (a_m − ā)² = Σ w_m a_m² − ā²` coordinatewise (`a_m = P_m(x)`, `ā = P_lin(x)`).
2. Weighted AM–GM gives `G ≤ P_lin` pointwise, so `Z_w ≤ Σ P_lin = 1`. Taking logs, `ln P_log(x) = Σ w_m ln P_m(x) − ln Z_w`, so `KL(Q‖P_log) = Σ w_m KL(Q‖P_m) − C_w`; taking `Q = P_log` gives `Σ w_m KL(P_log‖P_m) = C_w` (as `KL(P_log‖P_log) = 0`). The inequality `C_w ≤ avg KL` follows from `KL(Q‖P_log) ≥ 0` (Gibbs).
3. `KL(Q‖P_lin) − KL(Q‖P_log) = Σ Q ln(P_log/P_lin) = Σ Q(−δ − ln Z_w) = −ΣQδ + C_w`. Taking `Q = P_log` gives `KL(P_log‖P_lin) = C_w − ΣP_logδ ≤ C_w`; `Q = P_lin` gives `−KL(P_lin‖P_log) = C_w − ΣP_linδ`, i.e. `C_w ≤ ΣP_linδ`. Adding the two gives the Jeffreys identity.
4. Insert `ln(P_m/R) = ln(P_m/P_lin) + ln(P_lin/R)` and sum with weights. `JSD_w = H(P_lin) − Σ w_m H(P_m)` follows by expanding `KL(P_m‖P_lin)` and summing. `JSD_w ≤ H(w)`: `KL(P_m‖P_lin) ≤ −ln w_m` because `P_lin ≥ w_m P_m`.
5. By Results 2 and 4 the averages equal `C_w + KL(Q‖P_log)` and `JSD_w + KL(P_lin‖R)`. `KL(a‖b) = 0` iff `a = b` for probability vectors: by Pinsker (`2 TV² ≤ KL`, in `Divergence.lean`) `TV = 0`.
6. `odds p(π,L) = (π/(1−π)) L`; take logs. Monotonicity: `p(π,L) < p(π,L') ⟺ π(1−π)(L'−L) > 0`.

## Novelty and prior work

Every result is classical or an elementary combination of classical identities; the entry is a machine-checked finite-space re-derivation. Result 3 combines the two decompositions of Abbas (2009); I did not locate it stated in exactly this form and make no priority claim. The earlier text of this entry listed a "what is new" item for Result 3; that is withdrawn. Novelty: known.

## Verification

- Lean: `Formal.Stats.Consensus` (imports `Formal.Stats.Divergence`).
- Python (`solved/consensus_scoring.py`, `tests/test_consensus_scoring.py`): exact Brier check against the definition by enumeration over outcomes; ambiguity decomposition in exact rationals; pool identities in floats computed from definitions; grid search confirming the centroid minima; the JSD ceiling approached from below as supports separate (two predictors); Bayes' rule computed from scratch on finite class-conditionals and compared with the exact odds recalibration; ranking invariance.

## Scope and limitations

- Finite outcome sets and strictly positive predictors only. `JSD_w ≤ H(w)` is not claimed to be attained: for `M ≥ 2` and positive `P_m` it is expected to be strict (not formalized); it is approached as supports separate (tested numerically); the equality case for disjoint supports is outside the formalized hypotheses.
- Which pool is better for a given `Q` is decided by the sign of `C_w − ΣQδ`; no general dominance is claimed.
- Label shift (fixed `L`) is assumed in Result 6.
