# Formal statement correspondence

All six theorems of [PROOF.md](PROOF.md) are formalized in the Lean 4.34.1 / Mathlib project
`formal/` in
[`formal/Formal/Biophysics/NonequilibriumResponse.lean`](../../formal/Formal/Biophysics/NonequilibriumResponse.lean).

| Mathematical object or theorem | Lean definition or theorem |
|---|---|
| Rank-1 steady-state observable $r(s)$ and exact derivative $r'(s)$ | `Solved.Biophysics.Noneq.rank1Resp`, `rank1Resp_hasDerivAt` |
| Theorem 1: exact finite-perturbation nonlinear odds-ratio ceiling $r(cs)(1-r(s)) \le ((1+ut)/(u+t))^2 r(s)(1-r(cs))$ | `Solved.Biophysics.Noneq.nonlinear_odds_ratio_bound` |
| Theorem 2(1): strict dominance over integrated OGH linear response $\Delta\tanh(\mathcal{F}/4)$ and $\min(\Delta, \mathcal{F})$ | `Solved.Biophysics.Noneq.nonlinear_tighter_than_linear` |
| Theorem 2(2): exact two-tanh occupancy-shift ceiling $|r(cs)-r(s)| \le \tanh(|\ln c|/4)\tanh(\mathcal{F}/4)$ | `Solved.Biophysics.Noneq.nonlinear_occupancy_shift` |
| Theorem 2(3): exact simultaneous attainment witness $(u, ut, t, 1)$ | `Solved.Biophysics.Noneq.nonlinear_bounds_attained` |
| Theorem 3: infinitesimal Owen–Gingrich–Horowitz bound $|s r'(s)| \le r(s)(1-r(s))\tanh(\mathcal{F}/4) \le \frac{1}{4}\tanh(\mathcal{F}/4)$ | `Solved.Biophysics.Noneq.infinitesimal_ogh_bound` |
| Theorem 4: multi-edge sequential composition law (odds ratio and occupancy shift) | `Solved.Biophysics.Noneq.multi_edge_composition` |
| Theorem 5: kinetic impossibility $\sqrt{R_{\mathrm{req}}} < u$ and minimum cycle affinity $\mathcal{F} \ge 2\ln\frac{u\sqrt{R_{\mathrm{req}}}-1}{u-\sqrt{R_{\mathrm{req}}}}$ | `Solved.Biophysics.Noneq.min_affinity_for_switch` |
| Theorem 6(1): continuous-time Markov $N$-ring constant net flux & master-equation stationarity | `Solved.Biophysics.Noneq.ring_steady_state` |
| Theorem 6(2): continuous-time Markov $N$-ring exact cycle-affinity partition inequality | `Solved.Biophysics.Noneq.ring_cycle_affinity_ratio` |
| Theorem 6(3): end-to-end Markov $N$-ring nonlinear odds-ratio and two-tanh occupancy-shift theorem | `Solved.Biophysics.Noneq.ring_nonlinear_response` |

Every registered theorem is checked by `#guard_msgs` in
[`formal/FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean) to depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit`, or
`native_decide`.

**Outside this formalization.** For continuous-time Markov $N$-rings ($N \ge 2$), the connection from the microscopic master equation to the rank-1 tree partition and cycle-affinity bound is proved completely inside Lean (`ring_steady_state`, `ring_cycle_affinity_ratio`, `ring_nonlinear_response`). The extension of the cycle-affinity partition inequality $e^{-\mathcal{F}} a_0 b_1 \le a_1 b_0 \le e^{\mathcal{F}} a_0 b_1$ to arbitrary multicyclic Markov graphs is cited from Hill (1966), Schnakenberg (1976), and Owen–Gingrich–Horowitz (2020). Decimal table values are verified in Python.
