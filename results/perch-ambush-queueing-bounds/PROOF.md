# Erlang-B blocking probability: recursion and monotonicity, with elementary perch-queue algebra

## Setting

For an integer `n ≥ 0` (servers) and a real offered load `a > 0`, the Erlang-B blocking probability of the M/M/n/n loss system is defined by the textbook formula

`B(n,a) = (a^n / n!) / Σ_{k=0}^{n} a^k / k!`.

The perch-and-ambush story (a perched agent that intercepts targets arriving at a localized attractor) is motivation only; no application claim is made. All real variables below are real numbers with the stated sign hypotheses.

## Results

1. **Recursion** (Kleinrock, *Queueing Systems, Vol. I: Theory*, Wiley, 1975, Sec. 3.7; the Erlang-B formula is due to A. K. Erlang, "Solution of some problems in the theory of probabilities of significance in automatic telephone exchanges", *Elektroteknikeren* 13, 1917 (English translation in *Post Office Electrical Engineers' Journal* 10, 1917-18); no specific page for the recursion is claimed for Erlang). For `a > 0` and `n ≥ 0`: `B(0,a) = 1` and `B(n+1,a) = a·B(n,a) / (n+1 + a·B(n,a))`. Lean: `Formal.Stats.PerchQueue.erlangB_zero`, `Formal.Stats.PerchQueue.erlangB_succ`.
2. **Monotone in servers** (Jagerman 1974). For `a > 0`, `n ≥ 0`: `0 < B(n+1,a) < B(n,a)`. Lean: `Formal.Stats.PerchQueue.erlangB_strictAnti` (positivity: `Formal.Stats.PerchQueue.erlangB_pos`).
3. **Monotone in load** (Jagerman 1974). For `n ≥ 1` and `0 < a < b`: `B(n,a) < B(n,b)`. For `n = 0` the function is constant 1, so `n ≥ 1` is needed. Lean: `Formal.Stats.PerchQueue.erlangB_strictMono_load` (stated for `n+1` servers).
4. **Small cases derived from the definition.** `B(1,a) = a/(1+a)` and `B(2,a) = (a²/2)/(1+a+a²/2)`; together with Result 2 this gives `B(2,a) < B(1,a) < 1`. Lean: `Formal.Stats.PerchQueue.erlangB_one`, `Formal.Stats.PerchQueue.erlangB_two`.
5. **Elementary algebra (kept from the earlier version, relabelled; no novelty claimed).**
   - (a) Duty cycle: for `P_fly > 0`, `P_idle < P_fly`, `ρ < 1`: `(ρP_fly + (1-ρ)P_idle)/P_fly < 1`. Lean: `Formal.Stats.PerchQueue.perch_energy_reduction`.
   - (b) Rate threshold: for positive `E, N, λ, P_chg, E_s`: `E/P_chg ≤ N/λ ⟺ λ ≤ N P_chg/E`, and `E = N E_s ⟹ N P_chg/E = P_chg/E_s`. Lean: `Formal.Stats.PerchQueue.alternating_zero_block`.
   - (c) For `Pe > 0`: `1 < G < 1+Pe` and `Pe < G` where `G = Pe/(1-e^{-Pe})`. Strict inequality bounds only; no sharpness is claimed. Lean: `Formal.Stats.PerchQueue.peclet_flux_concentration`.
   - (d) Rearrangement: `N·(P_fly T_s) ≤ (1-η)E ⟺ N ≤ (1-η)E/(P_fly T_s)` for `P_fly, T_s > 0`. Lean: `Formal.Stats.PerchQueue.ambush_sortie_capacity`.

## Proofs

**1.** Let `t_n = a^n/n!` and `S_n = Σ_{k≤n} t_k`, so `B(n,a) = t_n/S_n`, `t_{n+1} = a t_n/(n+1)` and `S_{n+1} = S_n + t_{n+1}`. Then `a B(n)/(n+1+aB(n)) = a t_n/((n+1)S_n + a t_n) = t_{n+1}/(S_n + t_{n+1}) = B(n+1)`. `B(0) = 1/1`.

**2.** Put `J_n = 1/B(n)`. By 1, `J_0 = 1` and `J_{n+1} = 1 + ((n+1)/a) J_n`. Claim `J_n < J_{n+1}` for all `n`. For `n = 0`: `J_1 = 1 + 1/a > 1`. If `J_n < J_{n+1}` (and `J_n > 0`) then `J_{n+2} - J_{n+1} = ((n+2) J_{n+1} - (n+1) J_n)/a > 0`. Hence `B` strictly decreases.

**3.** For `0 < a < b` and `J_n(a)` as above, show `J_{n+1}(b) < J_{n+1}(a)` by induction: for `n = 0`, `1 + 1/b < 1 + 1/a`; for the step, `J_{n+2}(b) = 1 + ((n+2)/b) J_{n+1}(b) < 1 + ((n+2)/a) J_{n+1}(a)` since `(n+2)/b < (n+2)/a` and `0 < J_{n+1}(b) < J_{n+1}(a)`. Take reciprocals.

**4.** `B(1) = a·1/(1+a·1)`; `B(2) = a B(1)/(2 + aB(1))` simplifies to the stated form.

**5.** Direct algebra: (a) divide by `P_fly` and use `P_idle/P_fly < 1`; (b) cross-multiplication with positive denominators; (c) `1 - Pe < e^{-Pe}` and `1 + Pe < e^{Pe}` (strict for `Pe ≠ 0`), and `0 < 1 - e^{-Pe} < 1`; (d) `le_div_iff` for a positive denominator.

## Novelty and prior work

Everything in Results 1-4 is classical: the formula is Erlang (1917, as cited in Result 1) and the recursion is in Kleinrock (1975, Sec. 3.7); monotonicity in load and servers and further structure are in Jagerman (1974); convexity of `B` in `n` is Messerli (1972) and Jagerman (1974); convexity/concavity in the arrival rate is Harel (1990); convexity in the number of servers at constant utilization is Harel (2011). Results 5 are elementary. `novelty` = **known**; the entry is a re-derivation and formalization from the defining formula. Search record (2026-12-06, search may be incomplete): Crossref bibliographic queries for the Erlang-B literature above; web search for formal proofs of Erlang-B in Lean/Coq/Isabelle/GitHub (none found); arXiv API query `all:"Erlang B" AND all:Lean` (no relevant result); grep of Mathlib for `erlang` (no hits). The existence of a machine-checked proof elsewhere is therefore unknown, and no priority claim is made.

## Verification

Lean module `formal/Formal/Stats/PerchQueue.lean`. Python `solved/perch_queue.py` and `tests/test_perch_queue.py`: exact `Fraction` Erlang-B from the definition and from the recursion; an independent oracle that solves the M/M/n/n global balance equations by exact Gaussian elimination; monotonicity checked on grids and random cases (fixed seed); `n = 0` boundary; a discrete-event loss-system simulation (statistical sanity check, not a certificate); input validation.

## Scope and limitations

Not formalized: convexity of `B` in `n` (Messerli 1972; Jagerman 1974), any statement about convexity in `a` (Harel 1990; note `B` is not convex in `a` for large load), real-valued server counts, and the derivation of the Erlang-B formula as the stationary blocking probability of the M/M/n/n chain (the formula is the definition here). Péclet drift-diffusion and battery energy statements are elementary algebra and are not derived from a physical model.
