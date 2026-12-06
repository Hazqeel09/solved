# Little's law on a finite sample path, and the algebra of the Pollaczek-Khinchine, Kingman and speed-up formulas

## Setting

**Part A (sample-path Little's law).**  A *finite trace* is `m` customers with arrival times `a_i` and departure times `d_i` (`i = 1..m`) and a horizon `T ≥ 0`, with `0 ≤ a_i ≤ d_i ≤ T`.  Customer `i` is in the system during `[a_i, d_i)`.  The number in system is `N(t) = Σ_i 𝟙_{[a_i, d_i)}(t)`.  Define the time-average number in system `L = (1/T)∫₀ᵀ N(t) dt`, the arrival rate `λ = m/T`, and the mean sojourn time `W = (1/m) Σ_i (d_i − a_i)`.  The hypothesis `d_i ≤ T` (the system is empty at time `T`, and at time 0) is essential.

**Part B (formulas).**  For utilisation `ρ ∈ (0,1)`, mean service time `E[S] > 0` and squared coefficient of variation `c_s² ≥ 0` of service, **define**

* `pkWait(ρ, E[S], c_s²) = ρ E[S] (1 + c_s²) / (2(1 − ρ))` (the Pollaczek-Khinchine closed form);
* `kingmanApprox(ρ, c_a², c_s², E[S]) = (ρ/(1−ρ)) · ((c_a² + c_s²)/2) · E[S]` (Kingman's heavy-traffic approximation for G/G/1).

These are **definitions of closed-form expressions**.  No M/G/1 or G/G/1 stochastic model is constructed, so no theorem here says that the mean waiting time *of a queue* equals `pkWait`; Result 2 shows `pkWait` solves a pair of mean-value equations that are **modelling assumptions** (below), and Results 3 are properties of the formulas.

**Modelling assumptions (hypotheses of Result 2 only).**  With arrival rate `λ`, `ρ = λE[S] < 1`, mean queueing delay `W_q` and mean number waiting `L_q`:
(MV1) `L_q = λ W_q` (Little's law applied to the waiting line);
(MV2) `W_q = L_q E[S] + λ E[S²]/2`, the mean-value equation: an arriving customer waits for the `L_q` customers ahead (each `E[S]`, by PASTA the arrival sees the time-average `L_q`) plus the residual service of the customer in service, with mean `ρ · E[S²]/(2E[S]) = λ E[S²]/2`.
These are not derived from a probability model here.  We write `E[S²] = E[S]²(1 + c_s²)`.

## Results

1. **Little's law on a finite trace** (Little 1961 for the stochastic statement; the sample-path form is Stidham 1974 / El-Taha–Stidham 1999).
   For `0 ≤ T`, `0 ≤ a_i ≤ d_i ≤ T`: `∫₀ᵀ N(t) dt = Σ_i (d_i − a_i)` (`littles_law_finite_trace`).  Consequently, for `m > 0`, `T > 0`: `L = λ W` exactly (`little_time_average`).
2. **Mean-value derivation of P-K** (Harchol-Balter, *Performance Modeling and Design of Computer Systems*, ch. 23).
   If `λ E[S] < 1`, (MV1) and (MV2) hold (with `E[S²] = E[S]²(1+c_s²)`), then `W_q = pkWait(λE[S], E[S], c_s²)` (`pkWait_of_mean_value`).
3. **Properties of the formulas.**
   (a) For `0 < ρ < 1`, `E[S] > 0`, `c₁ < c₂`: `pkWait(ρ,E[S],0) = ½ pkWait(ρ,E[S],1)` and `pkWait(ρ,E[S],c₁) < pkWait(ρ,E[S],c₂)` (`pk_md1_vs_mm1_half`).  (With the interpretations `c_s² = 0` for M/D/1 and `c_s² = 1` for M/M/1 this is the familiar "M/D/1 waits half as long as M/M/1" *for the formula*.)
   (b) With `E[S] = 1/μ`: `pkWait(ρ, 1/μ, 1) = ρ/(μ(1−ρ))`, the M/M/1 queueing-delay formula (`pkWait_mm1`).
   (c) If `0 < ρ < 1`, `E[S] > 0`, `c_s² ≥ 0` and `1 − ρ ≤ ε`, then `pkWait ≥ ρ E[S](1 + c_s²)/(2ε)` (`heavy_traffic_blow`).
   (d) For `k > 1`: `pkWait(ρ, E[S]/k, c_s²) = pkWait(ρ, E[S], c_s²)/k < pkWait(ρ, E[S], c_s²)` (`pkWait_speedup`): a `k`-times-faster single server at equal utilisation divides the formula by `k`.  This is *not* a statement about M/M/k.
   (e) For `0 < ρ₁ < ρ₂ < 1`, `c_{a1}² < c_{a2}²`, `c_a1² + c_s² > 0`, `E[S] > 0`: `kingmanApprox(ρ₁,c_{a1}²) < kingmanApprox(ρ₁,c_{a2}²)` and `kingmanApprox(ρ₁,c_{a1}²) < kingmanApprox(ρ₂,c_{a1}²)` (`kingmanApprox_mono`).

## Proofs

**1.** `∫₀ᵀ 𝟙_{[a,d)} = d − a` for `0 ≤ a ≤ d ≤ T`: the intersection of `[a,d)` with `(0,T]` contains `(a,d)` and is contained in `[a,d]`, both of Lebesgue measure `d − a`.  Linearity of the integral over the finite sum gives `∫N = Σ(d_i − a_i)`.  Then `L = (1/T) Σ(d_i − a_i) = (m/T) · ((1/m)Σ(d_i − a_i)) = λ W`.

**2.** Substitute (MV1) in (MV2): `W_q = λ W_q E[S] + λE[S]²(1+c_s²)/2`, so `W_q (1 − ρ) = λE[S]²(1+c_s²)/2 = ρE[S](1+c_s²)/2` and, as `1 − ρ > 0`, `W_q = ρE[S](1+c_s²)/(2(1−ρ))`.

**3(a).** `pkWait(ρ,E,0) = ρE/(2(1−ρ))` and `pkWait(ρ,E,1) = ρE/(1−ρ)`; `pkWait` is a positive multiple of `1 + c_s²`.  **(b)** direct substitution.  **(c)** `1 − ρ ≤ ε` gives `2(1−ρ) ≤ 2ε` and the numerator is nonnegative.  **(d)** `pkWait` is linear in `E[S]`.  **(e)** `ρ ↦ ρ/(1−ρ)` is strictly increasing on `(0,1)` and `(c_a² + c_s²)/2 > 0`.

## Novelty and prior work

Known.  Part A: Little 1961; Stidham 1974 ("A last word on L = λW") proves the sample-path version; the finite-trace area identity is elementary.  Part B: the P-K formula and its mean-value derivation are textbook (Harchol-Balter, ch. 23); Kingman 1961 and 1962 (heavy-traffic approximation).  Nothing here is new.  Search record (2026-12-06): `grep -i` over Mathlib for "Little's law", "Pollaczek", "queue" finds none; a web/arXiv/GitHub search for Lean formalizations of Little's law or P-K was brief and may be incomplete.

## Verification

Lean module `formal/Formal/Stats/QueueTraffic.lean`.  `tests/test_queue_traffic.py` checks: (i) the identity `∫N = Σ(d−a)` against an *independent exact event sweep* over sorted arrival/departure events on random traces (Fractions), including edge cases and the necessity of `d_i ≤ T`; (ii) `pkWait` against the exact solution of the 2×2 linear mean-value system by elimination; (iii) the M/D/1 = ½ M/M/1, heavy-traffic, speed-up and Kingman monotonicity statements in exact arithmetic, and that Kingman with `c_a² = 1` coincides with P-K; (iv) a seeded Lindley-recursion simulation of M/M/1 and M/D/1 compared with the formula — **a non-certificate sanity check, not evidence for any theorem**; the simulated FIFO trace also satisfies the exact Little identity.

## Scope and limitations

* Little's law is proved only on finite deterministic traces that start and end empty; the stochastic statement `L = λW` for stationary ergodic queues is not formalized.
* The Pollaczek-Khinchine formula is **not proved to be the mean waiting time of an M/G/1 queue**; the embedded Markov chain / PASTA / residual-life argument is not formalized.  Result 2 is conditional on (MV1)-(MV2).
* The Kingman formula is an approximation (Kingman 1962 also proves rigorous inequalities of related form; they are not what is formalized here); no claim about G/G/1 queues is made, only monotonicity of the expression.
* The original catalogue statement "stability `ρ < 1 ⇔ λ < 1/E[S]`" was algebra (`λE[S] < 1 ⇔ λ < 1/E[S]`) and is dropped; the "exact factor-`k` pooling" claim is replaced by Result 3(d), which does not compare an M/M/k with `k` separate queues.
