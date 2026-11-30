# Combinatorial Group Testing, Dorfman & Ungar Phase Transitions, and Disjunct Decoding

## Problem Statement and Prior Literature

Pooled screening (group testing) compresses experimental assay budgets by testing pools of items simultaneously, but obeys sharp information-theoretic counting floors, exact prevalence phase transitions beyond which pooling cannot beat individual testing, and physical dilution ceilings.

Primary foundations in the literature include:
- **Two-stage pooled testing:** Dorfman (1943), *The Detection of Defective Members of Large Populations*, Ann. Math. Stat. 14(4):436–440 ([DOI:10.1214/aoms/1177731363](https://doi.org/10.1214/aoms/1177731363)).
- **Universal adaptive group-testing cutoff:** Ungar (1960), *The Cutoff Point for Group Testing*, Commun. Pure Appl. Math. 13(1):49–54 ([DOI:10.1002/cpa.3160130105](https://doi.org/10.1002/cpa.3160130105)).
- **Non-adaptive $d$-disjunct superimposed codes:** Kautz and Singleton (1964), *Nonrandom Binary Superimposed Codes*, IEEE Trans. Inf. Theory 10(4):363–377 ([DOI:10.1109/TIT.1964.1053689](https://doi.org/10.1109/TIT.1964.1053689)).

### What Is Proved Here (Exact Combinatorial Bounds and Phase Transitions)

Every claim below is machine-checked from first principles in Lean 4.34.1 / Mathlib with zero `sorry`s and standard axioms only (`[propext, Classical.choice, Quot.sound]`):

1. **Exact Information-Theoretic Counting & Shannon Bit Lower Bound (`info_counting_lower_bound`):**
   Any deterministic zero-error scheme identifying $d$-element defective subsets of $\{1, \dots, n\}$ using $T$ binary tests satisfies $\binom{n}{d} \le 2^T$ and $\log_2 \binom{n}{d} \le T$.

2. **Exact Dorfman Two-Stage Pooling Cutoff & $k = 3$ Integer Optimality (`dorfman_cutoff_threshold`):**
   For expected tests per item $E(k, p) = \frac{1}{k} + 1 - (1 - p)^k$ ($k \ge 2, p \in (0, 1)$), the universal integer power law $k^3 \le 3^k$ ($\forall k \ge 2$) proves that whenever $(1 - p)^3 \le 1/3$ ($p \ge 1 - 3^{-1/3} \approx 0.3066$), **no** two-stage pool size $k \ge 2$ can achieve $E(k, p) < 1$, whereas below the wall $k = 3$ strictly beats individual testing.

3. **Ungar Golden-Ratio Adaptive Cutoff & Strict Separation from Dorfman (`ungar_golden_ratio_wall`):**
   Exact 2-item adaptive pooling cost $1 + 3p - p^2$ beats individual testing ($2$) **if and only if** $p < p_U = \frac{3 - \sqrt{5}}{2} \approx 0.3820$. Moreover, $(1 - p_U)^3 = \sqrt{5} - 2 < 1/3$, establishing a strict separation between the Dorfman and Ungar thresholds; explicitly at $p = 1/3$, **every** Dorfman pool $k \ge 2$ fails ($E(k, 1/3) \ge 1$) while adaptive pooling strictly wins ($17/9 < 2$).

4. **Exact One-Round $d$-Disjunct Decoding Soundness (`disjunct_exact_decoding`):**
   For any $d$-disjunct binary pooling matrix $M \in \{0, 1\}^{T \times n}$, the simple one-round Boolean OR-decoder recovers **every** defective set $S$ with $|S| \le d$ with zero error, forcing $\binom{n}{d} \le 2^T$ and $\log_2 \binom{n}{d} \le T$.

5. **Dilution-Constrained Pooling Floor (`dilution_constrained_pooling`):**
   When pooling $k$ specimens dilutes signal $S_{\min}$ to $S_{\min}/k \ge \theta$ ($k \le k_{\max} \le S_{\min}/\theta$), Dorfman cost is bounded below by $E(k, p) \ge \frac{1}{k_{\max}} + p$, capping speedup strictly below $\min(k_{\max}, 1/p)$.

## Verification

- **Lean 4.34.1 / Mathlib:** All five theorems are formally verified in [`Formal/Stats/GroupTesting.lean`](../../formal/Formal/Stats/GroupTesting.lean) and audited in [`FormalTests/Axioms.lean`](../../formal/FormalTests/Axioms.lean).
- **Exact rational certificates & unit tests:** Implemented in [`solved/combinatorial_pooling.py`](../../solved/combinatorial_pooling.py) and tested in [`tests/test_combinatorial_pooling.py`](../../tests/test_combinatorial_pooling.py).
