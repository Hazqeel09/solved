# Mixture-of-Experts Load-Balancing Floors, Capacity Token-Drop Bounds, and Routing Collapse

## Problem Statement

Establish five exact sparse-routing and mixture-of-experts capacity theorems:

1. **Switch-Transformer Auxiliary Load-Balancing Variance Identity.** For $E \ge 1$ experts and routing simplex $f \in \Delta_E$, $L_{\mathrm{aux}} = E \sum_i f_i^2 = 1 + E \sum_i (f_i - 1/E)^2 \in [1, E]$, uniquely minimized at uniform routing $f_i = 1/E$.
2. **Capacity-Factor Token-Drop Lower Bounds.** Total dropped fraction $D = \sum_i \max(0, f_i - C/E)$ obeys $D \ge \max(0, f_j - C/E)$ for every expert $j$ and $D \ge 1 - C$ globally.
3. **Sparse Top-$k$ Active FLOPs Speedup Ratio.** Activating $k$ of $E$ experts ($1 \le k \le E$) yields speedup $E/k \ge 1$, strictly exceeding $1$ if and only if $k < E$.
4. **Routing Collapse Rényi-2 Collision Lower Floor.** For $E \ge 2$ experts and dominant expert mass $p_j$, $\sum_i p_i^2 \ge p_j^2 + (1 - p_j)^2/(E - 1)$, sharply bounding effective active expert count $N_{\mathrm{eff}} = (\sum_i p_i^2)^{-1}$.
5. **Top-$k$ Tail Truncation Exact $L^1$ Shift.** Retaining active subset $S$ with tail mass $\tau = 1 - \sum_{i \in S} p_i < 1$ and renormalizing incurs exact $L^1$ shift $\sum_i |\tilde p_i - p_i| = 2\tau$.

## Literature Context

- W. Fedus, B. Zoph, and N. Shazeer (2022), *Switch Transformers: Scaling to Trillion Parameter Models with Simple and Efficient Sparsity*, <https://arxiv.org/abs/2101.03961>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [MoERouting.lean](../../formal/Formal/Stats/MoERouting.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [moe_routing.py](../../solved/moe_routing.py); tests: [test_moe_routing.py](../../tests/test_moe_routing.py).
