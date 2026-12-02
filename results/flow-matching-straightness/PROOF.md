# Flow-Matching Straightness, Benamou–Brenier Action, Reflow Contraction, and CFM Equivalence

## Problem Statement

Establish five exact optimal-transport and flow-matching theorems:

1. **Discrete Benamou–Brenier Kinetic Action Floor.** For $N \ge 1$ trajectory increments $v_k \in E$ with net displacement $D = \sum_k v_k$ and mean increment $\bar v = N^{-1} D$, $N \sum_k \|v_k\|^2 = \|D\|^2 + N \sum_k \|v_k - \bar v\|^2 \ge \|D\|^2$, minimized uniquely by straight constant-velocity trajectories.
2. **Rectified Flow Kinetic-Energy Contraction.** For conditional displacements $v_i$ with weights $w_i \ge 0$ ($\sum w_i = 1$) and conditional mean $\bar v = \sum w_i v_i$, $\sum w_i \|v_i\|^2 = \|\bar v\|^2 + \sum w_i \|v_i - \bar v\|^2 \ge \|\bar v\|^2$.
3. **1-Step vs. $N$-Step Euler Integration Straightness Bound.** $\|N^{-1}\sum_k v_k - v_0\| \le N^{-1}\sum_k \|v_k - v_0\|$, vanishing identically for straight constant-velocity flows.
4. **1D Non-Crossing Monotone Coupling Strict Optimality.** For $x_0 < x_1$ and $y_0 < y_1$, crossing incurs exact quadratic penalty $2(x_1 - x_0)(y_1 - y_0) > 0$.
5. **Conditional vs. Marginal Flow-Matching Objective Equivalence.** For any field $u$, $\sum w_i \|u - v_i\|^2 = \|u - \bar v\|^2 + \sum w_i \|v_i - \bar v\|^2$, proving identical global minimizer $u^* = \bar v$.

## Literature Context

- J.-D. Benamou and Y. Brenier (2000), *A computational fluid mechanics solution to the Monge–Kantorovich mass transfer problem*, Numerische Mathematik 84(3):375–393, <https://doi.org/10.1007/s002110050002>.

## Verification

- Lean 4.34.1 / Mathlib formalization: [FlowMatching.lean](../../formal/Formal/Physics/FlowMatching.lean) (see [FORMALIZATION.md](FORMALIZATION.md)).
- Oracle: [flow_matching.py](../../solved/flow_matching.py); tests: [test_flow_matching.py](../../tests/test_flow_matching.py).
