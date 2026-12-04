# Minimax Weak Duality, Cyclic RPS Nash, 2x2 Saddle Points, and Replicator KL

## Problem and Prior Work

Strategic equilibrium theory (Nash 1950, [doi:10.1073/pnas.36.1.48](https://doi.org/10.1073/pnas.36.1.48)) establishes exact minimax duality, cyclic non-transitive mixed-strategy solutions, and KL-Lyapunov conservation under zero-sum replicator dynamics.

## Main Theorems

1. **Weak Minimax Inequality**: Pointwise bounds $m(x) \le f(x, y) \le M(y)$ enforce $m(x) \le M(y)$ for all $(x, y)$.
2. **Cyclic 3x3 RPS Nash vs. Pure Exploitability**: Uniform $(1/3, 1/3, 1/3)$ guarantees exact value $0$ against every opponent mix, whereas every pure strategy suffers $-1$ against its cyclic counter.
3. **2x2 Asymmetric Zero-Sum Saddle**: For $A = \begin{pmatrix} a & -b \\ -c & d \end{pmatrix}$ ($a,b,c,d > 0$), $p^* = (c+d)/D$, $q^* = (b+d)/D$ equalize payoff to $v^* = (ad - bc)/D$.
4. **Nash Exploitability Rigidity**: Total exploitability $(\mathrm{br}_1 - u_1) + (\mathrm{br}_2 - u_2) \ge 0$, vanishing iff both players have zero unilateral regret.
5. **Replicator KL-Lyapunov Conservation**: At an interior zero-sum Nash equilibrium $p^*$, $-\sum_i p_i^* (f_i - \sum_j p_j f_j) = 0$ identically.

## Verification

Formalized in [NashMinimax.lean](../../formal/Formal/Stats/NashMinimax.lean) and tested in [nash_minimax.py](../../solved/nash_minimax.py) and [test_nash_minimax.py](../../tests/test_nash_minimax.py).
