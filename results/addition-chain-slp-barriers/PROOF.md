# Addition-Chain Complexity and Straight-Line Program Degree Barriers

## Problem and Prior Work

Minimum-length addition chains (Brauer 1939, [doi:10.1090/S0002-9904-1939-07068-7](https://doi.org/10.1090/S0002-9904-1939-07068-7)) and straight-line algebraic circuits obey exact exponential doubling ceilings that govern circuit-depth lower floors.

## Main Theorems

1. **Addition-Chain Doubling Cap**: Every addition chain starting at $a_0 = 1$ obeys $a_k \le 2^k$.
2. **Logarithmic Length Lower Floor**: Computing $a_L = N \ge 1$ requires $L \ge \ln N / \ln 2$.
3. **Binary Method Upper Bound**: For $2^m \le N$, the double-and-add ceiling $2m$ satisfies $2m \le 2 \ln N / \ln 2$.
4. **Non-Power-of-Two Extra-Step Wall**: Any target $N > 2^m$ forces $L \ge m + 1$.
5. **SLP Multiplicative Degree Doubling**: Starting from degree $d_0 = 1$, every step $d_{k+1} \le d_i + d_j$ ($i, j \le k$) obeys $d_k \le 2^k$.

## Verification

Formalized in [AdditionChain.lean](../../formal/Formal/Stats/AdditionChain.lean) and tested in [addition_chain.py](../../solved/addition_chain.py) and [test_addition_chain.py](../../tests/test_addition_chain.py).
