# Sterbenz Subtraction, Boldo-Melquiond Round-to-Odd, and Quantization Margins

## Problem and Prior Work

Correctly rounded floating-point arithmetic relies on Sterbenz's exact fixed-exponent subtraction lemma and Boldo-Melquiond rounding to odd to eliminate double-rounding midpoint ties (Boldo & Melquiond 2008, [doi:10.1109/TC.2007.70819](https://doi.org/10.1109/TC.2007.70819)).

## Main Theorems

1. **Exact Dyadic Sterbenz Subtraction**: For $x = m u$, $y = n u$ ($u > 0, y \ge 0$) with $y/2 \le x \le 2y$, $x - y = (m - n)u$ is exact on the grid with $|x - y| \le y$ and $|m - n| \le n$.
2. **Round-to-Odd Midpoint-Tie Immunity**: No odd integer $2k + 1$ equals any even integer $2m$, so $(2k + 1)u \neq (2m)u$ for every $u > 0$.
3. **2-Delta Argmax Margin Preservation**: If $|q_i - z_i| \le \delta$ for all $i$ and $z_i + 2\delta < z_{i^*}$ for all $i \neq i^*$, then $q_i < q_{i^*}$ for all $i \neq i^*$.
4. **Round-to-Nearest Half-ULP Ceiling**: For $u > 0$ and $k = \lfloor x/u + 1/2 \rfloor$, $|x - ku| \le u/2$.
5. **Cancellation Condition-Number Blow-Up**: Whenever $x + y \neq 0$, $(|x| + |y|)/|x + y| \ge 1$, and $|x + y| \le \varepsilon(|x| + |y|)$ enforces condition number $\ge 1/\varepsilon$.

## Verification

Formalized in [FloatRoundOdd.lean](../../formal/Formal/Stats/FloatRoundOdd.lean) and tested in [float_round_odd.py](../../solved/float_round_odd.py) and [test_float_round_odd.py](../../tests/test_float_round_odd.py).
