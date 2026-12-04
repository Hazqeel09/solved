# Coding-Theoretic Singleton, Plotkin, Hamming, and Gilbert-Varshamov Barriers

## Problem and Prior Work

Fundamental combinatorial limits on error-correcting codes—sphere-packing (Hamming 1950, [doi:10.1002/j.1538-7305.1950.tb00463.x](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x)), MDS rate ceilings (Singleton 1964, [doi:10.1109/TIT.1964.1053661](https://doi.org/10.1109/TIT.1964.1053661)), Plotkin's high-distance bound, and Gilbert-Varshamov covering existence—govern discrete coding capacity.

## Main Theorems

1. **Exact Singleton Bound**: For $q$-ary length-$n$ code $C$ of minimum distance $1 \le d \le n$, projection onto the first $n - d + 1$ coordinates is injective on $C$, proving $|C| \le q^{n - d + 1}$.
2. **Exact Binary Plotkin Bound**: For binary code $C$ with $2d > n$, double-counting ordered pairs over coordinates proves $(2d - n)|C| \le 2d$ and $|C| \le 2d/(2d - n)$.
3. **Hamming Sphere-Packing Bound**: Pairwise disjoint balls of volume $\ge V$ in a space of size $Q$ enforce $|C| V \le Q$.
4. **Gilbert-Varshamov Covering Bound**: A maximal code whose balls of volume $\le V$ cover the ambient space obeys $Q \le |C| V$.
5. **Unique Decoding Radius**: In any metric space with minimum distance $d > 2t$, no received point lies within $t$ of two distinct codewords.

## Verification

Formalized in [CodingBounds.lean](../../formal/Formal/Stats/CodingBounds.lean) and tested in [coding_bounds.py](../../solved/coding_bounds.py) and [test_coding_bounds.py](../../tests/test_coding_bounds.py).
