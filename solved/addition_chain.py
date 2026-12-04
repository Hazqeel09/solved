"""Exact integer and numerical oracles for addition chains and SLP degree bounds."""

from __future__ import annotations

import math
from typing import Sequence


def verify_addition_chain(chain: Sequence[int]) -> bool:
    """Check whether chain starts at 1 and each step sums two earlier entries."""
    if not chain or chain[0] != 1:
        return False
    for k in range(1, len(chain)):
        prev = chain[:k]
        if not any(prev[i] + prev[j] == chain[k] for i in range(k) for j in range(i, k)):
            return False
    return True


def min_addition_chain_lower_bound(target_n: int) -> int:
    """Return exact ceil(log2(target_n)) lower bound on addition-chain length."""
    if target_n < 1:
        raise ValueError("target_n must be >= 1")
    if target_n == 1:
        return 0
    return (target_n - 1).bit_length()


def binary_addition_chain(target_n: int) -> list[int]:
    """Construct a valid double-and-add binary addition chain ending at target_n."""
    if target_n < 1:
        raise ValueError("target_n must be >= 1")
    bits = bin(target_n)[2:]
    chain = [1]
    val = 1
    for b in bits[1:]:
        val *= 2
        chain.append(val)
        if b == "1":
            val += 1
            chain.append(val)
    return chain


def log2_real_bound(target_n: int) -> float:
    """Return real log2(target_n) lower bound."""
    if target_n < 1:
        raise ValueError("target_n must be >= 1")
    return math.log(float(target_n)) / math.log(2.0)
