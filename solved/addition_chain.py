"""Exact integer oracles for addition chains, the binary method and SLP degrees.

The original repository line on addition-multiplication chains lives in ``solved/`` and
``lean/``; this module only covers classical addition chains (Knuth, TAOCP vol. 2, 4.6.3).
"""

from __future__ import annotations

from typing import Sequence


def verify_addition_chain(chain: Sequence[int]) -> bool:
    """Check that ``chain[0] == 1`` and each later entry is a sum of two earlier entries
    (the same entry may be used twice)."""
    if not chain or chain[0] != 1:
        return False
    for k in range(1, len(chain)):
        prev = chain[:k]
        if not any(prev[i] + prev[j] == chain[k] for i in range(k) for j in range(i, k)):
            return False
    return True


def ceil_log2(target_n: int) -> int:
    """Exact ``ceil(log2(n))`` for ``n >= 1`` (lower bound on the chain length)."""
    if target_n < 1:
        raise ValueError("target_n must be >= 1")
    return (target_n - 1).bit_length()


def binary_addition_chain(target_n: int) -> list[int]:
    """Left-to-right binary method chain; length (number of steps) is
    ``floor(log2 n) + popcount(n) - 1``."""
    if target_n < 1:
        raise ValueError("target_n must be >= 1")
    chain = [1]
    val = 1
    for bit in bin(target_n)[3:]:
        val *= 2
        chain.append(val)
        if bit == "1":
            val += 1
            chain.append(val)
    return chain


def binary_method_length(target_n: int) -> int:
    """``floor(log2 n) + popcount(n) - 1`` for ``n >= 1``."""
    if target_n < 1:
        raise ValueError("target_n must be >= 1")
    return target_n.bit_length() - 1 + bin(target_n).count("1") - 1


def optimal_chain_length(target_n: int) -> int:
    """Exact ``l(n)`` by iterative-deepening search over strictly increasing chains."""
    if target_n < 1:
        raise ValueError("target_n must be >= 1")
    if target_n == 1:
        return 0

    def dfs(chain: list[int], depth: int, limit: int) -> bool:
        last = chain[-1]
        if last == target_n:
            return True
        if depth == limit or last << (limit - depth) < target_n:
            return False
        cands = {
            chain[i] + chain[j]
            for i in range(len(chain))
            for j in range(i, len(chain))
            if last < chain[i] + chain[j] <= target_n
        }
        for c in sorted(cands, reverse=True):
            chain.append(c)
            if dfs(chain, depth + 1, limit):
                chain.pop()
                return True
            chain.pop()
        return False

    limit = ceil_log2(target_n)
    while not dfs([1], 0, limit):
        limit += 1
    return limit


def poly_mul(p: Sequence[int], q: Sequence[int]) -> list[int]:
    """Product of integer coefficient lists (lowest degree first)."""
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_add(p: Sequence[int], q: Sequence[int]) -> list[int]:
    """Sum of integer coefficient lists."""
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def poly_degree(p: Sequence[int]) -> int:
    """Degree of a coefficient list (``-1`` for the zero polynomial)."""
    for i in range(len(p) - 1, -1, -1):
        if p[i] != 0:
            return i
    return -1


def slp_polynomials(program: Sequence[tuple[str, int, int]]) -> list[list[int]]:
    """Evaluate a straight-line program over ``Z[x]``: node 0 is ``x``; each step
    ``(op, i, j)`` with ``op`` in ``add``, ``sub``, ``mul`` refers to earlier nodes."""
    nodes: list[list[int]] = [[0, 1]]
    for op, i, j in program:
        if not (0 <= i < len(nodes) and 0 <= j < len(nodes)):
            raise ValueError("step refers to a later node")
        a, b = nodes[i], nodes[j]
        if op == "add":
            nodes.append(poly_add(a, b))
        elif op == "sub":
            nodes.append(poly_add(a, [-c for c in b]))
        elif op == "mul":
            nodes.append(poly_mul(a, b))
        else:
            raise ValueError("unknown op")
    return nodes
