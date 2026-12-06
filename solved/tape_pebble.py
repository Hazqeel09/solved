"""Register need of binary expression trees (Ershov / Strahler number) and elementary accounting.

A tree is a nested tuple: the string ``"L"`` is a leaf and ``(left, right)`` is an internal node.
``pebble_number_bruteforce`` solves the black pebble game with sliding (recomputation allowed)
exactly by breadth-first search over pebble configurations, independently of the closed-form
recursion in ``strahler_label``.
"""

from __future__ import annotations

from collections import deque
from fractions import Fraction
from typing import Sequence, Union

Tree = Union[str, tuple]


def _check_tree(tree: Tree) -> None:
    if tree == "L":
        return
    if not (isinstance(tree, tuple) and len(tree) == 2):
        raise ValueError("a tree is 'L' or a pair (left, right)")
    _check_tree(tree[0])
    _check_tree(tree[1])


def strahler_label(tree: Tree) -> int:
    """Ershov/Strahler number: leaf 1; node = a + 1 if both children have label a, else max."""
    _check_tree(tree)
    if tree == "L":
        return 1
    a, b = strahler_label(tree[0]), strahler_label(tree[1])
    return a + 1 if a == b else max(a, b)


def complete_tree(height: int) -> Tree:
    """Complete binary tree of the given height (``2**height`` leaves)."""
    if height < 0:
        raise ValueError("height must be nonnegative")
    return "L" if height == 0 else (complete_tree(height - 1), complete_tree(height - 1))


def left_comb(extra_leaves: int) -> Tree:
    """Left comb with ``extra_leaves + 1`` leaves."""
    if extra_leaves < 0:
        raise ValueError("extra_leaves must be nonnegative")
    tree: Tree = "L"
    for _ in range(extra_leaves):
        tree = (tree, "L")
    return tree


def strahler_complete_binary(height: int) -> int:
    """Strahler number of the complete binary tree of the given height (equals height + 1)."""
    return strahler_label(complete_tree(height))


def all_trees(num_leaves: int) -> list[Tree]:
    """All binary trees with exactly ``num_leaves`` leaves (Catalan(num_leaves - 1) of them)."""
    if num_leaves < 1:
        raise ValueError("num_leaves must be at least 1")
    if num_leaves == 1:
        return ["L"]
    out: list[Tree] = []
    for k in range(1, num_leaves):
        for left in all_trees(k):
            for right in all_trees(num_leaves - k):
                out.append((left, right))
    return out


def _index_nodes(tree: Tree) -> tuple[list[tuple[int, int] | None], int]:
    """Post-order numbering: returns children (None for leaves) and the root index."""
    children: list[tuple[int, int] | None] = []

    def visit(t: Tree) -> int:
        if t == "L":
            children.append(None)
            return len(children) - 1
        left = visit(t[0])
        right = visit(t[1])
        children.append((left, right))
        return len(children) - 1

    root = visit(tree)
    return children, root


def can_pebble_root(tree: Tree, k: int) -> bool:
    """Whether the root can be pebbled using at most ``k`` pebbles at any time.

    Moves (black pebble game with sliding, recomputation allowed): place a pebble on a leaf;
    place a pebble on an internal node whose two children are pebbled, optionally removing one
    of those children's pebbles in the same move; remove any pebble. Every configuration along
    the way has at most ``k`` pebbles. Exact breadth-first search over all configurations.
    """
    _check_tree(tree)
    if k < 0:
        raise ValueError("k must be nonnegative")
    children, root = _index_nodes(tree)
    n = len(children)
    start = 0
    seen = {start}
    queue = deque([start])
    while queue:
        cfg = queue.popleft()
        if cfg >> root & 1:
            return True
        nxt: list[int] = []
        for v in range(n):
            bit = 1 << v
            if cfg & bit:
                nxt.append(cfg & ~bit)  # remove
                continue
            kids = children[v]
            if kids is None:
                nxt.append(cfg | bit)
            else:
                lb, rb = 1 << kids[0], 1 << kids[1]
                if cfg & lb and cfg & rb:
                    nxt.extend((cfg | bit, (cfg & ~lb) | bit, (cfg & ~rb) | bit))
        for new in nxt:
            if new not in seen and new.bit_count() <= k:
                seen.add(new)
                queue.append(new)
    return False


def pebble_number_bruteforce(tree: Tree) -> int:
    """Least ``k`` such that the root can be pebbled with at most ``k`` pebbles (exact BFS)."""
    k = 1
    while not can_pebble_root(tree, k):
        k += 1
    return k


def cut_memory_lower_bound(sizes: Sequence[Fraction]) -> tuple[Fraction, Fraction]:
    """Return (len * min size, total size) for live buffer sizes; the first is a floor."""
    if not sizes:
        raise ValueError("sizes must be nonempty")
    if any(s <= 0 for s in sizes):
        raise ValueError("all sizes must be positive")
    return Fraction(len(sizes), 1) * min(sizes), sum(sizes, Fraction(0, 1))


def checkpoint_cost_exact(total_steps: int, checkpoints: int) -> Fraction:
    """Two-level checkpoint cost ``M + T / M`` (memory plus recomputed steps), exactly."""
    if total_steps <= 0 or checkpoints <= 0:
        raise ValueError("total_steps and checkpoints must be positive")
    return Fraction(checkpoints) + Fraction(total_steps, checkpoints)


def checkpoint_cost_above_amgm_floor(total_steps: int, checkpoints: int) -> bool:
    """Exact certificate of ``M + T/M >= 2*sqrt(T)``: ``(M^2 + T)^2 >= 4*T*M^2`` in integers."""
    if total_steps <= 0 or checkpoints <= 0:
        raise ValueError("total_steps and checkpoints must be positive")
    return (checkpoints * checkpoints + total_steps) ** 2 >= 4 * total_steps * checkpoints**2


def copy_discard_occupancy(initial: int, allocs: int, copies: int, discards: int) -> int:
    """Return the net live slot count ``L0 + n_alloc + n_copy - n_disc``."""
    if min(initial, allocs, copies, discards) < 0:
        raise ValueError("counts must be nonnegative")
    return initial + allocs + copies - discards
