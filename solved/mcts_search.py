"""Oracles for UCB1 on a finite reward table, fail-soft alpha-beta on game trees, and two
elementary bounds (discounted rollout tail, verifier Bayes lift).

UCB1 here is the bandit algorithm of Auer, Cesa-Bianchi and Fischer (2002), run on a fixed table of
rewards (`table[j][s]` is the reward of the `s`-th pull of arm `j`), so every run is deterministic.
There is no tree search (no UCT). Index comparisons use `mpmath` at 50 digits and are a
non-certificate computation, except `good_event_certified`, which uses interval arithmetic.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction

from mpmath import iv, mp
from mpmath.libmp import to_rational

from .mpmath_scope import iv_workdps

NEG_INF = -math.inf
POS_INF = math.inf


def ucb_suboptimal_pull_ceiling(c: Fraction, log_t: Fraction, gap: Fraction) -> Fraction:
    """Threshold 4 c^2 L / Delta^2 of the algebraic step `ucb_subopt_pull_cap` (L = ln t scale)."""
    if c <= 0 or log_t < 0 or gap <= 0:
        raise ValueError("require c > 0, log_t >= 0, gap > 0")
    return 4 * c * c * log_t / (gap * gap)


def bandit_pseudo_regret(pulls: Sequence[Fraction], means: Sequence[Fraction]) -> Fraction:
    """Pseudo-regret sum n_i * (mu* - mu_i) with mu* = max mean."""
    if len(pulls) == 0 or len(pulls) != len(means):
        raise ValueError("pulls and means must be non-empty and share length")
    if any(n < 0 for n in pulls):
        raise ValueError("pull counts must be nonnegative")
    mu_star = max(means)
    return sum((n * (mu_star - mu) for n, mu in zip(pulls, means, strict=True)), Fraction(0))


def rollout_discount_tail_bound(
    gamma: Fraction, r_max: Fraction, depth: int, horizon_k: int | None = None
) -> Fraction:
    """Discounted rollout truncation tail ceiling R g^H (1 - g^K) / (1 - g) (or R g^H / (1 - g))."""
    if not (0 <= gamma < 1) or r_max < 0 or depth < 0:
        raise ValueError("require gamma in [0, 1), r_max >= 0, depth >= 0")
    inf_bound = r_max * (gamma**depth) / (1 - gamma)
    if horizon_k is None:
        return inf_bound
    if horizon_k < 0:
        raise ValueError("horizon_k must be nonnegative")
    return inf_bound * (1 - gamma**horizon_k)


def verifier_posterior_precision(
    base_rate: Fraction, tpr: Fraction, fpr: Fraction
) -> tuple[Fraction, bool]:
    """Return (posterior precision p*a/(p*a + (1-p)*b), strictly lifts base rate)."""
    if not (0 < base_rate < 1) or tpr <= 0 or fpr < 0:
        raise ValueError("require base_rate in (0, 1), tpr > 0, fpr >= 0")
    num = base_rate * tpr
    den = num + (1 - base_rate) * fpr
    precision = num / den
    return precision, precision > base_rate


# ---------------------------------------------------------------- UCB1 on a reward table


def _validate_table(table: Sequence[Sequence[Fraction]], horizon: int) -> None:
    if len(table) == 0:
        raise ValueError("need at least one arm")
    if horizon < 1:
        raise ValueError("horizon must be >= 1")
    if any(len(row) < horizon for row in table):
        raise ValueError("each arm needs at least `horizon` table entries")


@mp.workdps(50)
def ucb1_play(table: Sequence[Sequence[Fraction]], horizon: int) -> list[int]:
    """Play UCB1 for `horizon` rounds: round-robin first, then argmax of
    mean_j + sqrt(2 ln t / n_j) (ties to the lowest index). Returns the arm played per round."""
    _validate_table(table, horizon)
    k = len(table)
    counts = [0] * k
    sums = [Fraction(0)] * k
    plays: list[int] = []
    for t in range(horizon):
        if t < k:
            j = t
        else:
            log_t = mp.log(t)
            best_val = None
            j = 0
            for a in range(k):
                mean = mp.mpf(sums[a].numerator) / mp.mpf(sums[a].denominator) / counts[a]
                val = mean + mp.sqrt(2 * log_t / counts[a])
                if best_val is None or val > best_val:
                    best_val, j = val, a
        sums[j] += table[j][counts[j]]
        counts[j] += 1
        plays.append(j)
    return plays


def pull_counts(plays: Sequence[int], k: int, upto: int | None = None) -> list[int]:
    """Number of pulls of each arm among the first `upto` rounds."""
    n = len(plays) if upto is None else upto
    if not (0 <= n <= len(plays)):
        raise ValueError("upto out of range")
    counts = [0] * k
    for a in plays[:n]:
        if not (0 <= a < k):
            raise ValueError("arm index out of range")
        counts[a] += 1
    return counts


def empirical_mean(row: Sequence[Fraction], s: int) -> Fraction:
    """Mean of the first `s >= 1` rewards of an arm."""
    if s < 1 or s > len(row):
        raise ValueError("need 1 <= s <= len(row)")
    return sum(row[:s], Fraction(0)) / s


@iv_workdps(30)
def good_event_certified(
    table: Sequence[Sequence[Fraction]], mu: Sequence[Fraction], horizon: int
) -> bool:
    """True iff for all rounds K <= t < horizon (except t = 1 when K = 1, which is skipped here
    although the Lean `GoodEvent` also requires it), arms j and 1 <= s <= t:
        |m_{j,s} - mu_j| <= sqrt(2 ln t / s), certified by interval arithmetic
        (s (m - mu)^2 <= 2 ln t with the interval upper end of the left side below the lower end of
        the right side). False means "not certified"."""
    _validate_table(table, horizon)
    k = len(table)
    if len(mu) != k:
        raise ValueError("mu must have one entry per arm")
    for j in range(k):
        prefix = Fraction(0)
        devs: list[Fraction] = []
        for s in range(1, horizon):
            prefix += table[j][s - 1]
            devs.append(s * (prefix / s - mu[j]) ** 2)
        for t in range(max(k, 2), horizon):  # K = 1: t = 1 skipped (Lean GoodEvent requires it)
            rhs = 2 * iv.log(iv.mpf(t))
            for s in range(1, t + 1):
                if s > len(devs):
                    break
                d = devs[s - 1]
                lhs = iv.mpf(d.numerator) / iv.mpf(d.denominator)
                if not (lhs.b <= rhs.a):
                    return False
    return True


def _upper(x: object) -> Fraction:
    """Upper endpoint of an `mpmath.iv` interval as an exact Fraction."""
    p, q = to_rational(x._mpi_[1])  # type: ignore[attr-defined]
    return Fraction(p, q)


@iv_workdps(30)
def ucb1_pull_bound(gap: Fraction, horizon: int) -> Fraction:
    """Rational upper bound (from interval arithmetic) of 8 ln T / gap^2 + 1."""
    if gap <= 0 or horizon < 1:
        raise ValueError("require gap > 0 and horizon >= 1")
    v = 8 * iv.log(iv.mpf(horizon)) / (iv.mpf(gap.numerator) / iv.mpf(gap.denominator)) ** 2 + 1
    return _upper(v)


@iv_workdps(30)
def ucb1_regret_bound(gaps: Sequence[Fraction], horizon: int) -> Fraction:
    """Rational upper bound of sum_i (8 ln T / gap_i + gap_i) over the positive gaps."""
    if horizon < 1 or any(g <= 0 for g in gaps):
        raise ValueError("require horizon >= 1 and positive gaps")
    total = iv.mpf(0)
    for g in gaps:
        gi = iv.mpf(g.numerator) / iv.mpf(g.denominator)
        total += 8 * iv.log(iv.mpf(horizon)) / gi + gi
    return _upper(total)


# ---------------------------------------------------------------- alpha-beta on game trees

Tree = Fraction | int | list


def _is_leaf(t: object) -> bool:
    return not isinstance(t, list)


def tree_depth(tree: Tree) -> int:
    """Nesting depth of a tree (leaf = 0, a list = 1 + max child depth, `[]` = 1)."""
    if _is_leaf(tree):
        return 0
    assert isinstance(tree, list)
    return 1 + max((tree_depth(c) for c in tree), default=0)


def validate_uniform(tree: Tree, depth: int) -> None:
    """Raise ValueError unless every leaf is at exactly `depth` and every inner node is a list."""
    if depth == 0:
        if not _is_leaf(tree):
            raise ValueError("tree is not of uniform depth")
        return
    if _is_leaf(tree):
        raise ValueError("tree is not of uniform depth")
    assert isinstance(tree, list)
    for c in tree:
        validate_uniform(c, depth - 1)


def negamax(tree: Tree, depth: int | None = None) -> float | Fraction:
    """Negamax value: leaf value, or max over children of the negated child value (-inf if none).
    `depth` defaults to the nesting depth; the tree must have uniform depth."""
    validate_uniform(tree, tree_depth(tree) if depth is None else depth)
    return _negamax(tree)


def _negamax(tree: Tree) -> float | Fraction:
    if _is_leaf(tree):
        return Fraction(tree)  # type: ignore[arg-type]
    assert isinstance(tree, list)
    best: float | Fraction = NEG_INF
    for c in tree:
        best = max(best, -_negamax(c))
    return best


def minimax_value(tree: Tree, depth: int | None = None) -> float | Fraction:
    """Independent oracle: ordinary minimax (root maximizes, levels alternate) on leaf values
    sign-adjusted by (-1)^depth, which equals `negamax` for the same tree."""
    d = tree_depth(tree) if depth is None else depth
    validate_uniform(tree, d)
    sign = -1 if d % 2 else 1

    def go(t: Tree, maximizing: bool) -> float | Fraction:
        if _is_leaf(t):
            return sign * Fraction(t)  # type: ignore[arg-type]
        assert isinstance(t, list)
        vals = [go(c, not maximizing) for c in t]
        if maximizing:
            return max(vals, default=NEG_INF)
        return min(vals, default=POS_INF)

    return go(tree, True)


def alphabeta(
    tree: Tree,
    alpha: float | Fraction = NEG_INF,
    beta: float | Fraction = POS_INF,
    depth: int | None = None,
) -> tuple[float | Fraction, int]:
    """Fail-soft alpha-beta (fail-soft variant of Knuth-Moore F2) in negamax form. Returns (value, leaves visited)."""
    if not alpha < beta:
        raise ValueError("require alpha < beta")
    validate_uniform(tree, tree_depth(tree) if depth is None else depth)
    return _ab(tree, alpha, beta)


def _ab(
    tree: Tree, alpha: float | Fraction, beta: float | Fraction
) -> tuple[float | Fraction, int]:
    if _is_leaf(tree):
        return Fraction(tree), 1  # type: ignore[arg-type]
    assert isinstance(tree, list)
    m: float | Fraction = NEG_INF
    visited = 0
    for c in tree:
        g, n = _ab(c, -beta, -max(alpha, m))
        visited += n
        m = max(m, -g)
        if m >= beta:
            return m, visited
    return m, visited


def window_spec_holds(
    v: float | Fraction,
    alpha: float | Fraction,
    beta: float | Fraction,
    g: float | Fraction,
) -> bool:
    """Fail-soft window conditions (implying Knuth-Moore conditions (9)) relating the true value v to the returned g for window (alpha, beta)."""
    if v <= alpha and not (v <= g <= alpha):
        return False
    if alpha < v < beta and g != v:
        return False
    return not (v >= beta and not (beta <= g <= v))
