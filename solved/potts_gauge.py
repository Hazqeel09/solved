"""Exact certificates and evaluators for Potts zero-sum gauge and Chow-Liu tree KL optimality.

Accompanies the Lean 4 module ``Formal.Physics.PottsGauge``:
- zero-sum gauge projection of a two-site coupling block (exact ``Fraction`` arithmetic) and the
  Pythagorean Frobenius identity; ``L``-site energies and gauge shifts (exact);
- the multi-information KL split for independent-site models (float, non-certificate);
- Chow-Liu over rooted spanning trees: enumeration of every rooted tree and every labelled tree
  (Pruefer), the tree KL computed directly from the marginals, and Prim's algorithm. Logarithms
  are floating point, so these routines are sanity oracles, not certificates;
- the exponential-family Bregman-KL identity for ln Z(theta) (float, non-certificate).
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class ZeroSumGaugeExact:
    """Exact rational zero-sum gauge projection and Frobenius energy decomposition."""

    j_tilde: list[list[Fraction]]
    frob_original: Fraction
    frob_zero_sum: Fraction
    frob_gauge_excess: Fraction


def zero_sum_gauge_exact(j_mat: list[list[Fraction]]) -> ZeroSumGaugeExact:
    """Compute exact zero-sum gauge J_tilde and exact Pythagorean Frobenius norm split."""
    if not j_mat or not j_mat[0]:
        raise ValueError("j_mat must be nonempty")
    q1 = len(j_mat)
    q2 = len(j_mat[0])
    if any(len(row) != q2 for row in j_mat):
        raise ValueError("j_mat must be rectangular")
    row_means = [sum(row) / q2 for row in j_mat]
    col_means = [sum(j_mat[a][b] for a in range(q1)) / q1 for b in range(q2)]
    grand_mean = sum(row_means) / q1
    jt = [
        [j_mat[a][b] - row_means[a] - col_means[b] + grand_mean for b in range(q2)]
        for a in range(q1)
    ]
    frob_orig = sum(j_mat[a][b] ** 2 for a in range(q1) for b in range(q2))
    frob_zt = sum(jt[a][b] ** 2 for a in range(q1) for b in range(q2))
    frob_diff = sum((j_mat[a][b] - jt[a][b]) ** 2 for a in range(q1) for b in range(q2))
    return ZeroSumGaugeExact(
        j_tilde=jt,
        frob_original=frob_orig,
        frob_zero_sum=frob_zt,
        frob_gauge_excess=frob_diff,
    )


def pairwise_kl_pythagorean(
    joint: list[list[float]], r1: list[float], r2: list[float]
) -> tuple[float, float, float, float]:
    """Compute (KL(p || r1 x r2), MI(X1; X2), KL(p1 || r1), KL(p2 || r2))."""
    q1, q2 = len(joint), len(joint[0])
    if len(r1) != q1 or len(r2) != q2:
        raise ValueError("marginal lengths must match joint matrix shape")
    p1 = [sum(row) for row in joint]
    p2 = [sum(joint[a][b] for a in range(q1)) for b in range(q2)]
    kl_prod = sum(
        joint[a][b] * math.log(joint[a][b] / (r1[a] * r2[b])) for a in range(q1) for b in range(q2)
    )
    mi = sum(
        joint[a][b] * math.log(joint[a][b] / (p1[a] * p2[b])) for a in range(q1) for b in range(q2)
    )
    kl1 = sum(p1[a] * math.log(p1[a] / r1[a]) for a in range(q1))
    kl2 = sum(p2[b] * math.log(p2[b] / r2[b]) for b in range(q2))
    return kl_prod, mi, kl1, kl2


def log_partition_bregman_kl(phi: list[float], theta1: float, theta2: float) -> tuple[float, float]:
    """Return (ln Z(theta2) - ln Z(theta1) - (theta2 - theta1) E_theta1[phi], KL(p1 || p2))."""
    if not phi:
        raise ValueError("phi must be nonempty")

    def _boltz(theta: float) -> tuple[list[float], float]:
        vals = [theta * x for x in phi]
        m = max(vals)
        ws = [math.exp(v - m) for v in vals]
        z = sum(ws)
        return [w / z for w in ws], m + math.log(z)

    p1, logz1 = _boltz(theta1)
    p2, logz2 = _boltz(theta2)
    mean1 = sum(p * x for p, x in zip(p1, phi, strict=True))
    breg = logz2 - logz1 - (theta2 - theta1) * mean1
    kl = sum(a * math.log(a / b) for a, b in zip(p1, p2, strict=True))
    return breg, kl


# ---------------------------------------------------------------------------
# L-site pairwise energy and gauge shifts (Lean: pottsEnergy, gaugeField,
# gauge_invariant_energy_L)
# ---------------------------------------------------------------------------


def potts_energy(
    h: list[list[Fraction]],
    coupling: dict[tuple[int, int], list[list[Fraction]]],
    config: tuple[int, ...],
) -> Fraction:
    """Energy sum_i h[i][x_i] + sum_{i<j} J[(i, j)][x_i][x_j] (exact)."""
    n_sites = len(h)
    if len(config) != n_sites:
        raise ValueError("config length must equal the number of sites")
    total = sum((h[i][config[i]] for i in range(n_sites)), Fraction(0))
    for (i, j), block in coupling.items():
        if not 0 <= i < j < n_sites:
            raise ValueError("coupling keys must satisfy 0 <= i < j < L")
        total += block[config[i]][config[j]]
    return total


def gauge_shift(
    h: list[list[Fraction]],
    coupling: dict[tuple[int, int], list[list[Fraction]]],
    f_shift: dict[tuple[int, int], list[Fraction]],
    g_shift: dict[tuple[int, int], list[Fraction]],
) -> tuple[list[list[Fraction]], dict[tuple[int, int], list[list[Fraction]]]]:
    """Shift J_ij(a, b) by f_ij(a) + g_ij(b) and subtract the induced single-site fields."""
    new_h = [list(row) for row in h]
    new_j: dict[tuple[int, int], list[list[Fraction]]] = {}
    for (i, j), block in coupling.items():
        f, g = f_shift[(i, j)], g_shift[(i, j)]
        new_j[(i, j)] = [
            [block[a][b] + f[a] + g[b] for b in range(len(block[0]))] for a in range(len(block))
        ]
        for a in range(len(f)):
            new_h[i][a] -= f[a]
        for b in range(len(g)):
            new_h[j][b] -= g[b]
    return new_h, new_j


# ---------------------------------------------------------------------------
# Chow-Liu over rooted spanning trees (Lean: chow_liu_max_weight_tree)
# ---------------------------------------------------------------------------

Joint = dict[tuple[int, ...], float]


def _validate_joint(p: Joint, n_sites: int, q: int) -> None:
    if n_sites < 1 or q < 1:
        raise ValueError("need at least one site and one symbol")
    if len(p) != q**n_sites:
        raise ValueError("joint must list every configuration exactly once")
    if any(len(x) != n_sites or any(not 0 <= s < q for s in x) for x in p):
        raise ValueError("configuration outside the alphabet")
    if any(v <= 0.0 for v in p.values()):
        raise ValueError("joint must be strictly positive")
    if abs(sum(p.values()) - 1.0) > 1e-9:
        raise ValueError("joint must sum to one")


def marginal(p: Joint, sites: tuple[int, ...]) -> dict[tuple[int, ...], float]:
    """Marginal of ``p`` on the given sites."""
    out: dict[tuple[int, ...], float] = {}
    for x, v in p.items():
        key = tuple(x[s] for s in sites)
        out[key] = out.get(key, 0.0) + v
    return out


def mutual_information(p: Joint, n_sites: int, q: int, i: int, j: int) -> float:
    """Mutual information I(X_i; X_j) in nats."""
    _validate_joint(p, n_sites, q)
    if i == j:
        raise ValueError("sites must differ")
    pij, pi, pj = marginal(p, (i, j)), marginal(p, (i,)), marginal(p, (j,))
    return sum(v * math.log(v / (pi[(a,)] * pj[(b,)])) for (a, b), v in pij.items())


def total_correlation(p: Joint, n_sites: int, q: int) -> float:
    """KL(p || product of one-site marginals)."""
    _validate_joint(p, n_sites, q)
    margs = [marginal(p, (i,)) for i in range(n_sites)]
    return sum(
        v * math.log(v / math.prod(margs[i][(x[i],)] for i in range(n_sites))) for x, v in p.items()
    )


def is_rooted_tree(root: int, par: tuple[int, ...]) -> bool:
    """par[root] == root and iterating par from every node reaches root."""
    n_sites = len(par)
    if not 0 <= root < n_sites or any(not 0 <= v < n_sites for v in par) or par[root] != root:
        return False
    for start in range(n_sites):
        node = start
        for _ in range(n_sites):
            if node == root:
                break
            node = par[node]
        if node != root:
            return False
    return True


def rooted_trees(n_sites: int, root: int) -> list[tuple[int, ...]]:
    """All parent functions encoding a spanning tree rooted at ``root`` (brute force)."""
    if n_sites < 1 or not 0 <= root < n_sites:
        raise ValueError("invalid number of sites or root")
    return [
        par
        for par in itertools.product(range(n_sites), repeat=n_sites)
        if is_rooted_tree(root, par)
    ]


def pruefer_edge_sets(n_sites: int) -> list[frozenset[frozenset[int]]]:
    """All labelled trees on ``n_sites`` nodes via Pruefer sequences (independent enumeration)."""
    if n_sites < 1:
        raise ValueError("need at least one node")
    if n_sites == 1:
        return [frozenset()]
    if n_sites == 2:
        return [frozenset({frozenset({0, 1})})]
    trees = []
    for seq in itertools.product(range(n_sites), repeat=n_sites - 2):
        degree = [1] * n_sites
        for s in seq:
            degree[s] += 1
        edges = set()
        for s in seq:
            leaf = min(v for v in range(n_sites) if degree[v] == 1)
            edges.add(frozenset({leaf, s}))
            degree[leaf] -= 1
            degree[s] -= 1
        last = [v for v in range(n_sites) if degree[v] == 1]
        edges.add(frozenset(last))
        trees.append(frozenset(edges))
    return trees


def tree_edges(root: int, par: tuple[int, ...]) -> frozenset[frozenset[int]]:
    """Undirected edge set {i, par[i]}, i != root."""
    return frozenset(frozenset({i, par[i]}) for i in range(len(par)) if i != root)


def tree_weight(p: Joint, n_sites: int, q: int, root: int, par: tuple[int, ...]) -> float:
    """Sum of edge mutual informations of the rooted tree."""
    if not is_rooted_tree(root, par):
        raise ValueError("par is not a rooted tree")
    return sum(mutual_information(p, n_sites, q, i, par[i]) for i in range(n_sites) if i != root)


def tree_kl(p: Joint, n_sites: int, q: int, root: int, par: tuple[int, ...]) -> float:
    """KL(p || p_T), building p_T = p_root * prod p(x_i | x_par(i)) directly from marginals."""
    _validate_joint(p, n_sites, q)
    if not is_rooted_tree(root, par):
        raise ValueError("par is not a rooted tree")
    p_root = marginal(p, (root,))
    pair = {i: marginal(p, (i, par[i])) for i in range(n_sites) if i != root}
    single = [marginal(p, (i,)) for i in range(n_sites)]
    total = 0.0
    for x, v in p.items():
        model = p_root[(x[root],)]
        for i in range(n_sites):
            if i != root:
                model *= pair[i][(x[i], x[par[i]])] / single[par[i]][(x[par[i]],)]
        total += v * math.log(v / model)
    return total


def chow_liu_tree(p: Joint, n_sites: int, q: int, root: int = 0) -> tuple[int, ...]:
    """Chow-Liu tree by Prim's algorithm on the mutual-information weights (ties: lowest index)."""
    _validate_joint(p, n_sites, q)
    if not 0 <= root < n_sites:
        raise ValueError("invalid root")
    weight = {
        (i, j): mutual_information(p, n_sites, q, i, j)
        for i in range(n_sites)
        for j in range(n_sites)
        if i != j
    }
    par = list(range(n_sites))
    inside = {root}
    while len(inside) < n_sites:
        # negated indices make max() prefer the lowest indices on ties
        _, new, attach = max(
            (weight[(i, j)], -i, -j) for i in range(n_sites) if i not in inside for j in inside
        )
        par[-new] = -attach
        inside.add(-new)
    return tuple(par)


def tree_model_kl(
    p: Joint,
    n_sites: int,
    q: int,
    root: int,
    par: tuple[int, ...],
    q_root: list[float],
    q_cond: dict[int, list[list[float]]],
) -> float:
    """KL(p || q_T) for a tree model q_T(x) = q_root[x_r] prod_i q_cond[i][x_par(i)][x_i].

    ``q_cond[i][b][a]`` is the conditional probability of symbol ``a`` at site ``i`` given symbol
    ``b`` at its parent; every conditional and ``q_root`` must be positive and sum to one.
    """
    _validate_joint(p, n_sites, q)
    if not is_rooted_tree(root, par):
        raise ValueError("par is not a rooted tree")
    if any(i not in q_cond or len(q_cond[i]) != q for i in range(n_sites) if i != root):
        raise ValueError("q_cond needs q conditional rows for every non-root site")
    dists = [q_root, *(row for i in range(n_sites) if i != root for row in q_cond[i])]
    if any(len(d) != q or any(v <= 0.0 for v in d) or abs(sum(d) - 1.0) > 1e-9 for d in dists):
        raise ValueError("model conditionals must be positive probability vectors")
    total = 0.0
    for x, v in p.items():
        model = q_root[x[root]]
        for i in range(n_sites):
            if i != root:
                model *= q_cond[i][x[par[i]]][x[i]]
        total += v * math.log(v / model)
    return total
