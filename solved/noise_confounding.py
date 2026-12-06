"""Exact checks for the noise-misspecification confounding entry.

Everything here uses ``fractions.Fraction`` and integers. The functions mirror the statements in
``results/noise-misspecification-confounding/PROOF.md``:

* ridge leave-one-out (LOO) risk, by explicit refit and by the closed form ``e_i / (1 - H_ii)``;
* the deterministic stability bound behind Theorem C;
* a discrete analogue of Theorem B (a hidden coordinate that carries part of the noise);
* the exact mixture-versus-null total variation distance behind Theorem A;
* the 1-nearest-neighbour residual-variance estimator and its expectation (Result D3);
* the slack terms of Results D1 and D3.

Nothing here is a statistical simulation.
"""

from fractions import Fraction
from itertools import product
from math import ceil, exp, log, sqrt


def solve(a, b):
    """Solve ``a x = b`` exactly (Gauss-Jordan with Fractions); ``a`` must be nonsingular."""
    n = len(a)
    if n == 0:
        return []
    m = [[Fraction(v) for v in row] + [Fraction(b[i])] for i, row in enumerate(a)]
    for col in range(n):
        piv = next((r for r in range(col, n) if m[r][col] != 0), None)
        if piv is None:
            raise ValueError("singular matrix")
        m[col], m[piv] = m[piv], m[col]
        inv = 1 / m[col][col]
        m[col] = [v * inv for v in m[col]]
        for r in range(n):
            if r != col and m[r][col] != 0:
                f = m[r][col]
                m[r] = [v - f * w for v, w in zip(m[r], m[col])]
    return [m[i][n] for i in range(n)]


def gram(features):
    """Kernel matrix ``(1/m) Psi Psi^T`` of a bank given as rows of feature values."""
    n = len(features)
    m = len(features[0]) if n else 0
    if m == 0:
        raise ValueError("empty bank")
    return [
        [
            sum(Fraction(p) * Fraction(q) for p, q in zip(features[i], features[j])) / m
            for j in range(n)
        ]
        for i in range(n)
    ]


def _check_square(k, y):
    n = len(k)
    if len(y) != n or any(len(row) != n for row in k):
        raise ValueError("kernel matrix and responses disagree in size")
    return n


def ridge_loo_residuals_refit(k, y, mu):
    """LOO residuals ``y_i - yhat_{-i}(x_i)`` by refitting ridge with total penalty ``mu > 0``."""
    n = _check_square(k, y)
    if mu <= 0:
        raise ValueError("mu must be positive")
    mu = Fraction(mu)
    out = []
    for i in range(n):
        keep = [j for j in range(n) if j != i]
        if not keep:
            raise ValueError("need at least two points")
        m = [[k[a][b] + (mu if a == b else 0) for b in keep] for a in keep]
        alpha = solve(m, [y[j] for j in keep])
        pred = sum(Fraction(k[i][j]) * al for j, al in zip(keep, alpha))
        out.append(Fraction(y[i]) - pred)
    return out


def ridge_loo_residuals_closed(k, y, mu):
    """LOO residuals from the full fit: ``e_i / (1 - H_ii)``, ``H = K (K + mu I)^{-1}``."""
    n = _check_square(k, y)
    if mu <= 0:
        raise ValueError("mu must be positive")
    if n < 2:
        raise ValueError("need at least two points")
    mu = Fraction(mu)
    m = [[k[a][b] + (mu if a == b else 0) for b in range(n)] for a in range(n)]
    alpha = solve(m, y)
    fit = [sum(Fraction(k[i][j]) * alpha[j] for j in range(n)) for i in range(n)]
    # H = K M^{-1}; M and K commute, so H_ii = (M^{-1} K)_ii = 1 - mu (M^{-1})_ii.
    hii = []
    for i in range(n):
        e = [Fraction(int(j == i)) for j in range(n)]
        col = solve(m, e)
        hii.append(1 - mu * col[i])
    return [(Fraction(y[i]) - fit[i]) / (1 - hii[i]) for i in range(n)]


def loo_risk(k, y, mu):
    res = ridge_loo_residuals_closed(k, y, mu)
    return sum(r * r for r in res) / len(res)


def max_entry_gap(ka, kb):
    return max(abs(Fraction(a) - Fraction(b)) for ra, rb in zip(ka, kb) for a, b in zip(ra, rb))


def thm_c_bound(b, kappa, lam, eps):
    """Deterministic bound ``2 b^2 eps (lam + kappa)^2 / lam^3`` on ``|LOO_A - LOO_B|``.

    Valid when ``mu = (n-1) lam`` is the total penalty on the n-1 retained points, the kernel
    matrices are positive semidefinite with entries in ``[-kappa, kappa]``, ``|y_i| <= b`` and
    every entry of ``K_A - K_B`` is at most ``eps`` in absolute value.
    """
    if lam <= 0:
        raise ValueError("lam must be positive")
    lam, kappa, b, eps = map(Fraction, (lam, kappa, b, eps))
    return 2 * b * b * eps * (lam + kappa) ** 2 / lam**3


def thm_c_eps(kappa, m, n, delta):
    """``kappa * sqrt(2 log(2 n (n+1) / delta) / m)``: the per-bank entry deviation of Theorem C."""
    if m < 1 or n < 1 or not 0 < delta < 1:
        raise ValueError("need m >= 1, n >= 1, 0 < delta < 1")
    return kappa * sqrt(2 * log(2 * n * (n + 1) / delta) / m)


# ---------------------------------------------------------------- Theorem B, discrete analogue


def hidden_coordinate_laws(u_values, h):
    """Joint laws of ``(U, V, Y)`` for the two models of the discrete Theorem B.

    ``U`` is uniform on ``u_values``; ``V`` and ``E`` are independent Rademacher signs.
    Model 1: ``Y = h(U) + V' + E`` where ``V'`` is a fresh sign unseen as an input (so the input
    ``V`` is a dummy). Model 2: ``Y = h(U) + V + E`` with ``V`` the input coordinate.
    Returns two dicts mapping ``(u, v, y)`` to probability.
    """
    u_values = list(u_values)
    pu = Fraction(1, len(u_values))
    q = Fraction(1, 2)
    law1, law2 = {}, {}
    for u in u_values:
        for v, vp, e in product((-1, 1), repeat=3):
            p = pu * q * q * q
            k1 = (u, v, h[u] + vp + e)
            k2 = (u, v, h[u] + v + e)
            law1[k1] = law1.get(k1, 0) + p
            law2[k2] = law2.get(k2, 0) + p
    return law1, law2


def marginal(law, coords):
    out = {}
    for key, p in law.items():
        sub = tuple(key[c] for c in coords)
        out[sub] = out.get(sub, 0) + p
    return out


def bayes_noise(law, input_coords, y_coord=-1):
    """``E Var(Y | inputs)`` for a finite joint law; the inputs are the coordinates listed."""
    groups = {}
    for key, p in law.items():
        groups.setdefault(tuple(key[c] for c in input_coords), []).append((key[y_coord], p))
    total = Fraction(0)
    for pts in groups.values():
        w = sum(p for _, p in pts)
        mean = sum(y * p for y, p in pts) / w
        total += sum(p * (y - mean) ** 2 for y, p in pts)
    return total


# ---------------------------------------------------------------- Theorem A, discrete analogue


def collision_probability(m_cells, n):
    """Exact probability that ``n`` uniform points fall in two equal cells among ``m_cells``."""
    if m_cells < 1 or n < 0:
        raise ValueError("need m_cells >= 1 and n >= 0")
    if n > m_cells:
        return Fraction(1)
    distinct = Fraction(1)
    for i in range(n):
        distinct *= Fraction(m_cells - i, m_cells)
    return 1 - distinct


def mixture_vs_null(m_cells, n, q):
    """Exact laws of a sample of size ``n`` under the null and under the sign mixture.

    Null: ``(c, y)`` with ``c`` uniform on ``m_cells`` cells and ``y`` an independent uniform sign.
    Mixture: ``theta`` uniform on ``{-1,1}^m_cells``; ``y = theta_c`` with probability ``q`` and
    ``-theta_c`` otherwise. Returns ``(null, mix)`` as dicts keyed by the tuple of ``(c, y)``.
    """
    q = Fraction(q)
    if not 0 <= q <= 1:
        raise ValueError("q must be a probability")
    pc = Fraction(1, m_cells) ** n
    null, mix = {}, {}
    thetas = list(product((-1, 1), repeat=m_cells))
    for cells in product(range(m_cells), repeat=n):
        for ys in product((-1, 1), repeat=n):
            key = tuple(zip(cells, ys))
            null[key] = pc * Fraction(1, 2**n)
            tot = Fraction(0)
            for th in thetas:
                p = Fraction(1)
                for c, y in key:
                    p *= q if y == th[c] else 1 - q
                tot += p
            mix[key] = pc * tot / len(thetas)
    return null, mix


def total_variation(p, q):
    keys = set(p) | set(q)
    return sum(abs(p.get(k, 0) - q.get(k, 0)) for k in keys) / 2


# ---------------------------------------------------------------- 1-NN residual variance


def nearest_neighbours(xs):
    """Index of the nearest other sample for each ``i`` (squared Euclidean, ties: lowest index)."""
    n = len(xs)
    if n < 2:
        raise ValueError("need at least two samples")
    pts = [tuple(Fraction(c) for c in x) for x in xs]
    if len({len(p) for p in pts}) != 1:
        raise ValueError("inputs must have equal dimension")
    out = []
    for i in range(n):
        best, best_d = None, None
        for j in range(n):
            if j == i:
                continue
            d = sum((a - b) ** 2 for a, b in zip(pts[i], pts[j]))
            if best is None or d < best_d:
                best, best_d = j, d
        out.append(best)
    return out


def nn_residual_variance(xs, ys):
    """``(1/2n) sum_i (y_i - y_{N(i)})^2`` with ``N(i)`` from :func:`nearest_neighbours`."""
    if len(xs) != len(ys):
        raise ValueError("xs and ys disagree in length")
    nn = nearest_neighbours(xs)
    n = len(ys)
    return sum((Fraction(ys[i]) - Fraction(ys[nn[i]])) ** 2 for i in range(n)) / (2 * n)


def nn_mean_sq_distance(xs):
    """``(1/n) sum_i ||x_i - x_{N(i)}||^2`` (the observable bias scale of Result D3 (ii))."""
    nn = nearest_neighbours(xs)
    n = len(xs)
    tot = Fraction(0)
    for i in range(n):
        tot += sum((Fraction(a) - Fraction(b)) ** 2 for a, b in zip(xs[i], xs[nn[i]]))
    return tot / n


def expected_nn_estimator(points, n):
    """Exact expectation of the 1-NN estimator for ``n`` iid draws from a finite law.

    ``points`` maps ``(x, y_mean_part)``: each entry is ``(x, f, noise_values)`` with ``x`` a tuple
    of coordinates, ``f`` the regression value and ``noise_values`` a list of equally likely
    noise values (mean zero, the same list for every ``x``: homoscedastic). Every ``x`` is equally
    likely. Returns ``(expected_estimate, sigma2, expected_half_mean_sq_f_gap)`` where the last
    term is ``E (1/2n) sum_i (f(x_i) - f(x_{N(i)}))^2``.
    """
    noise = list(points[0][2])
    if any(list(p[2]) != noise for p in points):
        raise ValueError("noise must be the same for every x (homoscedastic)")
    if sum(noise) != 0:
        raise ValueError("noise must have mean zero")
    k = len(noise)
    sigma2 = sum(Fraction(e) ** 2 for e in noise) / k
    m = len(points)
    total = Fraction(0)
    gap = Fraction(0)
    weight = Fraction(1, m**n)
    for idx in product(range(m), repeat=n):
        xs = [points[i][0] for i in idx]
        fs = [Fraction(points[i][1]) for i in idx]
        nn = nearest_neighbours(xs)
        gap += weight * sum((fs[i] - fs[nn[i]]) ** 2 for i in range(n)) / (2 * n)
        for es in product(noise, repeat=n):
            ys = [fs[i] + Fraction(es[i]) for i in range(n)]
            total += weight * Fraction(1, k**n) * nn_residual_variance(xs, ys)
    return total, sigma2, gap


def kissing_upper_bound(d):
    """A valid upper bound on the number of points having a given point as nearest neighbour."""
    if d < 1:
        raise ValueError("d must be at least 1")
    exact = {1: 2, 2: 6, 3: 12}
    return exact.get(d, 3**d)


def nn_bounded_difference(n, d, y_range):
    """Bounded-difference constant ``(1 + 2 gamma_d) R^2 / (2 n)`` of the 1-NN estimator.

    Valid when the sample points are pairwise distinct (see PROOF.md; false with duplicates).
    """
    if n < 2:
        raise ValueError("need n >= 2")
    return Fraction(1 + 2 * kissing_upper_bound(d)) * Fraction(y_range) ** 2 / (2 * n)


def nn_concentration_slack(n, d, y_range, delta):
    """One-sided slack ``t`` with ``P(sigma_hat^2 - E sigma_hat^2 < -t) <= delta`` (D3 (iii))."""
    if n < 2 or not 0 < delta < 1:
        raise ValueError("need n >= 2 and 0 < delta < 1")
    k = 1 + 2 * kissing_upper_bound(d)
    return k * float(y_range) ** 2 * sqrt(log(1 / delta) / (8 * n))


def split_hoeffding_slack(b, n_test, n_fits, delta):
    """Slack ``4 b^2 sqrt(log(L / delta) / (2 n2))`` of Result D1 (clipped predictions)."""
    if n_test < 1 or n_fits < 1 or not 0 < delta < 1:
        raise ValueError("need n_test >= 1, n_fits >= 1, 0 < delta < 1")
    return 4 * float(b) ** 2 * sqrt(log(n_fits / delta) / (2 * n_test))


def nn_distance_slack(n, d, diameter, delta):
    """Slack ``t_D`` with ``P(D < E D - t_D) <= delta`` for the mean squared 1-NN distance ``D``.

    ``t_D = (1 + 2 gamma_d) Delta^2 sqrt(log(1/delta) / (2 n))``; needs distinct sample points.
    """
    if n < 2 or not 0 < delta < 1:
        raise ValueError("need n >= 2 and 0 < delta < 1")
    k = 1 + 2 * kissing_upper_bound(d)
    return k * float(diameter) ** 2 * sqrt(log(1 / delta) / (2 * n))


# ---------------------------------------------------------------- matched pairs, replicates, decision


def matched_pairs(xs):
    """Disjoint pairs chosen from the inputs only: greedy by (squared distance, i, j).

    Any pairing that is a function of ``xs`` alone gives the validity statements of Result T3; the
    greedy nearest pairing is for tightness. Returns ``[(i, j, squared_distance), ...]``; an odd
    sample leaves one point unmatched. Duplicated inputs are allowed.
    """
    n = len(xs)
    if n < 2:
        raise ValueError("need at least two samples")
    pts = [tuple(Fraction(c) for c in x) for x in xs]
    if len({len(p) for p in pts}) != 1:
        raise ValueError("inputs must have equal dimension")
    edges = sorted(
        (sum((a - b) ** 2 for a, b in zip(pts[i], pts[j])), i, j)
        for i in range(n)
        for j in range(i + 1, n)
    )
    used = [False] * n
    out = []
    for d2, i, j in edges:
        if not used[i] and not used[j]:
            used[i] = used[j] = True
            out.append((i, j, d2))
    return out


def pair_statistics(xs, ys):
    """``q_j = (y_a - y_b)^2 / 2`` and ``rho_j^2 = |x_a - x_b|^2`` over the matched pairs."""
    if len(xs) != len(ys):
        raise ValueError("xs and ys disagree in length")
    pairs = matched_pairs(xs)
    q = [(Fraction(ys[i]) - Fraction(ys[j])) ** 2 / 2 for i, j, _ in pairs]
    rho2 = [d2 for _, _, d2 in pairs]
    return q, rho2


def pair_bias_slack(rho2, lipschitz):
    """``S_L = (L^2 / (2 K)) sum_j rho_j^2``: the Lipschitz bound on the smoothness term."""
    if not rho2:
        raise ValueError("no pairs")
    if lipschitz < 0:
        raise ValueError("lipschitz must be non-negative")
    return Fraction(lipschitz) ** 2 * sum(rho2) / (2 * len(rho2))


def pair_l_crit(rho2, budget):
    """Largest ``L`` with ``S_L <= budget``: ``sqrt(2 K budget / sum_j rho_j^2)`` (``inf`` if 0)."""
    if not rho2:
        raise ValueError("no pairs")
    if budget < 0:
        raise ValueError("budget must be non-negative")
    total = sum(rho2)
    if total == 0:
        return float("inf")
    return sqrt(float(2 * len(rho2) * Fraction(budget) / total))


def pair_halfwidth(k_pairs, y_range, delta):
    """One-sided Hoeffding slack ``R^2 sqrt(log(1/delta) / (8 K))`` for a mean of ``K`` terms in
    ``[0, R^2/2]`` (matched pairs or replicate pairs)."""
    if k_pairs < 1 or not 0 < delta < 1:
        raise ValueError("need k_pairs >= 1 and 0 < delta < 1")
    return float(y_range) ** 2 * sqrt(log(1 / delta) / (8 * k_pairs))


def expected_pair_estimator(fs_pairs, noise):
    """Exact law of ``qbar`` for fixed inputs and pairing (Result T3 given ``X``).

    ``fs_pairs`` lists ``(f_a, f_b)`` per pair; ``noise`` is a list of equally likely mean-zero
    noise values (homoscedastic, independent across points). Returns ``(mean, law)`` where ``law``
    maps each value of ``qbar`` to its probability.
    """
    noise = [Fraction(e) for e in noise]
    if sum(noise) != 0:
        raise ValueError("noise must have mean zero")
    k = len(fs_pairs)
    per_pair = []
    for fa, fb in fs_pairs:
        dist = {}
        for ea, eb in product(noise, repeat=2):
            v = (Fraction(fa) + ea - Fraction(fb) - eb) ** 2 / 2
            dist[v] = dist.get(v, 0) + Fraction(1, len(noise) ** 2)
        per_pair.append(dist)
    law = {Fraction(0): Fraction(1)}
    for dist in per_pair:
        new = {}
        for s, p in law.items():
            for v, pv in dist.items():
                new[s + v] = new.get(s + v, 0) + p * pv
        law = new
    law = {s / k: p for s, p in law.items()}
    return sum(s * p for s, p in law.items()), law


def replicate_identity(item_f, item_noise, g):
    """Exact ``E q`` over replicate pairs against ``E Var(Y|I)`` and ``E Var(Y|g(I))``.

    Items ``I`` are uniform on the keys of ``item_f`` (regression value ``item_f[I]``); the label is
    ``item_f[I] + e`` with ``e`` uniform on ``item_noise`` (mean zero); the model sees ``g(I)``.
    Returns ``(E q, E Var(Y|I), E Var(Y|g(I)))``.
    """
    noise = [Fraction(e) for e in item_noise]
    if sum(noise) != 0:
        raise ValueError("noise must have mean zero")
    items = list(item_f)
    m = len(items)
    k = len(noise)
    eq = Fraction(0)
    for i in items:
        for e1, e2 in product(noise, repeat=2):
            eq += (e1 - e2) ** 2 / 2 / (m * k * k)
    var_i = sum(e * e for e in noise) / k
    groups = {}
    for i in items:
        groups.setdefault(g(i), []).append(i)
    var_x = Fraction(0)
    for members in groups.values():
        vals = [(Fraction(item_f[i]) + e) for i in members for e in noise]
        mean = sum(vals) / len(vals)
        var_x += Fraction(len(members), m) * sum((v - mean) ** 2 for v in vals) / len(vals)
    return eq, var_i, var_x


def plan_pairs(halfwidth, kurtosis=3.0, level=0.95, relative=True):
    """Replicate pairs ``B`` so a two-sided normal interval for ``sigma^2`` has the given half-width.

    ``Var(q) = sigma^4 (kappa + 1) / 2`` for ``q = (e - e')^2 / 2`` with i.i.d. noise of kurtosis
    ``kappa`` (3 for Gaussian), so ``B = (kappa + 1)/2 (z / w)^2`` when ``w`` is relative to
    ``sigma^2`` (use ``relative=False`` with ``sigma^2 = 1`` units). The interval is asymptotic.
    """
    from statistics import NormalDist

    if halfwidth <= 0 or not 0 < level < 1 or kurtosis < 1:
        raise ValueError("need halfwidth > 0, 0 < level < 1, kurtosis >= 1")
    z = NormalDist().inv_cdf(0.5 + level / 2)
    if not relative:
        raise ValueError("only a half-width relative to sigma^2 is supported")
    return ceil((kurtosis + 1) / 2 * (z / halfwidth) ** 2)


def a_noise_limited_ceiling(n, m_cells):
    """Upper bound on ``P_0(NOISE_LIMITED)`` for any rule sound over the sign-mixture family.

    If ``P_theta(NL and excess_theta > tau) <= delta`` for every ``theta`` and
    ``tau < a_f^2 (M - n) / (4 M)``, then ``P_0(NL) <= delta + exp(-(M - n)/8) + n(n-1)/(2M)``.
    This returns the two non-delta terms; it needs ``n < m_cells``.
    """
    if not 0 <= n < m_cells:
        raise ValueError("need 0 <= n < m_cells")
    return float(collision_probability(m_cells, n)) + exp(-(m_cells - n) / 8)


def decide_verdict(r_lo, r_up, sigma2_up, sigma2_lo, tau):
    """Result T7: ``misspecified`` if ``r_lo - sigma2_up > tau``; ``noise_limited`` if
    ``r_up - sigma2_lo <= tau``; else ``undetermined``. ``sigma2_lo`` is 0 without assumptions.
    If both rules fire the data contradict an assumption; ``inconsistent`` is returned."""
    if tau < 0 or sigma2_lo < 0:
        raise ValueError("tau and sigma2_lo must be non-negative")
    mis = r_lo - sigma2_up > tau
    nl = r_up - sigma2_lo <= tau
    if mis and nl:
        return "inconsistent"
    if mis:
        return "misspecified"
    if nl:
        return "noise_limited"
    return "undetermined"
