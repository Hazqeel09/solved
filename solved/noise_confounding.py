"""Exact checks for the noise-misspecification confounding entry.

Everything here uses ``fractions.Fraction`` and integers. The functions mirror the statements in
``results/noise-misspecification-confounding/PROOF.md``:

* ridge leave-one-out (LOO) risk, by explicit refit and by the closed form ``e_i / (1 - H_ii)``;
* the deterministic stability bound behind Theorem C;
* a discrete analogue of Theorem B (a hidden coordinate that carries part of the noise);
* the exact mixture-versus-null total variation distance behind Theorem A;
* the 1-nearest-neighbour residual-variance estimator and its expectation (Result D3);
* the slack terms of Results D1 and D3;
* Result L1: a finite-sample, distribution-free confidence interval for the risk of ridge
  regression on an explicit feature map from its leave-one-out (LOO) errors (stability constants,
  half-widths, comparison with the normal approximation and with a sample-split holdout).

* Result L2: a Cauchy-Schwarz stability term for L1 and progressive validation (an
  empirical-Bernstein interval for the mean risk of the prefix ridge fits).

Nothing here is a statistical simulation.
"""

from fractions import Fraction
from itertools import product
from math import ceil, comb, exp, log, sqrt
from statistics import NormalDist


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


# ------------------------------------------------ Result L1: finite-sample LOO risk interval
#
# Ridge regression on an explicit feature map ``phi`` with ``|phi(x)|^2 <= kappa`` (a random-feature
# bank with normalised kernel ``(1/m) sum_j psi_j(x) psi_j(x')`` is the case ``phi = psi / sqrt(m)``),
# labels in ``[c0 - b, c0 + b]`` (``b = R / 2``), normalised objective
# ``(1/N) sum (phi(x_j) . w - (y_j - c0))^2 + lam |w|^2`` on ``N`` points, so the total penalty is
# ``N lam`` (the convention of Theorem C). ``n = N + 1`` is the size of the sample whose LOO risk
# is computed; the LOO fits use ``N = n - 1`` points. Predictions are ``c0 + phi(x) . w``,
# optionally clipped to ``[c0 - b, c0 + b]``.


def ridge_fit_primal(feats, ys, lam, c0=0):
    """Exact primal ridge weights ``(Phi^T Phi + N lam I) w = Phi^T (y - c0)`` (Fractions)."""
    n = len(feats)
    if n == 0 or len(ys) != n:
        raise ValueError("need a non-empty sample with matching labels")
    if lam <= 0:
        raise ValueError("lam must be positive")
    m = len(feats[0])
    if m == 0 or any(len(f) != m for f in feats):
        raise ValueError("feature rows must have a common positive length")
    lam, c0 = Fraction(lam), Fraction(c0)
    a = [
        [
            sum(Fraction(f[i]) * Fraction(f[j]) for f in feats) + (n * lam if i == j else 0)
            for j in range(m)
        ]
        for i in range(m)
    ]
    rhs = [sum(Fraction(f[i]) * (Fraction(y) - c0) for f, y in zip(feats, ys)) for i in range(m)]
    return solve(a, rhs)


def ridge_predict_primal(w, phi_x, c0=0, clip_b=None):
    """Prediction ``c0 + phi(x) . w``; clipped to ``[c0 - clip_b, c0 + clip_b]`` if given."""
    a = sum(Fraction(p) * wi for p, wi in zip(phi_x, w))
    if clip_b is not None:
        clip_b = Fraction(clip_b)
        a = max(-clip_b, min(clip_b, a))
    return Fraction(c0) + a


def loo_errors_primal(feats, ys, lam, c0=0, clip_b=None):
    """Squared LOO errors ``(y_i - yhat_{-i}(x_i))^2``; each fit uses the other ``n - 1`` points."""
    n = len(feats)
    if n < 2:
        raise ValueError("need at least two points")
    out = []
    for i in range(n):
        keep = [j for j in range(n) if j != i]
        w = ridge_fit_primal([feats[j] for j in keep], [ys[j] for j in keep], lam, c0)
        pred = ridge_predict_primal(w, feats[i], c0, clip_b)
        out.append((Fraction(ys[i]) - pred) ** 2)
    return out


def loo_risk_primal(feats, ys, lam, c0=0, clip_b=None):
    """The LOO risk ``(1/n) sum_i (y_i - yhat_{-i}(x_i))^2``."""
    errs = loo_errors_primal(feats, ys, lam, c0, clip_b)
    return sum(errs) / len(errs)


def _check_l1(range_width, kappa, lam):
    if range_width <= 0 or kappa <= 0 or lam <= 0:
        raise ValueError("range_width, kappa and lam must be positive")


def _check_delta(delta):
    if not 0 < delta < 1:
        raise ValueError("need 0 < delta < 1")


def ridge_pred_bound(range_width, kappa, lam):
    """``F = sqrt(kappa b^2 / (4 lam))``, ``b = R/2``: ``|phi(x) . w| <= F`` for every ridge fit."""
    _check_l1(range_width, kappa, lam)
    b = range_width / 2
    return sqrt(kappa * b * b / (4 * lam))


def loo_ci_constants(range_width, kappa, lam, clip=True):
    """Constants of Result L1: ``b, F, M, B, Q`` and the loss Lipschitz constant ``sigma_g``.

    ``M = b`` if the predictions are clipped to the label interval and ``M = F`` otherwise;
    ``B = (M + b)^2`` bounds one squared error (``B = R^2`` when clipped);
    ``sigma_g = 2 (M + b)`` is the Lipschitz constant of the loss in the prediction and
    ``Q = sigma_g * 2 (F + b) kappa / lam`` is the stability term.
    """
    _check_l1(range_width, kappa, lam)
    b = range_width / 2
    f = ridge_pred_bound(range_width, kappa, lam)
    m = b if clip else f
    sigma_g = 2 * (m + b)
    return {
        "b": b,
        "F": f,
        "M": m,
        "B": (m + b) ** 2,
        "sigma_g": sigma_g,
        "Q": sigma_g * 2 * (f + b) * kappa / lam,
    }


def loo_ci_halfwidth(n, range_width, kappa, lam, delta, clip=True):
    """Half-width ``(B + Q) sqrt(log(2/delta) / (2 n))``: with probability at least ``1 - delta``,
    ``|LOO_n - E R(fhat_{n-1})| <=`` this, for every law on labels in an interval of length ``R``."""
    if n < 2:
        raise ValueError("need n >= 2")
    _check_delta(delta)
    c = loo_ci_constants(range_width, kappa, lam, clip)
    return (c["B"] + c["Q"]) * sqrt(log(2 / delta) / (2 * n))


def loo_risk_interval(loo, n, range_width, kappa, lam, delta, clip=True):
    """Two-sided interval for ``E R(fhat_{n-1})`` from the observed LOO risk (intersected with
    the a priori range ``[0, B]`` of a risk)."""
    c = loo_ci_constants(range_width, kappa, lam, clip)
    h = loo_ci_halfwidth(n, range_width, kappa, lam, delta, clip)
    return max(0.0, loo - h), min(c["B"], loo + h)


def loo_samples_needed(target, range_width, kappa, lam, delta, clip=True):
    """Least ``n`` with ``loo_ci_halfwidth <= target``."""
    if target <= 0:
        raise ValueError("target must be positive")
    _check_delta(delta)
    c = loo_ci_constants(range_width, kappa, lam, clip)
    return max(2, ceil((c["B"] + c["Q"]) ** 2 * log(2 / delta) / (2 * target**2)))


def replace_stability(n_points, range_width, kappa, lam):
    """Sup-norm change ``2 (F + b) kappa / (N lam)`` of the ridge prediction when one of ``N`` points
    is replaced (before clipping, which is 1-Lipschitz)."""
    _check_l1(range_width, kappa, lam)
    if n_points < 1:
        raise ValueError("need at least one point")
    f = ridge_pred_bound(range_width, kappa, lam)
    return 2 * (f + range_width / 2) * kappa / (n_points * lam)


def removal_stability(n_points, range_width, kappa, lam):
    """Sup-norm distance between the ridge fit on ``N + 1`` points and the fit on its first ``N``:
    ``sqrt(kappa) (b sqrt(lam)/2 + (F + b) sqrt(kappa)) / (N lam)``, ``N = n_points``."""
    _check_l1(range_width, kappa, lam)
    if n_points < 1:
        raise ValueError("need at least one point")
    b = range_width / 2
    f = ridge_pred_bound(range_width, kappa, lam)
    return sqrt(kappa) * (b * sqrt(lam) / 2 + (f + b) * sqrt(kappa)) / (n_points * lam)


def fit_risk_halfwidth(n, range_width, kappa, lam, delta, clip=True):
    """Half-width around the LOO risk for the risk ``R(fhat_n)`` of the fit on all ``n`` points:
    ``(B + 2 Q) sqrt(log(2/delta) / (2 n)) + sigma_g * removal_stability(n - 1)``."""
    if n < 2:
        raise ValueError("need n >= 2")
    _check_delta(delta)
    c = loo_ci_constants(range_width, kappa, lam, clip)
    dev = (c["B"] + 2 * c["Q"]) * sqrt(log(2 / delta) / (2 * n))
    return dev + c["sigma_g"] * removal_stability(n - 1, range_width, kappa, lam)


def loo_normal_halfwidth(sd, n, delta):
    """The normal approximation ``z_{1 - delta/2} sd / sqrt(n)`` (not a finite-sample bound)."""
    if sd < 0 or n < 1:
        raise ValueError("need sd >= 0 and n >= 1")
    _check_delta(delta)
    return NormalDist().inv_cdf(1 - delta / 2) * sd / sqrt(n)


def holdout_halfwidth(n_test, range_width, delta):
    """Exact Hoeffding half-width ``R^2 sqrt(log(2/delta) / (2 n_test))`` for the risk of a fit
    that is independent of ``n_test`` held-out points (clipped losses lie in ``[0, R^2]``)."""
    if n_test < 1:
        raise ValueError("need n_test >= 1")
    _check_delta(delta)
    if range_width <= 0:
        raise ValueError("range_width must be positive")
    return split_hoeffding_slack(range_width / 2, n_test, 2, delta)


def holdout_risk_interval(test_mse, n_test, range_width, delta):
    """Exact two-sided interval ``[R_lo, R_up]`` (probability at least ``1 - delta``) for the risk of
    a fit that is independent of ``n_test`` held-out points with clipped losses in ``[0, R^2]``,
    intersected with the a priori range ``[0, R^2]``. This is the usable ``R_lo, R_up`` of Result T7."""
    if test_mse < 0:
        raise ValueError("test_mse must be non-negative")
    h = holdout_halfwidth(n_test, range_width, delta)
    return max(0.0, test_mse - h), min(range_width**2, test_mse + h)


def holdout_breakeven_fraction(range_width, kappa, lam):
    """``rho* = (B / (B + Q))^2`` for clipped predictions: a holdout of fraction ``rho`` of the
    sample has half-width at most the LOO half-width iff ``rho >= rho*`` (same ``n`` and ``delta``)."""
    c = loo_ci_constants(range_width, kappa, lam, True)
    return (c["B"] / (c["B"] + c["Q"])) ** 2


def holdout_transfer_cost(n, n_train, range_width, kappa, lam, clip=True):
    """Deterministic bound on ``|R(fhat_n) - R(fhat_{n_train})|`` when the fit on ``n_train`` points
    is a sub-fit of the fit on ``n`` (a chain of one-point removals):
    ``sigma_g * sum_{N = n_train}^{n-1} removal_stability(N)``. It does not shrink with ``n`` for a
    fixed fraction, so refitting on all data cannot inherit a holdout certificate cheaply."""
    if not 1 <= n_train <= n:
        raise ValueError("need 1 <= n_train <= n")
    c = loo_ci_constants(range_width, kappa, lam, clip)
    return c["sigma_g"] * sum(
        removal_stability(k, range_width, kappa, lam) for k in range(n_train, n)
    )


# ---------------------------------------------------------------------------------------------
# Result L2 (2026-12-07): sharper stability constant for L1 and progressive validation.
# ---------------------------------------------------------------------------------------------


def loo_stability_term_cs(n, range_width, kappa, lam, clip=True):
    """Cauchy-Schwarz stability term ``Q_cs = sigma_g (1 + kappa/(N lam)) 2 (F + b) sqrt(kappa/lam)``,
    ``N = n - 1`` (Result L2 (i)). Replacing one of ``n`` points changes ``LOO_n`` by at most
    ``(B + Q_cs)/n``; it replaces the worst-case term ``Q`` of L1 (``kappa/lam`` becomes
    ``(1 + kappa/(N lam)) sqrt(kappa/lam)``). Both are valid, so the smaller one may be used."""
    if n < 2:
        raise ValueError("need n >= 2")
    c = loo_ci_constants(range_width, kappa, lam, clip)
    big_n = n - 1
    return c["sigma_g"] * (1 + kappa / (big_n * lam)) * 2 * (c["F"] + c["b"]) * sqrt(kappa / lam)


def loo_ci_halfwidth_cs(n, range_width, kappa, lam, delta, clip=True):
    """``(B + min(Q, Q_cs)) sqrt(log(2/delta)/(2n))``: L1 with the smaller valid stability term."""
    if n < 2:
        raise ValueError("need n >= 2")
    _check_delta(delta)
    c = loo_ci_constants(range_width, kappa, lam, clip)
    q = min(c["Q"], loo_stability_term_cs(n, range_width, kappa, lam, clip))
    return (c["B"] + q) * sqrt(log(2 / delta) / (2 * n))


def loo_stability_term_cs_sharp(n, range_width, kappa, lam, clip=True):
    """Sharper Cauchy-Schwarz stability term ``Q_cs / 2`` (Result L2 (i), 2026-12-07 sharpening):
    ``sum_j (psi_j . z)^2 <= |p|^2/(4 mu)`` (the quadratic form ``z^T (A - mu I) z`` with
    ``A z = p`` is at most ``|p|^2/(4 mu)`` since ``s/(s + mu)^2 <= 1/(4 mu)``), which halves the
    constant of ``loo_stability_term_cs``. Lean: ``QcsSharp``, ``looF_bdd_diff_csSharp``."""
    return loo_stability_term_cs(n, range_width, kappa, lam, clip) / 2


def loo_ci_halfwidth_cs_sharp(n, range_width, kappa, lam, delta, clip=True):
    """``(B + min(Q, Q_cs/2)) sqrt(log(2/delta)/(2n))``: L1 with the smallest proved stability term."""
    if n < 2:
        raise ValueError("need n >= 2")
    _check_delta(delta)
    c = loo_ci_constants(range_width, kappa, lam, clip)
    q = min(c["Q"], loo_stability_term_cs_sharp(n, range_width, kappa, lam, clip))
    return (c["B"] + q) * sqrt(log(2 / delta) / (2 * n))


def constant_feature_loo_law(n, p, lam_over_kappa, b=Fraction(1, 2)):
    """Exact law of ``LOO_n`` for ridge with the constant feature ``phi = sqrt(kappa)`` on labels
    ``+-b`` with ``P(y = b) = p`` (so ``kappa = 1`` after scaling and the fit is a shrunken mean:
    prediction ``rho * ybar_{-i}``, ``rho = 1/(1 + lam/kappa)``, never clipped). Returns a list of
    ``(probability, LOO_n)`` pairs, one per count ``k`` of ``+b`` labels (Result L2, two-point
    construction). Exact Fractions if ``p`` and ``lam_over_kappa`` are Fractions."""
    if n < 2 or not 0 <= p <= 1 or lam_over_kappa <= 0:
        raise ValueError("need n >= 2, p in [0, 1], lam/kappa > 0")
    rho = 1 / (1 + lam_over_kappa)
    out = []
    for k in range(n + 1):
        s_sum = b * (2 * k - n)
        e_plus = (b - rho * (s_sum - b) / (n - 1)) ** 2
        e_minus = (-b - rho * (s_sum + b) / (n - 1)) ** 2
        loo = (k * e_plus + (n - k) * e_minus) / n
        out.append((comb(n, k) * p**k * (1 - p) ** (n - k), loo))
    return out


def binomial_tv(n, p0, p1):
    """Total variation distance between the laws of ``n`` i.i.d. Bernoulli(p0) and Bernoulli(p1)
    samples (it equals the TV of the counts, a sufficient statistic)."""
    return (
        sum(
            abs(comb(n, k) * (p0**k * (1 - p0) ** (n - k) - p1**k * (1 - p1) ** (n - k)))
            for k in range(n + 1)
        )
        / 2
    )


def eb_psi(lam):
    """``psi_E(lam) = -log(1 - lam) - lam`` for ``0 <= lam < 1``."""
    if not 0 <= lam < 1:
        raise ValueError("need 0 <= lam < 1")
    return -log(1 - lam) - lam


def predictable_centres(unit_values):
    """Predictable centres ``m_s = (1/2 + sum_{r<s} Y_r)/s`` in ``[0, 1]`` (``s = 1, 2, ...``)."""
    out, total = [], 0.0
    for s, v in enumerate(unit_values, start=1):
        out.append((0.5 + total) / s)
        total += v
    return out


def eb_unit_halfwidth(unit_values, delta, grid_size=16):
    """Empirical-Bernstein half-width (in units of the range) for the mean of the conditional
    means of ``[0,1]``-valued adapted variables (Result L2 (ii)): with probability at least
    ``1 - delta``, ``|mean(Y) - mean(mu)| <= min_k (log(2K/delta) + psi_E(l_k) V)/(l_k T)``,
    ``l_k = 0.9 * 2^{-k}``, ``K = grid_size``, ``V = sum (Y_s - m_s)^2``, ``m_s`` predictable."""
    _check_delta(delta)
    t = len(unit_values)
    if t < 1 or grid_size < 1 or any(not 0 <= v <= 1 for v in unit_values):
        raise ValueError("need values in [0, 1] and a positive grid")
    cen = predictable_centres(unit_values)
    v_sum = sum((y - m) ** 2 for y, m in zip(unit_values, cen))
    lg = log(2 * grid_size / delta)
    return min(
        (lg + eb_psi(lam) * v_sum) / (lam * t) for lam in (0.5 ** (k + 1) for k in range(grid_size))
    )


def progressive_validation_interval(losses, range_width, delta, grid_size=16):
    """Interval for ``(1/T) sum_s R(fhat_{t0+s-1})``, the mean risk of the prefix fits, from the
    sequential losses ``losses[s] = (y_{t0+s} - fhat_{t0+s-1}(x_{t0+s}))^2`` (clipped predictions,
    labels in an interval of length ``range_width``; losses lie in ``[0, R^2]``). Returns
    ``(lo, hi, mean_loss, halfwidth)`` with ``[lo, hi]`` intersected with ``[0, R^2]``."""
    big_b = range_width**2
    if range_width <= 0 or any(not 0 <= v <= big_b * (1 + 1e-12) for v in losses):
        raise ValueError("losses must lie in [0, R^2]")
    unit = [min(1.0, v / big_b) for v in losses]
    h = eb_unit_halfwidth(unit, delta, grid_size) * big_b
    mean = sum(unit) / len(unit) * big_b
    return max(0.0, mean - h), min(big_b, mean + h), mean, h


def prefix_losses(feats, ys, lam, t0=1, c0=0.0, clip_b=None):
    """Sequential losses ``(y_{t+1} - fhat_t(x_{t+1}))^2`` for ``t = t0, ..., n-1`` where ``fhat_t``
    is the ridge fit on the first ``t`` points (penalty ``t lam``), in floating point (``m x m``
    Gauss solves on an incrementally updated Gram matrix)."""
    n = len(feats)
    if not 1 <= t0 < n or len(ys) != n or lam <= 0:
        raise ValueError("need 1 <= t0 < n, matching labels and lam > 0")
    m = len(feats[0])
    gram_m = [[0.0] * m for _ in range(m)]
    rhs = [0.0] * m
    out = []
    for t in range(1, n):
        f, y = feats[t - 1], ys[t - 1] - c0
        for i in range(m):
            rhs[i] += f[i] * y
            for j in range(m):
                gram_m[i][j] += f[i] * f[j]
        if t < t0:
            continue
        a = [[gram_m[i][j] + (t * lam if i == j else 0.0) for j in range(m)] for i in range(m)]
        w = _float_solve(a, rhs)
        pred = sum(p * wi for p, wi in zip(feats[t], w))
        if clip_b is not None:
            pred = max(-clip_b, min(clip_b, pred))
        out.append((ys[t] - c0 - pred) ** 2)
    return out


def _float_solve(a, b):
    """Gaussian elimination with partial pivoting (small SPD systems)."""
    n = len(b)
    m = [row[:] + [b[i]] for i, row in enumerate(a)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(m[r][c]))
        m[c], m[p] = m[p], m[c]
        for r in range(c + 1, n):
            fac = m[r][c] / m[c][c]
            for k in range(c, n + 1):
                m[r][k] -= fac * m[c][k]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        x[r] = (m[r][n] - sum(m[r][k] * x[k] for k in range(r + 1, n))) / m[r][r]
    return x


# ---------------------------------------------------------------------------------------------
# Result L2 (v) (2026-12-07): a data-dependent transfer from the prefix fits to the deployed fit.
# ---------------------------------------------------------------------------------------------


def prefix_weights(feats, ys, lam, t0=1, c0=0.0):
    """Ridge weights ``w_t`` of the fits on the first ``t`` points (penalty ``t lam``, labels
    centred by ``c0``) for ``t = t0, ..., n - 1``, and the weights ``w_n`` of the fit on all
    ``n`` points. Returns ``(prefix, w_n)`` (floating point; same incremental Gram scheme as
    ``prefix_losses``)."""
    n = len(feats)
    if not 1 <= t0 < n or len(ys) != n or lam <= 0:
        raise ValueError("need 1 <= t0 < n, matching labels and lam > 0")
    m = len(feats[0])
    gram_m = [[0.0] * m for _ in range(m)]
    rhs = [0.0] * m
    out, w_n = [], None
    for t in range(1, n + 1):
        f, y = feats[t - 1], ys[t - 1] - c0
        for i in range(m):
            rhs[i] += f[i] * y
            for j in range(m):
                gram_m[i][j] += f[i] * f[j]
        if t < t0:
            continue
        a = [[gram_m[i][j] + (t * lam if i == j else 0.0) for j in range(m)] for i in range(m)]
        w = _float_solve(a, rhs)
        if t < n:
            out.append(w)
        else:
            w_n = w
    return out, w_n


def risk_transfer_bound(w, w_other, range_width, kappa, clip=True, pred_bound=None):
    """Theorem T: for every law with labels in an interval of length ``R`` and features with
    ``|phi|^2 <= kappa``, ``|R(w) - R(w')| <= sigma_g sqrt(kappa) |w - w'|_2`` where
    ``sigma_g = 2 (M + b)`` (``M = b`` if the predictor is clipped; otherwise ``M = pred_bound``
    must bound ``|phi . w|`` and ``|phi . w'|``, e.g. ``F`` of ``ridge_pred_bound``)."""
    b = range_width / 2
    if clip:
        m = b
    elif pred_bound is None:
        raise ValueError("unclipped predictors need pred_bound")
    else:
        m = pred_bound
    dist = sqrt(sum((u - v) ** 2 for u, v in zip(w, w_other)))
    return 2 * (m + b) * sqrt(kappa) * dist


def transfer_bound(weights_prefix, w_n, range_width, kappa, clip=True, pred_bound=None):
    """``Theta = (1/T) sum_t sigma_g sqrt(kappa) |w_n - w_t|``: a deterministic, computable bound on
    ``|R(ghat_n) - (1/T) sum_t R(ghat_t)|`` (Theorem T averaged over the prefix fits)."""
    if not weights_prefix:
        raise ValueError("need at least one prefix fit")
    return sum(
        risk_transfer_bound(w, w_n, range_width, kappa, clip, pred_bound) for w in weights_prefix
    ) / len(weights_prefix)


def deployed_risk_interval(feats, ys, lam, delta, range_width, kappa, t0=1, c0=0.0, grid_size=16):
    """Interval for ``R(ghat_n)``, the risk of the ridge fit on all ``n`` points: with probability
    at least ``1 - delta`` (progressive validation, L2 (iii)) it contains ``R(ghat_n)`` whenever
    the sample is i.i.d. with labels in ``[c0 - R/2, c0 + R/2]`` and ``|phi|^2 <= kappa``:
    ``|R(ghat_n) - mean_loss| <= B * eb_unit_halfwidth + Theta``. Returns
    ``(lo, hi, mean_loss, pv_halfwidth, theta)`` with ``[lo, hi]`` intersected with ``[0, R^2]``.
    Predictions are clipped to the label interval (``M = b``, ``B = R^2``)."""
    b = range_width / 2
    losses = prefix_losses(feats, ys, lam, t0=t0, c0=c0, clip_b=b)
    _, _, mean, h = progressive_validation_interval(losses, range_width, delta, grid_size)
    prefix, w_n = prefix_weights(feats, ys, lam, t0=t0, c0=c0)
    theta = transfer_bound(prefix, w_n, range_width, kappa, True)
    big_b = range_width**2
    return max(0.0, mean - h - theta), min(big_b, mean + h + theta), mean, h, theta
