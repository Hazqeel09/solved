"""Certified approximate leave-one-out (ALO) for L2-penalised multinomial logistic MAP fits.

Model.  Parameters phi in R^m, logits z_j = A_j phi in R^K, loss l_j(phi) = lse(z_j) - z_{j,y_j},
objective F(phi) = sum_j l_j(phi) + (1/2) phi' Lam phi with Lam diagonal and non-negative.
Two parametrisations are built by `build_design`:

* ``intercept="zero_sum"``: phi = (W, beta), z_j = W x_j + C beta, W of size K x p (index c*p + a),
  C a K x (K-1) basis of the zero-sum subspace; W is penalised, beta is not.
* ``intercept="none"``: phi = W only; the caller puts any constant column inside x and every
  coordinate is penalised.

For a point phi_hat (a fit, not necessarily exact) and a sample i, `certify` returns the one-step
Newton ALO logits, the second Newton step (ALO-2) and bounds on the distance to the exact
leave-one-out fit. They are computed in interval arithmetic (mpmath.iv) from the exact gradient of
the leave-i-out objective at the ALO point; the theorems are in
``results/certified-alo-multinomial/PROOF.md``. The bounds enclose the real-number problem defined
by the input numbers. `fit_map` is an independent high-precision Newton solver used as the oracle.
"""

import math

from mpmath import iv, mp, mpf
from mpmath import matrix as mpmatrix

K_DEFAULT_DPS = 40


class CertificationError(ArithmeticError):
    """Raised internally when an interval computation cannot be completed (e.g. a zero pivot)."""


# ----------------------------------------------------------------------------- design


def zero_sum_basis(k):
    """Integer K x (K-1) matrix whose columns span {v : sum v = 0}."""
    basis = [[0] * (k - 1) for _ in range(k)]
    for t in range(k - 1):
        for r in range(t + 1):
            basis[r][t] = 1
        basis[t + 1][t] = -(t + 1)
    return basis


def num_params(p, k, intercept):
    if intercept == "zero_sum":
        return p * k + k - 1
    if intercept == "none":
        return p * k
    raise ValueError("intercept must be 'zero_sum' or 'none'")


def build_design(x_row, k, intercept):
    """The K x m matrix A with logits = A @ phi, as nested lists of integers/numbers."""
    p = len(x_row)
    m = num_params(p, k, intercept)
    a = [[0] * m for _ in range(k)]
    for c in range(k):
        for j in range(p):
            a[c][c * p + j] = x_row[j]
    if intercept == "zero_sum":
        basis = zero_sum_basis(k)
        for c in range(k):
            for t in range(k - 1):
                a[c][p * k + t] = basis[c][t]
    return a


def penalty_diagonal(p, k, lam, intercept):
    m = num_params(p, k, intercept)
    return [lam if idx < p * k else 0 for idx in range(m)]


# ----------------------------------------------------------------------------- oracle (mp)


def _mp_probs(z):
    top = max(z)
    e = [mp.exp(v - top) for v in z]
    total = sum(e)
    return [v / total for v in e]


def mp_loss(z, label):
    top = max(z)
    return top + mp.log(sum(mp.exp(v - top) for v in z)) - z[label]


def _mp_grad_hess(designs, y, lam_diag, phi, idx, k):
    m = len(lam_diag)
    grad = [lam_diag[a] * phi[a] for a in range(m)]
    hess = mpmatrix(m, m)
    for a in range(m):
        hess[a, a] = lam_diag[a]
    for j in idx:
        aj = designs[j]
        z = [sum(aj[c][a] * phi[a] for a in range(m)) for c in range(k)]
        pi = _mp_probs(z)
        resid = [pi[c] - (1 if c == y[j] else 0) for c in range(k)]
        for a in range(m):
            grad[a] += sum(aj[c][a] * resid[c] for c in range(k))
        for c in range(k):
            for d in range(k):
                s = (pi[c] if c == d else 0) - pi[c] * pi[d]
                if s == 0:
                    continue
                for a in range(m):
                    if aj[c][a] == 0:
                        continue
                    for b in range(m):
                        if aj[d][b] != 0:
                            hess[a, b] += aj[c][a] * s * aj[d][b]
    return grad, hess


def _mp_objective(designs, y, lam_diag, phi, idx, k):
    m = len(lam_diag)
    value = sum(lam_diag[a] * phi[a] ** 2 for a in range(m)) / 2
    for j in idx:
        aj = designs[j]
        z = [sum(aj[c][a] * phi[a] for a in range(m)) for c in range(k)]
        value += mp_loss(z, y[j])
    return value


def fit_map(x, y, k, lam, intercept, idx=None, phi0=None, tol=None, maxit=200):
    """Damped Newton solver in mpmath arithmetic for the objective over the samples ``idx``.

    Returns ``(phi, converged)``; ``converged`` means the gradient norm fell below ``tol``.
    The caller sets ``mp.dps``. Used as the exact oracle; never part of a certificate.
    """
    n, p = len(x), len(x[0])
    designs = [build_design(row, k, intercept) for row in x]
    lam_diag = penalty_diagonal(p, k, mpf(lam), intercept)
    m = len(lam_diag)
    idx = list(range(n)) if idx is None else list(idx)
    tol = mpf(10) ** (-(mp.dps - 8)) if tol is None else tol
    phi = [mpf(0)] * m if phi0 is None else [mpf(v) for v in phi0]
    for _ in range(maxit):
        grad, hess = _mp_grad_hess(designs, y, lam_diag, phi, idx, k)
        gnorm = mp.sqrt(sum(v * v for v in grad))
        if gnorm < tol:
            return phi, True
        try:
            step = mp.lu_solve(hess, mpmatrix([-v for v in grad]))
        except ZeroDivisionError:
            return phi, False
        step = [step[a] for a in range(m)]
        t = mpf(1)
        if gnorm > mpf(10) ** -6:
            f0 = _mp_objective(designs, y, lam_diag, phi, idx, k)
            slope = sum(grad[a] * step[a] for a in range(m))
            while t > mpf(10) ** -30:
                trial = [phi[a] + t * step[a] for a in range(m)]
                if (
                    _mp_objective(designs, y, lam_diag, trial, idx, k)
                    <= f0 + mpf("1e-4") * t * slope
                ):
                    break
                t /= 2
        phi = [phi[a] + t * step[a] for a in range(m)]
        if max(abs(v) for v in phi) > mpf(10) ** 8:
            return phi, False
    return phi, False


def exact_loo_logits(x, y, k, lam, intercept, i, phi0=None, tol=None):
    """(logits, loss, converged) of the exact leave-i-out fit, evaluated at sample i."""
    n = len(x)
    idx = [j for j in range(n) if j != i]
    phi, ok = fit_map(x, y, k, lam, intercept, idx=idx, phi0=phi0, tol=tol)
    a_i = build_design(x[i], k, intercept)
    z = [sum(a_i[c][a] * phi[a] for a in range(len(phi))) for c in range(k)]
    return z, mp_loss(z, y[i]), ok


# ----------------------------------------------------------------------------- interval helpers


def _up(v):
    """Upper endpoint of an interval (or the number itself) as an iv point."""
    return iv.mpf(v.b) if hasattr(v, "b") else iv.mpf(v)


def _float_up(v):
    """A float that is >= the upper endpoint of v."""
    hi = v.b if hasattr(v, "b") else mpf(v)
    f = float(hi)
    if mpf(f) < mpf(hi):
        f = math.nextafter(f, math.inf)
    return f


def _mid(v):
    return v.mid if hasattr(v, "mid") else v


def _rad(v):
    return (v.b - v.a) / 2 if hasattr(v, "a") else mpf(0)


def _zeros(r, c):
    return [[iv.mpf(0) for _ in range(c)] for _ in range(r)]


def _eye(n):
    out = _zeros(n, n)
    for a in range(n):
        out[a][a] = iv.mpf(1)
    return out


def _mm(a, b):
    rows, inner, cols = len(a), len(b), len(b[0])
    out = _zeros(rows, cols)
    for r in range(rows):
        for t in range(inner):
            v = a[r][t]
            for c in range(cols):
                out[r][c] += v * b[t][c]
    return out


def _mv(a, v):
    return [sum((a[r][t] * v[t] for t in range(len(v))), iv.mpf(0)) for r in range(len(a))]


def _tr(a):
    return [[a[r][c] for r in range(len(a))] for c in range(len(a[0]))]


def _sub(a, b):
    return [[a[r][c] - b[r][c] for c in range(len(a[0]))] for r in range(len(a))]


def _inverse(a):
    """Interval Gauss-Jordan inverse with pivoting on the midpoint magnitude."""
    n = len(a)
    aug = [list(a[r]) + _eye(n)[r] for r in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(_mid(aug[r][col])))
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        if pv.a <= 0 <= pv.b:
            raise CertificationError("interval pivot contains zero")
        aug[col] = [v / pv for v in aug[col]]
        for r in range(n):
            if r != col:
                f = aug[r][col]
                if f.a == 0 == f.b:
                    continue
                aug[r] = [aug[r][t] - f * aug[col][t] for t in range(2 * n)]
    return [row[n:] for row in aug]


def _positive_definite(h):
    """True when interval Cholesky succeeds, which proves every symmetric matrix whose lower
    triangle lies in the intervals is positive definite."""
    n = len(h)
    low = [[iv.mpf(0)] * n for _ in range(n)]
    for j in range(n):
        s = h[j][j]
        for t in range(j):
            s = s - low[j][t] * low[j][t]
        if s.a <= 0:
            return False
        low[j][j] = iv.sqrt(s)
        for r in range(j + 1, n):
            s = h[r][j]
            for t in range(j):
                s = s - low[r][t] * low[j][t]
            low[r][j] = s / low[j][j]
    return True


def _lambda_max_upper(mat):
    """Upper bound on the largest real eigenvalue of a K x K interval matrix whose eigenvalues are
    real (similar to a PSD matrix). Gershgorin discs after an approximate diagonalisation, with
    the infinity norm as fallback. Returns an iv point >= 0."""
    k = len(mat)
    norm_bound = max(sum((_up(abs(v)) for v in row), iv.mpf(0)).b for row in mat)
    best = norm_bound
    try:
        mid = mpmatrix(k, k)
        for r in range(k):
            for c in range(k):
                mid[r, c] = _mid(mat[r][c])
        _vals, vecs = mp.eig(mid)
        q = [[iv.mpf(mp.re(vecs[r, c])) for c in range(k)] for r in range(k)]
        conj = _mm(_mm(_inverse(q), mat), q)
        gersh = max(
            (_up(conj[r][r]) + sum((_up(abs(conj[r][c])) for c in range(k) if c != r), iv.mpf(0))).b
            for r in range(k)
        )
        best = min(best, gersh)
    except (CertificationError, ZeroDivisionError, ValueError):
        pass
    return iv.mpf(max(best, mpf(0)))


def _softmax(z):
    top = max(_mid(v) for v in z)
    e = [iv.exp(v - top) for v in z]
    total = sum(e, iv.mpf(0))
    return [v / total for v in e]


def _loss(z, label):
    top = max(_mid(v) for v in z)
    total = sum((iv.exp(v - top) for v in z), iv.mpf(0))
    return top + iv.log(total) - z[label]


def _range_upper(vec):
    """Upper bound on max_{c,c'} (v_c - v_c')."""
    best = iv.mpf(0)
    for c in range(len(vec)):
        for d in range(len(vec)):
            if c != d:
                diff = _up(vec[c] - vec[d])
                if diff.a > best.a:
                    best = diff
    return best


def _norm_upper(vec):
    return _up(iv.sqrt(_up(sum((v * v for v in vec), iv.mpf(0)))))


# ----------------------------------------------------------------------------- certificate


def certify(x, y, k, lam, phi_hat, intercept="zero_sum", dps=K_DEFAULT_DPS):
    """Certified ALO for every sample.

    ``phi_hat`` is the point at which the Hessian is taken (any point with a positive definite
    Hessian; the fit need not be exact). Returns a list of dicts, one per sample, with keys
    ``i, certified, reason, eta`` and, when certified, ``alo_logits, alo_loss, logit_bound,
    loss_bound`` (ALO-1: one Newton step), ``alo2_logits, alo2_loss, logit_bound2, loss_bound2``
    (ALO-2), and ``gamma, tau, kappa``. All bounds are rounded upward floats; the statement is
    ``||z*_i - alo_logits||_2 <= logit_bound`` and ``|loss(z*_i) - alo_loss| <= loss_bound`` for
    the exact leave-i-out minimiser, which exists and is unique.
    """
    saved = iv.dps
    iv.dps = dps
    try:
        with mp.workdps(dps):
            return _certify(x, y, k, lam, phi_hat, intercept)
    finally:
        iv.dps = saved


def _uncertified(i, reason, eta=None):
    return {
        "i": i,
        "certified": False,
        "reason": reason,
        "eta": None if eta is None else _float_up(eta),
    }


def _certify(x, y, k, lam, phi_hat, intercept):
    n, p = len(x), len(x[0])
    m = num_params(p, k, intercept)
    lam = iv.mpf(lam)
    lam_diag = [lam if idx < p * k else iv.mpf(0) for idx in range(m)]
    a_all = [[[iv.mpf(v) for v in row] for row in build_design(r, k, intercept)] for r in x]
    phi = [iv.mpf(v) for v in phi_hat]
    z_hat, pi_hat, s_all = [], [], []
    hess = _zeros(m, m)
    for a in range(m):
        hess[a][a] = lam_diag[a]
    for j in range(n):
        z = _mv(a_all[j], phi)
        pi = _softmax(z)
        s = [[(pi[c] if c == d else iv.mpf(0)) - pi[c] * pi[d] for d in range(k)] for c in range(k)]
        z_hat.append(z)
        pi_hat.append(pi)
        s_all.append(s)
        part = _mm(_tr(a_all[j]), _mm(s, a_all[j]))
        for a in range(m):
            for b in range(m):
                hess[a][b] += part[a][b]
    if not _positive_definite(hess):
        return [
            _uncertified(i, "Hessian at phi_hat not proven positive definite") for i in range(n)
        ]
    try:
        hinv = _inverse(hess)
    except CertificationError:
        return [_uncertified(i, "Hessian inverse failed") for i in range(n)]
    gam = [_mm(a_all[j], _mm(hinv, _tr(a_all[j]))) for j in range(n)]
    q_j = []
    for j in range(n):
        best = iv.mpf(0)
        for c in range(k):
            for d in range(c + 1, k):
                val = _up(gam[j][c][c] + gam[j][d][d] - 2 * gam[j][c][d])
                if val.a > best.a:
                    best = val
        q_j.append(_up(iv.sqrt(best)))
    eye_k = _eye(k)
    out = []
    for i in range(n):
        try:
            out.append(
                _certify_one(
                    i, y, k, m, n, a_all, phi, z_hat, pi_hat, s_all, hinv, gam, q_j, lam_diag, eye_k
                )
            )
        except CertificationError as err:
            out.append(_uncertified(i, str(err)))
    return out


def _certify_one(i, y, k, m, n, a_all, phi, z_hat, pi_hat, s_all, hinv, gam, q_j, lam_diag, eye_k):
    s_i, g_i, a_i = s_all[i], gam[i], a_all[i]
    eta = _lambda_max_upper(_mm(g_i, s_i))
    if eta.b >= 1:
        return _uncertified(i, "leverage eta >= 1 (cannot prove leave-i-out Hessian definite)", eta)
    resid_i = [pi_hat[i][c] - (1 if c == y[i] else 0) for c in range(k)]
    inv_sg = _inverse(_sub(eye_k, _mm(s_i, g_i)))
    inv_gs = _inverse(_sub(eye_k, _mm(g_i, s_i)))
    m_i = _mm(g_i, inv_sg)
    lam_m = _lambda_max_upper(m_i)
    h_vec = _mv(inv_sg, resid_i)
    z_alo = [z_hat[i][c] + v for c, v in enumerate(_mv(g_i, h_vec))]
    d = _mv(hinv, _mv(_tr(a_i), h_vec))
    phi_t = [phi[a] + d[a] for a in range(m)]
    grad = [lam_diag[a] * phi_t[a] for a in range(m)]
    rho = iv.mpf(0)
    for j in range(n):
        if j == i:
            continue
        a_j = a_all[j]
        step_j = _mv(a_j, d)
        rho_j = _range_upper(step_j)
        if rho_j.a > rho.a:
            rho = rho_j
        z_t = [z_hat[j][c] + step_j[c] for c in range(k)]
        pi_t = _softmax(z_t)
        for c in range(k):
            r_c = pi_t[c] - (1 if c == y[j] else 0)
            for a in range(m):
                if a_j[c][a].a != 0 or a_j[c][a].b != 0:
                    grad[a] += a_j[c][a] * r_c
    s_vec = _mv(hinv, grad)
    a_vec = _mv(a_i, s_vec)
    c_vec = _mv(inv_gs, a_vec)
    gamma_sq = sum((grad[a] * s_vec[a] for a in range(m)), iv.mpf(0)) + sum(
        (a_vec[c] * v for c, v in enumerate(_mv(s_i, c_vec))), iv.mpf(0)
    )
    gamma = iv.sqrt(_up(gamma_sq)) if _up(gamma_sq).b > 0 else iv.mpf(0)
    gamma = _up(gamma)
    others = [q_j[j] for j in range(n) if j != i]
    q_top = max((v.b for v in others), default=mpf(0))
    q_cap = _up(iv.mpf(q_top) / iv.sqrt(1 - eta))
    a_k = _up(q_cap * gamma * iv.exp(rho))
    if a_k.b >= 1:
        return _uncertified(i, "Newton-Kantorovich condition q*gamma*exp(rho) < 1 not met", eta)
    a_hi = a_k.b
    phi_fun = iv.mpf(1) if a_hi == 0 else -iv.log(1 - iv.mpf(a_hi)) / iv.mpf(a_hi)
    tau = _up(gamma * iv.exp(rho) * _up(phi_fun))
    kappa = _up(rho + q_cap * tau)
    r2 = _up(iv.sqrt(lam_m) * kappa * iv.exp(kappa) * gamma)
    c_norm = _norm_upper(c_vec)
    z_alo2 = [z_alo[c] - c_vec[c] for c in range(k)]
    rep1 = [float(_mid(v)) for v in z_alo]
    rep2 = [float(_mid(v)) for v in z_alo2]
    err1 = _norm_upper([z_alo[c] - iv.mpf(rep1[c]) for c in range(k)])
    err2 = _norm_upper([z_alo2[c] - iv.mpf(rep2[c]) for c in range(k)])
    logit_bound1 = _up(c_norm + r2 + err1)
    logit_bound2 = _up(r2 + err2)
    loss1 = _loss(z_alo, y[i])
    loss2 = _loss(z_alo2, y[i])
    loss1_rep, loss2_rep = float(_mid(loss1)), float(_mid(loss2))
    p2 = _softmax(z_alo2)
    g2 = _norm_upper([p2[c] - (1 if c == y[i] else 0) for c in range(k)])
    h_cap = iv.mpf(min(mpf(1) / 2, _up(max(p2, key=lambda v: v.b) * iv.exp(iv.sqrt(2) * r2)).b))
    rem = _up(r2 * r2 * h_cap / 2)
    first = _up(g2 * r2)
    d0 = loss2 - loss1
    spread = max(_up(d0 + first + rem).b, _up(first - d0).b, mpf(0))
    loss_bound1 = _up(iv.mpf(spread) + _up(abs(loss1 - iv.mpf(loss1_rep))))
    loss_bound2 = _up(first + rem + _up(abs(loss2 - iv.mpf(loss2_rep))))
    return {
        "i": i,
        "certified": True,
        "reason": None,
        "eta": _float_up(eta),
        "alo_logits": rep1,
        "alo_loss": loss1_rep,
        "logit_bound": _float_up(logit_bound1),
        "loss_bound": _float_up(loss_bound1),
        "alo2_logits": rep2,
        "alo2_loss": loss2_rep,
        "logit_bound2": _float_up(logit_bound2),
        "loss_bound2": _float_up(loss_bound2),
        "gamma": _float_up(gamma),
        "tau": _float_up(tau),
        "kappa": _float_up(kappa),
    }
