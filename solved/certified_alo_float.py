"""Verified float64 certificate for approximate leave-one-out (ALO) in L2-penalised multinomial fits.

The heavy computation (softmax, Hessian, Cholesky factor, inverse factor ``R``, ALO direction
``dt``) is done in numpy float64 and is **not trusted**.  Everything that the certificate claims is
re-established by a *checker* that works only with exact rational numbers (``fractions.Fraction``
built from the IEEE values, plus integer arithmetic): there is no floating-point operation and no
rounding mode in the trusted part.  ``exp`` is enclosed by an exact Taylor/squaring routine whose
correctness lemmas are formalized in ``formal/Formal/Stats/CertifiedALOFloat/Exp.lean``.

What is proved (``results/certified-alo-float/PROOF.md``, Lean ``certified_alo_float``): if all
checks of ``_verify_sample`` pass, then for the exact data ``H`` is positive definite,
``eta_i <= eta_bar < 1``, the hypotheses of the real-number theorem ``certified_alo`` hold, the
exact leave-``i``-out minimiser exists and is unique, and ``||z*_i - alo_logits||_2 <= logit_bound``.
The checks mirror the fields of the Lean structure ``FloatCert`` one by one.

Trusted base: the Python interpreter's exact integer / ``Fraction`` arithmetic, ``math.isqrt``,
and the code in this module's checker (``_Exact``, ``_verify_sample``, ``exp_enclosure``,
``_sqrt_up``, ``_round_up``/``_round_down``).  Not trusted: numpy, the order of operations, the
rounding mode, the quality of ``R`` and ``dt`` (bad ones only make the checks fail).
"""

import math
from fractions import Fraction

import numpy as np

from solved.certified_alo import build_design, num_params, penalty_diagonal

EXP_GRID_BITS = 96
EXP_TERMS = 24
EXP_CLAMP = -200
EXP_MAX = 700
SQRT_BITS = 64

# eta_bar = eta_tilde + t (1 - eta_tilde), tried in increasing order of t.
ETA_MARGINS = tuple(Fraction(1, 1 << e) for e in (33, 26, 20, 13, 7, 3, 1))


class FloatInputError(ValueError):
    """The input is not a finite real number / not a valid problem."""


class CheckFailure(ArithmeticError):
    """A check of the verifier failed: nothing is certified."""


# ----------------------------------------------------------------------------- exact helpers


def exact(value):
    """The exact rational value of an int or IEEE float; rejects NaN, inf and non-numbers."""
    if isinstance(value, (bool, str, bytes)):
        raise FloatInputError("booleans and strings are not numbers")
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, Fraction):
        return value
    try:
        f = float(value)
    except (TypeError, ValueError) as err:
        raise FloatInputError(f"not a number: {value!r}") from err
    if not math.isfinite(f):
        raise FloatInputError(f"non-finite input: {value!r}")
    return Fraction(f)


def _round_up(q, bits):
    """A dyadic ``>= q`` with denominator ``2**bits`` (integer arithmetic)."""
    return Fraction(-((-q.numerator << bits) // q.denominator), 1 << bits)


def _round_down(q, bits):
    """A dyadic ``<= q`` with denominator ``2**bits``."""
    return Fraction((q.numerator << bits) // q.denominator, 1 << bits)


def _sqrt_up(q):
    """A rational ``s >= sqrt(q)`` (``q >= 0``)."""
    if q < 0:
        raise CheckFailure("square root of a negative number")
    if q == 0:
        return Fraction(0)
    scaled = q * (1 << (2 * SQRT_BITS))
    r = math.isqrt(scaled.numerator // scaled.denominator) + 1
    s = Fraction(r, 1 << SQRT_BITS)
    if s * s < q:  # pragma: no cover - cannot happen, kept as a guard on the proof
        raise CheckFailure("internal: sqrt_up not an upper bound")
    return s


def _exp_point(x, terms, bits):
    """``(lo, hi)`` with ``lo <= exp(x) <= hi`` for a Fraction ``x`` with ``-200 <= x <= 700``.

    ``t = x / 2**s`` with ``|t| <= 1/4``; Taylor polynomial of degree ``terms - 1`` with the
    remainder of ``Real.exp_bound`` (``|t|**terms (terms+1) / (terms! terms)``); then ``s``
    outward-rounded squarings (Lean: ``exp_taylor_enclosure``, ``exp_square_chain``)."""
    s = 0
    while abs(x) > Fraction(1 << s, 4):
        s += 1
    t = x / (1 << s)
    term = Fraction(1)
    total = Fraction(0)
    for k in range(terms):
        total += term
        term = term * t / (k + 1)
    err = abs(t) ** terms * Fraction(terms + 1, math.factorial(terms) * terms)
    lo = _round_down(max(Fraction(0), total - err), bits)
    hi = _round_up(total + err, bits)
    for _ in range(s):
        lo, hi = _round_down(lo * lo, bits), _round_up(hi * hi, bits)
    return lo, hi


def exp_lo(x, terms=EXP_TERMS, bits=EXP_GRID_BITS):
    """A dyadic ``0 <= lo <= exp(x)``: uses monotonicity at ``round_down(x)``; ``0`` below the clamp."""
    if x > EXP_MAX:
        raise CheckFailure("exp argument too large")
    if x < EXP_CLAMP:
        return Fraction(0)
    return _exp_point(_round_down(x, bits), terms, bits)[0]


def exp_hi(x, terms=EXP_TERMS, bits=EXP_GRID_BITS):
    """A dyadic ``hi >= exp(x)``: monotonicity at ``round_up(x)``, clamped below at ``EXP_CLAMP``."""
    if x > EXP_MAX:
        raise CheckFailure("exp argument too large")
    return _exp_point(_round_up(max(x, Fraction(EXP_CLAMP)), bits), terms, bits)[1]


def exp_enclosure(x, terms=EXP_TERMS, bits=EXP_GRID_BITS):
    """Rational ``(lo, hi)`` with ``0 <= lo <= exp(x) <= hi``."""
    return exp_lo(x, terms, bits), exp_hi(x, terms, bits)


def softmax_exp_data(zc, zeta):
    """``(shift, elo, ehi)`` with ``elo_c <= exp(zc_c - zeta_c - shift)``,
    ``exp(zc_c + zeta_c - shift) <= ehi_c``, ``elo >= 0`` and ``sum(elo) > 0`` (Lean ``hexp0``)."""
    shift = max(a + b for a, b in zip(zc, zeta, strict=True))
    elo = [exp_lo(a - b - shift) for a, b in zip(zc, zeta, strict=True)]
    ehi = [exp_hi(a + b - shift) for a, b in zip(zc, zeta, strict=True)]
    if sum(elo) <= 0:
        raise CheckFailure("softmax enclosure: lower exp sum is not positive")
    return shift, elo, ehi


def sm_bounds(elo, ehi):
    """Dyadic ``plo <= smLo = elo_c / sum(ehi)`` and ``phi >= smHi = ehi_c / sum(elo)``
    (Lean ``p0lo``/``p0hi``: any rounding in the safe direction is allowed)."""
    s_hi, s_lo = sum(ehi), sum(elo)
    return (
        [_round_down(e / s_hi, EXP_GRID_BITS) for e in elo],
        [_round_up(e / s_lo, EXP_GRID_BITS) for e in ehi],
    )


# ----------------------------------------------------------------------------- matrices (lists)


def _zeros(r, c):
    return [[Fraction(0)] * c for _ in range(r)]


def _mm(a, b):
    out = _zeros(len(a), len(b[0]))
    for r, row in enumerate(a):
        acc = out[r]
        for t, v in enumerate(row):
            if v == 0:
                continue
            brow = b[t]
            for c, w in enumerate(brow):
                if w != 0:
                    acc[c] += v * w
    return out


def _tr(a):
    return [list(col) for col in zip(*a, strict=True)]


def _mv(a, v):
    return [
        sum((x * y for x, y in zip(row, v, strict=True) if x != 0 and y != 0), Fraction(0))
        for row in a
    ]


def _abs_m(a):
    return [[abs(v) for v in row] for row in a]


def _dd_margins(zc, er):
    """Lean ``ddChk``: row margins of Gershgorin after removing the radius ``er``."""
    m = len(zc)
    out = []
    for lrow in range(m):
        off = sum((abs(zc[lrow][k]) + er[lrow][k] for k in range(m) if k != lrow), Fraction(0))
        out.append(zc[lrow][lrow] - er[lrow][lrow] - off)
    return out


def sc_sr(plo, phi):
    """Lean ``Sc``, ``Sr`` (centre/radius of the enclosure of ``diag(pi) - pi pi'``)."""
    k = len(plo)
    sc, sr = _zeros(k, k), _zeros(k, k)
    for c in range(k):
        for d in range(k):
            if c == d:
                lo, hi = plo[c] - phi[c] ** 2, phi[c] - plo[c] ** 2
            else:
                lo, hi = -(phi[c] * phi[d]), -(plo[c] * plo[d])
            sc[c][d], sr[c][d] = (lo + hi) / 2, (hi - lo) / 2
    return sc, sr


# ----------------------------------------------------------------------------- exact problem


class _Exact:
    """The exact problem data (all Fractions): designs ``A_j``, labels, penalty, ``phi_hat``."""

    def __init__(self, x, y, k, lam, phi_hat, intercept):
        if not isinstance(k, int) or k < 2:
            raise FloatInputError("K must be an integer >= 2")
        if intercept not in ("zero_sum", "none"):
            raise FloatInputError("intercept must be 'zero_sum' or 'none'")
        if len(x) == 0 or len(x) != len(y):
            raise FloatInputError("x and y must be non-empty and of equal length")
        p = len(x[0])
        if p == 0 or any(len(row) != p for row in x):
            raise FloatInputError("x must be a non-empty rectangular array")
        for label in y:
            if isinstance(label, bool) or not isinstance(label, (int, np.integer)):
                raise FloatInputError("labels must be integers")
            if not 0 <= int(label) < k:
                raise FloatInputError("label out of range")
        self.n, self.p, self.k, self.intercept = len(x), p, k, intercept
        self.m = num_params(p, k, intercept)
        if len(phi_hat) != self.m:
            raise FloatInputError("phi_hat has the wrong length")
        self.y = [int(v) for v in y]
        self.x = [[exact(v) for v in row] for row in x]
        self.lam_in = exact(lam)
        if self.lam_in < 0:
            raise FloatInputError("lam must be >= 0")
        self.lam = [Fraction(v) for v in penalty_diagonal(p, k, self.lam_in, intercept)]
        self.phi = [exact(v) for v in phi_hat]
        self.a = [
            [[Fraction(v) for v in row] for row in build_design(xr, k, intercept)] for xr in self.x
        ]


class _Shared:
    """Checks and data that do not depend on the sample ``i`` (Lean: ``hexp0``, ``hH``, ``hnuR``...)."""

    def __init__(self, prob, r_float):
        n, m, k = prob.n, prob.m, prob.k
        self.prob = prob
        self.eta_terms = {}
        if len(r_float) != m or any(len(row) != m for row in r_float):
            raise FloatInputError("R has the wrong shape")
        self.r = [[exact(v) for v in row] for row in r_float]
        self.rabs = _abs_m(self.r)
        self.zc0, self.s0, self.e0lo, self.e0hi = [], [], [], []
        self.plo0, self.phi0 = [], []
        for j in range(n):
            z = [sum(a * b for a, b in zip(row, prob.phi, strict=True)) for row in prob.a[j]]
            shift, elo, ehi = softmax_exp_data(z, [Fraction(0)] * k)
            lo, hi = sm_bounds(elo, ehi)
            self.zc0.append(z)
            self.s0.append(shift)
            self.e0lo.append(elo)
            self.e0hi.append(ehi)
            self.plo0.append(lo)
            self.phi0.append(hi)
        # Hc, Hr (Lean: Hc, Hr)
        self.sc, self.sr = [], []
        hc = _zeros(m, m)
        hr = _zeros(m, m)
        for a in range(m):
            hc[a][a] = prob.lam[a]
        for j in range(n):
            sc, sr = sc_sr(self.plo0[j], self.phi0[j])
            self.sc.append(sc)
            self.sr.append(sr)
            aj = prob.a[j]
            ajabs = _abs_m(aj)
            self.add_sandwich(hc, aj, sc)
            self.add_sandwich(hr, ajabs, sr)
        self.hc, self.hr = hc, hr
        rt, rabst = _tr(self.r), _tr(self.rabs)
        self.zh = _mm(_mm(self.r, hc), rt)
        self.eh = _mm(_mm(self.rabs, hr), rabst)
        margins = _dd_margins(self.zh, self.eh)
        self.delta = min(margins)
        if self.delta <= 0:
            raise CheckFailure("H is not proved positive definite (R H R' not diagonally dominant)")
        # norms of R applied to rows of A_j (nuR), to differences of rows (nuP, psq), columns (nuC)
        self.rows = []  # rows[j][c] = R * row_c(A_j)
        self.nu_r, self.psq, self.nu_p = [], [], []
        for j in range(n):
            rows = [_mv(self.r, prob.a[j][c]) for c in range(k)]
            self.rows.append(rows)
            self.nu_r.append([_sqrt_up(sum(v * v for v in rows[c])) for c in range(k)])
            psq = [[Fraction(0)] * k for _ in range(k)]
            for c in range(k):
                for d in range(k):
                    diff = [u - v for u, v in zip(rows[c], rows[d], strict=True)]
                    psq[c][d] = sum(v * v for v in diff)
            self.psq.append(psq)
            self.nu_p.append([[_sqrt_up(psq[c][d]) for d in range(k)] for c in range(k)])
        self.nu_c = [_sqrt_up(sum(self.r[row][a] ** 2 for row in range(m))) for a in range(m)]

    @staticmethod
    def add_sandwich(target, a, s):
        """target += a' s a  (a is K x m, s is K x K)."""
        k, m = len(a), len(a[0])
        sa = _mm(s, a)
        for c in range(k):
            for u in range(m):
                v = a[c][u]
                if v == 0:
                    continue
                row = sa[c]
                for w in range(m):
                    if row[w] != 0:
                        target[u][w] += v * row[w]


# ----------------------------------------------------------------------------- per sample


def _eta_margins(sh, i, eta_bar, rb_float):
    """Lean ``hMb``: Gershgorin margins of ``Rb (eta_B H - A_i' S_i A_i) Rb'`` (all must be > 0).

    ``Mbc = eta_B Hc - A_i' Sc_i A_i`` and ``Mbr = |eta_B| Hr + |A_i|' Sr_i |A_i|`` as in Lean."""
    prob = sh.prob
    m = prob.m
    if len(rb_float) != m or any(len(row) != m for row in rb_float):
        raise FloatInputError("Rb has the wrong shape")
    if i not in sh.eta_terms:
        ai = prob.a[i]
        t1, t2 = _zeros(m, m), _zeros(m, m)
        sh.add_sandwich(t1, ai, sh.sc[i])
        sh.add_sandwich(t2, _abs_m(ai), sh.sr[i])
        sh.eta_terms[i] = (t1, t2)
    t1, t2 = sh.eta_terms[i]
    mbc = [[eta_bar * sh.hc[u][w] - t1[u][w] for w in range(m)] for u in range(m)]
    mbr = [[abs(eta_bar) * sh.hr[u][w] + t2[u][w] for w in range(m)] for u in range(m)]
    rb = [[exact(v) for v in row] for row in rb_float]
    rbabs = _abs_m(rb)
    z = _mm(_mm(rb, mbc), _tr(rb))
    e = _mm(_mm(rbabs, mbr), _tr(rbabs))
    return _dd_margins(z, e)


def _verify_sample(sh, i, dt_float, eta_bar):
    """All remaining checks of the Lean structure ``FloatCert`` for sample ``i``.

    Returns the result dict; raises ``CheckFailure`` if some check fails.
    """
    prob = sh.prob
    n, m, k = prob.n, prob.m, prob.k
    delta = sh.delta
    one_m_eta = 1 - eta_bar
    if not 0 <= eta_bar < 1:
        raise CheckFailure("eta_bar not in [0, 1)")
    p_scale = delta * one_m_eta  # delta (1 - eta_B)
    dt = [exact(v) for v in dt_float]
    if len(dt) != m:
        raise FloatInputError("dt has the wrong length")
    ai = prob.a[i]
    aiT = _tr(ai)
    aiabsT = _tr(_abs_m(ai))
    # --- residual enclosure (Lean rcen, rrad, hr) and epsilon_p
    gc = [(sh.plo0[i][c] + sh.phi0[i][c]) / 2 - (1 if c == prob.y[i] else 0) for c in range(k)]
    pr = [(sh.phi0[i][c] - sh.plo0[i][c]) / 2 for c in range(k)]
    w = _mv(ai, dt)
    rcen = [
        u - v - t
        for u, v, t in zip(_mv(sh.hc, dt), _mv(aiT, _mv(sh.sc[i], w)), _mv(aiT, gc), strict=True)
    ]
    rrad = [
        u + v + t
        for u, v, t in zip(
            _mv(sh.hr, [abs(v) for v in dt]),
            _mv(aiabsT, _mv(sh.sr[i], [abs(v) for v in w])),
            _mv(aiabsT, pr),
            strict=True,
        )
    ]
    rho_v = [abs(u) + v for u, v in zip(_mv(sh.r, rcen), _mv(sh.rabs, rrad), strict=True)]
    rsq = sum(v * v for v in rho_v)
    eps = _round_up(_sqrt_up(rsq) / p_scale, EXP_GRID_BITS)
    if rsq > (eps * p_scale) ** 2:  # pragma: no cover - guard
        raise CheckFailure("internal: residual bound")
    # --- exp enclosures on the box around the ALO point (Lean hexp1, hpos1)
    phic = [u + v for u, v in zip(prob.phi, dt, strict=True)]
    e1lo, e1hi, s1, plo1, phi1 = {}, {}, {}, {}, {}
    for j in range(n):
        if j == i:
            continue
        z = [sum(a * b for a, b in zip(row, phic, strict=True)) for row in prob.a[j]]
        zeta = [sh.nu_r[j][c] * eps for c in range(k)]
        shift, elo, ehi = softmax_exp_data(z, zeta)
        s1[j], e1lo[j], e1hi[j] = shift, elo, ehi
        plo1[j], phi1[j] = sm_bounds(elo, ehi)
    # --- rho_B, E (hnu P, h rho, hE)
    rho_b = Fraction(0)
    for j in range(n):
        if j == i:
            continue
        aj_dt = _mv(prob.a[j], dt)
        for c in range(k):
            for d in range(k):
                rho_b = max(rho_b, aj_dt[c] - aj_dt[d] + sh.nu_p[j][c][d] * eps)
    big_e = exp_hi(rho_b)
    # --- q_B (hq)
    qmax = Fraction(0)
    for j in range(n):
        if j == i:
            continue
        for c in range(k):
            for d in range(k):
                qmax = max(qmax, sh.psq[j][c][d])
    q_b = _round_up(_sqrt_up(qmax / p_scale), EXP_GRID_BITS)
    # --- gamma_B (hgamma): gcen, grad
    gcen = [prob.lam[a] * phic[a] for a in range(m)]
    grad = [abs(prob.lam[a]) * (sh.nu_c[a] * eps) for a in range(m)]
    for j in range(n):
        if j == i:
            continue
        aj = prob.a[j]
        ajT = _tr(aj)
        ajabsT = _tr(_abs_m(aj))
        gj = [(plo1[j][c] + phi1[j][c]) / 2 - (1 if c == prob.y[j] else 0) for c in range(k)]
        prj = [(phi1[j][c] - plo1[j][c]) / 2 for c in range(k)]
        for a, (u, v) in enumerate(zip(_mv(ajT, gj), _mv(ajabsT, prj), strict=True)):
            gcen[a] += u
            grad[a] += v
    rho_g = [abs(u) + v for u, v in zip(_mv(sh.r, gcen), _mv(sh.rabs, grad), strict=True)]
    gam_b = _round_up(_sqrt_up(sum(v * v for v in rho_g) / p_scale), EXP_GRID_BITS)
    # --- a_B < 1, T_B, L_B, Xi_B
    a_b = q_b * gam_b * big_e
    if a_b >= 1:
        raise CheckFailure("Newton-Kantorovich condition q*gamma*exp(rho) < 1 not proved")
    t_b = _round_up(gam_b * big_e * (1 + a_b / 2 + a_b**2 / (1 - a_b)), EXP_GRID_BITS)
    frob = sum(v * v for c in range(k) for v in sh.rows[i][c])
    l_b = _round_up(frob / p_scale, EXP_GRID_BITS)
    xi_b = _sqrt_up(sum((sh.nu_r[i][c] * eps) ** 2 for c in range(k)))
    bound = xi_b + _sqrt_up(l_b) * t_b
    z_alo = [sum(a * b for a, b in zip(row, phic, strict=True)) for row in ai]
    return {
        "eta_bar": eta_bar,
        "delta": delta,
        "eps": eps,
        "rho_bound": rho_b,
        "q_bound": q_b,
        "gamma_bound": gam_b,
        "a_bound": a_b,
        "tau_bound": t_b,
        "lambda_max_bound": l_b,
        "xi_bound": xi_b,
        "bound_exact": bound,
        "z_alo_exact": z_alo,
    }


# ----------------------------------------------------------------------------- float pipeline


def _float_up(q):
    """A float ``>= q`` (Fraction ``q``), by exact comparison and ``math.nextafter``."""
    f = float(q)
    if Fraction(f) < q:
        f = math.nextafter(f, math.inf)
    return f


def _softmax_np(z):
    e = np.exp(z - z.max())
    return e / e.sum()


class _FloatSide:
    """Untrusted numpy computation: ``R ~ chol(H)^-1``, per-sample ``eta~``, ``dt``, ``Rb``."""

    def __init__(self, prob):
        n, m = prob.n, prob.m
        self.m = m
        self.a_all = [np.array([[float(v) for v in row] for row in prob.a[j]]) for j in range(n)]
        phi = np.array([float(v) for v in prob.phi])
        lam_d = np.array([float(v) for v in prob.lam])
        self.pis, self.ss = [], []
        h = np.diag(lam_d)
        for j in range(n):
            pi = _softmax_np(self.a_all[j] @ phi)
            s = np.diag(pi) - np.outer(pi, pi)
            self.pis.append(pi)
            self.ss.append(s)
            h = h + self.a_all[j].T @ s @ self.a_all[j]
        self.h = (h + h.T) / 2
        chol = np.linalg.cholesky(self.h)
        self.r = np.linalg.solve(chol, np.eye(m))
        self.per = []
        for i in range(n):
            ai = self.a_all[i]
            b = self.r @ ai.T
            eta = float(np.max(np.linalg.eigvals(self.ss[i] @ (b.T @ b)).real))
            g = self.pis[i].copy()
            g[prob.y[i]] -= 1.0
            nmat = self.h - ai.T @ self.ss[i] @ ai
            self.per.append((eta, np.linalg.solve(nmat, ai.T @ g)))

    def rb(self, i, eta_bar):
        """Approximate inverse Cholesky factor of ``eta_bar H - A_i' S_i A_i`` (None if it fails)."""
        ai = self.a_all[i]
        mb = eta_bar * self.h - ai.T @ self.ss[i] @ ai
        try:
            chol = np.linalg.cholesky((mb + mb.T) / 2)
            return np.linalg.solve(chol, np.eye(self.m))
        except np.linalg.LinAlgError:
            return None


def certify_float(
    x, y, k, lam, phi_hat, intercept="zero_sum", _r=None, _dt=None, _eta=None, _rb=None
):
    """Verified ALO bounds for every sample, from a float64 fit ``phi_hat``.

    Returns one dict per sample with ``i, certified, reason`` and, when certified, ``eta``
    (a proved upper bound), ``alo_logits`` (floats, ``A_i (phi_hat + dt)`` rounded),
    ``logit_bound`` (a float: ``||z*_i - alo_logits||_2 <= logit_bound`` for the exact leave-``i``-out
    minimiser, which exists and is unique) and the intermediate bounds.  Invalid inputs (NaN, inf,
    bad shapes, ``lam < 0``) raise ``FloatInputError``.  ``_r``, ``_rb``, ``_dt``, ``_eta`` let tests
    inject hostile approximations (they can only make checks fail, never lie).
    """
    prob = _Exact(x, y, k, lam, phi_hat, intercept)
    n = prob.n

    def fail(reason):
        return [{"i": i, "certified": False, "reason": reason} for i in range(n)]

    try:
        flt = _FloatSide(prob)
    except np.linalg.LinAlgError:
        return fail("float Cholesky/solve failed (Hessian numerically not positive definite)")
    try:
        shared = _Shared(prob, flt.r if _r is None else _r)
    except CheckFailure as err:
        return fail(str(err))
    out = []
    for i in range(n):
        eta_t, dt = flt.per[i]
        if _eta is not None:
            eta_t = _eta
        if _dt is not None:
            dt = _dt[i]
        out.append(_certify_one(shared, flt, i, float(eta_t), dt, _rb))
    return out


def _certify_one(shared, flt, i, eta_t, dt, rb_override):
    if not math.isfinite(eta_t) or eta_t >= 1:
        return {"i": i, "certified": False, "reason": "eta >= 1 (not proved below 1)"}
    if not all(math.isfinite(float(v)) for v in dt):
        return {"i": i, "certified": False, "reason": "non-finite ALO direction"}
    eta_t = max(eta_t, 0.0)
    last = "eta bound not proved"
    for margin in ETA_MARGINS:
        eta_bar = Fraction(eta_t) + margin * (1 - Fraction(eta_t))
        if eta_bar >= 1:
            continue
        rb = flt.rb(i, float(eta_bar)) if rb_override is None else rb_override
        if rb is None:
            continue
        delta_b = min(_eta_margins(shared, i, eta_bar, rb))
        if delta_b <= 0:
            continue
        try:
            res = _verify_sample(shared, i, dt, eta_bar)
        except CheckFailure as err:
            last = str(err)
            continue
        z_exact = res["z_alo_exact"]
        z_float = [float(v) for v in z_exact]
        err = _sqrt_up(sum((a - Fraction(b)) ** 2 for a, b in zip(z_exact, z_float, strict=True)))
        total = res["bound_exact"] + err
        return {
            "i": i,
            "certified": True,
            "reason": None,
            "eta": _float_up(eta_bar),
            "alo_logits": z_float,
            "logit_bound": _float_up(total),
            "logit_bound_exact": total,
            "gamma": _float_up(res["gamma_bound"]),
            "tau": _float_up(res["tau_bound"]),
            "rho": _float_up(res["rho_bound"]),
            "a": _float_up(res["a_bound"]),
            "delta": _float_up(res["delta"]),
        }
    return {"i": i, "certified": False, "reason": last}
