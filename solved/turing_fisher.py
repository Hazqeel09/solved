"""Exact oracles for Turing onset conditions and the Fisher-KPP linear spreading speed.

Scope: 2x2 reaction-diffusion linear algebra (Turing) and the *linear* travelling-wave
criterion for ``u_t = D u_xx + r u``. Nonlinear KPP front existence is not modelled here.
"""

from __future__ import annotations

from fractions import Fraction

from mpmath import iv


def turing_det_poly(
    du: Fraction, dv: Fraction, a: Fraction, b: Fraction, c: Fraction, d: Fraction, q: Fraction
) -> Fraction:
    """Evaluate the diffused Jacobian determinant Du*Dv*q^2 - (Dv*a + Du*d)*q + (a*d - b*c)."""
    if du < 0 or dv < 0 or q < 0:
        raise ValueError("du, dv, and q must be nonnegative")
    return du * dv * q * q - (dv * a + du * d) * q + (a * d - b * c)


def turing_critical_wavenumber_sq(du: Fraction, dv: Fraction, a: Fraction, d: Fraction) -> Fraction:
    """Return q_c = (Dv*a + Du*d) / (2 * Du * Dv), the minimizer of the determinant polynomial."""
    if du <= 0 or dv <= 0:
        raise ValueError("du and dv must be positive")
    return (dv * a + du * d) / (Fraction(2, 1) * du * dv)


def turing_onset_exact(
    du: Fraction, dv: Fraction, a: Fraction, b: Fraction, c: Fraction, d: Fraction
) -> bool:
    """Exact test of "some q > 0 has diffused determinant < 0" for du, dv > 0 and det J > 0.

    Uses the criterion ``Dv*a + Du*d > 2*sqrt(Du*Dv*det J)``, i.e. ``S > 0`` and
    ``S^2 > 4*Du*Dv*det J`` with ``S = Dv*a + Du*d`` (no square root is evaluated).
    """
    det_j = a * d - b * c
    if du <= 0 or dv <= 0 or det_j <= 0:
        raise ValueError("du > 0, dv > 0, and det(J) > 0 required")
    s = dv * a + du * d
    return s > 0 and s * s > 4 * du * dv * det_j


def positive_eigenvalue_exact(
    du: Fraction, dv: Fraction, a: Fraction, b: Fraction, c: Fraction, d: Fraction, q: Fraction
) -> bool:
    """Whether the diffused Jacobian at squared wavenumber q has a positive real eigenvalue.

    Decided from the characteristic polynomial ``l^2 - tr*l + det`` by the sign pattern of its
    coefficients (no root is evaluated): a positive real root exists iff ``det < 0``, or
    ``det >= 0``, ``tr > 0`` and ``tr^2 >= 4*det``.
    """
    tr = (a - du * q) + (d - dv * q)
    det = turing_det_poly(du, dv, a, b, c, d, q)
    if det < 0:
        return True
    return tr > 0 and tr * tr >= 4 * det


def kpp_has_positive_decay_rate(diff_d: Fraction, growth_r: Fraction, speed: Fraction) -> bool:
    """Exact test of "D*l^2 - c*l + r = 0 has a root l > 0", i.e. ``c >= 2*sqrt(D*r)``.

    Evaluated without square roots: ``c >= 0`` and ``c^2 >= 4*D*r``.
    """
    if diff_d <= 0 or growth_r <= 0:
        raise ValueError("diff_d and growth_r must be positive")
    return speed >= 0 and speed * speed >= 4 * diff_d * growth_r


def kpp_decay_rates(diff_d: Fraction, growth_r: Fraction, speed: Fraction):
    """Return the two real roots (as mpmath intervals) of D*l^2 - c*l + r, or None if complex."""
    if diff_d <= 0 or growth_r <= 0:
        raise ValueError("diff_d and growth_r must be positive")
    disc = speed * speed - 4 * diff_d * growth_r
    if disc < 0:
        return None
    w = iv.sqrt(iv.mpf(disc.numerator) / iv.mpf(disc.denominator))
    s = iv.mpf(speed.numerator) / iv.mpf(speed.denominator)
    den = 2 * iv.mpf(diff_d.numerator) / iv.mpf(diff_d.denominator)
    return (s - w) / den, (s + w) / den


def kpp_speed_for_rate(diff_d: Fraction, growth_r: Fraction, lam: Fraction) -> Fraction:
    """Speed c(l) = (D*l^2 + r)/l for which exp(-l*(x - c*t)) solves u_t = D*u_xx + r*u."""
    if diff_d <= 0 or growth_r <= 0 or lam <= 0:
        raise ValueError("diff_d, growth_r and lam must be positive")
    return (diff_d * lam * lam + growth_r) / lam


def kpp_min_speed_interval(diff_d: Fraction, growth_r: Fraction):
    """Return an mpmath interval enclosing the linear spreading speed 2*sqrt(D*r)."""
    if diff_d <= 0 or growth_r <= 0:
        raise ValueError("diff_d and growth_r must be positive")
    prod = iv.mpf(diff_d.numerator * growth_r.numerator) / iv.mpf(
        diff_d.denominator * growth_r.denominator
    )
    return 2 * iv.sqrt(prod)
