"""Exact rational models of rounding: a finite floating-point format, uniform grids, recurrences."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property
from math import floor
from typing import Callable, Sequence


def higham_gamma_bound(k: int, u: Fraction) -> Fraction:
    """Return Higham's exact multiplicative rounding constant gamma_k = k*u / (1 - k*u)."""
    if k < 0:
        raise ValueError("k must be non-negative")
    if u < 0:
        raise ValueError("u must be non-negative")
    ku = k * u
    if ku >= 1:
        raise ValueError("k * u must be strictly less than 1")
    return ku / (1 - ku)


def product_relative_error(deltas: Sequence[Fraction]) -> Fraction:
    """Exact relative error |prod_k (1 + delta_k) - 1|."""
    prod = Fraction(1)
    for d in deltas:
        prod *= 1 + d
    return abs(prod - 1)


def hybrid_trunk_diffusion_bound(
    eps_trunk: Fraction,
    lipschitz: Sequence[Fraction],
    u_denoiser: Fraction,
    step_magnitudes: Sequence[Fraction],
) -> Fraction:
    """Exact two-stage amplification bound eps_1 * prod L_j + u_2 * sum M_s prod_{j>s} L_j."""
    if len(lipschitz) != len(step_magnitudes):
        raise ValueError("lipschitz and step_magnitudes must have the same length")
    if eps_trunk < 0 or u_denoiser < 0:
        raise ValueError("eps_trunk and u_denoiser must be non-negative")
    for L, M in zip(lipschitz, step_magnitudes, strict=True):
        if L < 0 or M < 0:
            raise ValueError("lipschitz constants and step magnitudes must be non-negative")
    s_len = len(lipschitz)
    trunk_prod = Fraction(1)
    for L in lipschitz:
        trunk_prod *= L
    denoiser_sum = Fraction(0)
    for s in range(s_len):
        suffix = Fraction(1)
        for j in range(s + 1, s_len):
            suffix *= lipschitz[j]
        denoiser_sum += step_magnitudes[s] * suffix
    return eps_trunk * trunk_prod + u_denoiser * denoiser_sum


def contractive_error_envelope(
    e0: Fraction, rho: Fraction, eta: Fraction, steps: int
) -> tuple[Fraction, Fraction]:
    """Return exact (finite-step bound, asymptotic ceiling) for e_{k+1} <= rho * e_k + eta."""
    if steps < 0:
        raise ValueError("steps must be non-negative")
    if rho < 0 or rho >= 1:
        raise ValueError("rho must lie in [0, 1)")
    if eta < 0:
        raise ValueError("eta must be non-negative")
    rho_k = rho**steps
    finite_bound = rho_k * e0 + ((1 - rho_k) / (1 - rho)) * eta
    asymptotic = rho_k * e0 + eta / (1 - rho)
    return finite_bound, asymptotic


def nearest_grid_point(x: Fraction, spacing: Fraction) -> Fraction:
    """Round x to the nearest multiple of ``spacing`` on the abstract grid spacing*Z (ties up)."""
    if spacing <= 0:
        raise ValueError("spacing must be positive")
    q = x / spacing
    k = floor(q + Fraction(1, 2))
    return k * spacing


def double_rounding_witness(delta_coarse: Fraction, delta_fine: Fraction) -> dict[str, Fraction]:
    """Real numbers x, x1, x2 with |x1-x| <= delta/2, |x2-x1| <= Delta/2, |x2-x| = (Delta+delta)/2.

    Only the two error bounds are asserted; for a witness whose steps are genuine round-to-nearest
    operations on nested grids use ``double_rounding_grid_witness``.
    """
    if delta_coarse <= 0 or delta_fine <= 0:
        raise ValueError("grid spacings must be positive")
    x = delta_coarse / 2 - delta_fine / 2
    x1 = delta_coarse / 2
    x2 = delta_coarse
    return {
        "x": x,
        "x1": x1,
        "x2": x2,
        "stage1_err": abs(x1 - x),
        "stage2_err": abs(x2 - x1),
        "total_err": abs(x2 - x),
        "single_bound": delta_coarse / 2,
    }


def double_rounding_grid_witness(delta: Fraction, m: int) -> dict[str, Fraction]:
    """Witness of the Lean theorem ``double_rounding_grid_witness`` (coarse = 2*m*delta).

    x = Delta/2 - delta/2, x1 = Delta/2 (a nearest point of delta*Z, a tie), x2 = Delta (a nearest
    point of Delta*Z to x1, a tie): total error (Delta+delta)/2 against Delta/2 for one rounding.
    """
    if delta <= 0 or m < 1:
        raise ValueError("delta must be positive and m >= 1")
    coarse = 2 * m * delta
    x = coarse / 2 - delta / 2
    return {"coarse": coarse, "x": x, "x1": coarse / 2, "x2": coarse}


@dataclass(frozen=True)
class FPFormat:
    """Radix-beta format with precision p and exponent range [emin, emax].

    Finite numbers are m * beta^(e-p) with |m| < beta^p and emin <= e <= emax (normal and
    subnormal). Matches the Lean structure ``FPFormat``; no infinities, NaNs or signed zeros.
    """

    beta: int
    p: int
    emin: int
    emax: int

    def __post_init__(self) -> None:
        if self.beta < 2 or self.p < 1 or self.emin > self.emax:
            raise ValueError("need beta >= 2, p >= 1 and emin <= emax")

    @cached_property
    def values(self) -> tuple[Fraction, ...]:
        """All finite numbers of the format, sorted (brute-force enumeration)."""
        out: set[Fraction] = set()
        top = self.beta**self.p
        for e in range(self.emin, self.emax + 1):
            ulp = Fraction(self.beta) ** (e - self.p)
            for m in range(-(top - 1), top):
                out.add(m * ulp)
        return tuple(sorted(out))

    @property
    def unit_roundoff(self) -> Fraction:
        """u = beta^(1-p)/2."""
        return Fraction(self.beta) ** (1 - self.p) / 2

    def in_normal(self, x: Fraction) -> bool:
        """beta^(emin-1) <= |x| < beta^(emax-1)."""
        b = Fraction(self.beta)
        return b ** (self.emin - 1) <= abs(x) < b ** (self.emax - 1)

    def is_float(self, x: Fraction) -> bool:
        return x in set(self.values)

    def nearest(self, x: Fraction) -> list[Fraction]:
        """Every element of the format at minimal distance from x (all tie choices), brute force."""
        best = min(abs(x - y) for y in self.values)
        return [y for y in self.values if abs(x - y) == best]


def fl_product(
    fmt: FPFormat,
    factors: Sequence[Fraction],
    pick: Callable[[list[Fraction]], Fraction] = lambda c: c[0],
) -> list[Fraction]:
    """Partial products P_0 = a_0, P_{i+1} = fl(P_i * a_{i+1}); ``pick`` resolves ties.

    Raises ValueError unless every exact intermediate product lies in the normal range.
    """
    if not factors:
        raise ValueError("need at least one factor")
    partial = [factors[0]]
    for a in factors[1:]:
        exact = partial[-1] * a
        if not fmt.in_normal(exact):
            raise ValueError("exact intermediate product outside the normal range")
        partial.append(pick(fmt.nearest(exact)))
    return partial
