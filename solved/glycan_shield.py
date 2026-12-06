"""Hard-sphere accessibility geometry: probe-center locus, cap solid angle, cap union bound and cleft
clearance.

Model: atoms are open balls, a probe is an open ball of radius r_p > 0, and a probe at center c is
admissible when its ball does not intersect any atom ball. This is a geometric model only; it
makes no statement about any particular molecule or about biological effect.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction

from mpmath import mp, quad, sin

Point = Sequence[Fraction]


def probe_area_inflation_factor(atom_radius: Fraction, probe_radius: Fraction) -> Fraction:
    """Area ratio (1 + r_p / R)^2 of the probe-center sphere (radius R + r_p) to the atom sphere."""
    if atom_radius <= 0 or probe_radius <= 0:
        raise ValueError("atom_radius and probe_radius must be positive")
    return (1 + probe_radius / atom_radius) ** 2


def sq_dist(p: Point, q: Point) -> Fraction:
    """Squared Euclidean distance (exact)."""
    if len(p) != len(q) or len(p) == 0:
        raise ValueError("points must be non-empty and share dimension")
    return sum(((a - b) ** 2 for a, b in zip(p, q, strict=True)), Fraction(0))


def probe_admissible(
    center: Point, atoms: Sequence[tuple[Point, Fraction]], probe_radius: Fraction
) -> bool:
    """True iff the open probe ball at `center` is disjoint from every open atom ball, i.e.
    |center - a| >= R + r_p for each atom (a, R) (checked with squared distances, exactly)."""
    if probe_radius <= 0:
        raise ValueError("probe_radius must be positive")
    for a, radius in atoms:
        if radius <= 0:
            raise ValueError("atom radii must be positive")
        if sq_dist(center, a) < (radius + probe_radius) ** 2:
            return False
    return True


def cap_solid_angle_closed_form(half_angle_rad: float) -> float:
    """2 pi (1 - cos alpha) for alpha in [0, pi]."""
    if not (0.0 <= half_angle_rad <= math.pi):
        raise ValueError("half_angle_rad must lie in [0, pi]")
    return 2.0 * math.pi * (1.0 - math.cos(half_angle_rad))


@mp.workdps(30)
def cap_solid_angle_quadrature(half_angle_rad: float) -> object:
    """Numerical integral of 2 pi sin(theta) over [0, alpha] (mpmath, 30 digits; not a certificate)."""
    if not (0.0 <= half_angle_rad <= math.pi):
        raise ValueError("half_angle_rad must lie in [0, pi]")
    return quad(lambda t: 2 * mp.pi * sin(t), [0, half_angle_rad])


def glycan_cone_solid_angle(half_angle_rad: float) -> tuple[float, float]:
    """Return (solid angle 2*pi*(1 - cos alpha), fractional sphere coverage (1 - cos alpha)/2)
    for alpha in (0, pi)."""
    if not (0.0 < half_angle_rad < math.pi):
        raise ValueError("half_angle_rad must lie strictly in (0, pi)")
    frac = 0.5 * (1.0 - math.cos(half_angle_rad))
    return 4.0 * math.pi * frac, frac


def fibonacci_sphere(n: int) -> list[tuple[float, float, float]]:
    """n nearly uniform points on the unit sphere (floating point; used for sanity checks only)."""
    if n < 1:
        raise ValueError("n must be positive")
    golden = math.pi * (3.0 - math.sqrt(5.0))
    pts = []
    for i in range(n):
        z = 1.0 - 2.0 * (i + 0.5) / n
        r = math.sqrt(max(0.0, 1.0 - z * z))
        pts.append((r * math.cos(golden * i), r * math.sin(golden * i), z))
    return pts


def cap_members(
    points: Sequence[tuple[float, float, float]],
    axis: tuple[float, float, float],
    half_angle_rad: float,
) -> set[int]:
    """Indices of points x with <x, axis> >= cos(alpha) (axis a unit vector)."""
    if not (0.0 <= half_angle_rad <= math.pi):
        raise ValueError("half_angle_rad must lie in [0, pi]")
    if abs(sum(c * c for c in axis) - 1.0) > 1e-9:
        raise ValueError("axis must be a unit vector")
    threshold = math.cos(half_angle_rad)
    return {
        i
        for i, p in enumerate(points)
        if p[0] * axis[0] + p[1] * axis[1] + p[2] * axis[2] >= threshold
    }


def unshielded_count(n_points: int, shields: Sequence[set[int]]) -> int:
    """Number of the n_points indices lying in no shield."""
    covered: set[int] = set()
    for s in shields:
        covered |= s
    return n_points - len(covered)


def union_bound_floor(n_points: int, shields: Sequence[set[int]]) -> int:
    """n_points - sum |S_i|, a lower bound for `unshielded_count` (may be negative)."""
    return n_points - sum(len(s) for s in shields)


def residual_unshielded_area_floor(
    total_area: Fraction, patch_areas: Sequence[Fraction]
) -> Fraction:
    """Union-bound minimum residual accessible area A_tot - sum A_i."""
    if total_area <= 0 or any(a < 0 for a in patch_areas):
        raise ValueError("require total_area > 0 and patch_areas >= 0")
    return total_area - sum(patch_areas, Fraction(0))


def cleft_probe_accessible(
    center_dist: Fraction, r1: Fraction, r2: Fraction, probe_radius: Fraction
) -> bool:
    """True iff a probe ball centered on the segment between two atoms of radii r1, r2 at center
    distance D can avoid both: R1 + R2 + 2 r_p <= D."""
    if r1 <= 0 or r2 <= 0 or probe_radius <= 0 or center_dist < 0:
        raise ValueError("require positive radii and nonnegative distance")
    return r1 + r2 + 2 * probe_radius <= center_dist
