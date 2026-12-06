"""Exact oracles for the Robertson uncertainty relation, the Heisenberg-scaling QFI bound,
no-cloning overlap constraints, classical Fuchs-van de Graaf, and an affine depolarizing formula.

Complex amplitudes are exact Gaussian rationals (``Cx``).  Matrices are lists of rows.  The
Lean counterparts are in ``formal/Formal/Physics/QuantumBounds.lean``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from typing import Sequence

from mpmath import iv


@dataclass(frozen=True)
class Cx:
    """Gaussian rational ``re + i im``."""

    re: Fraction
    im: Fraction = Fraction(0)

    def __add__(self, o: "Cx") -> "Cx":
        return Cx(self.re + o.re, self.im + o.im)

    def __sub__(self, o: "Cx") -> "Cx":
        return Cx(self.re - o.re, self.im - o.im)

    def __mul__(self, o: "Cx") -> "Cx":
        return Cx(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self) -> "Cx":
        return Cx(self.re, -self.im)

    def abs2(self) -> Fraction:
        return self.re * self.re + self.im * self.im


ZERO = Cx(Fraction(0))
ONE = Cx(Fraction(1))


def cx(re: int | Fraction, im: int | Fraction = 0) -> Cx:
    """Build a ``Cx`` from ints or Fractions."""
    return Cx(Fraction(re), Fraction(im))


Vec = Sequence[Cx]
Mat = Sequence[Sequence[Cx]]


def inner(u: Vec, v: Vec) -> Cx:
    """``<u, v> = sum conj(u_i) v_i`` (conjugate-linear in the first slot)."""
    if len(u) != len(v):
        raise ValueError("length mismatch")
    acc = ZERO
    for a, b in zip(u, v):
        acc = acc + a.conj() * b
    return acc


def mat_vec(a: Mat, v: Vec) -> list[Cx]:
    """Matrix-vector product."""
    if any(len(r) != len(v) for r in a):
        raise ValueError("shape mismatch")
    return [inner([c.conj() for c in row], v) for row in a]


def mat_mul(a: Mat, b: Mat) -> list[list[Cx]]:
    """Matrix product."""
    if not a or any(len(r) != len(b) for r in a):
        raise ValueError("shape mismatch")
    cols = list(zip(*b))
    return [[inner([c.conj() for c in row], list(col)) for col in cols] for row in a]


def mat_sub(a: Mat, b: Mat) -> list[list[Cx]]:
    """Entrywise difference."""
    return [[x - y for x, y in zip(r, s)] for r, s in zip(a, b)]


def is_hermitian(a: Mat) -> bool:
    """``A == A^dagger`` exactly."""
    n = len(a)
    return all(len(r) == n for r in a) and all(
        a[i][j] == a[j][i].conj() for i in range(n) for j in range(n)
    )


def is_unit(psi: Vec) -> bool:
    """Exact unit norm."""
    return sum((c.abs2() for c in psi), Fraction(0)) == 1


def _check(a: Mat, psi: Vec) -> None:
    if not is_hermitian(a):
        raise ValueError("matrix must be Hermitian")
    if not is_unit(psi):
        raise ValueError("state must be a unit vector")
    if len(a) != len(psi):
        raise ValueError("dimension mismatch")


def expectation(a: Mat, psi: Vec) -> Fraction:
    """``<psi, A psi>`` (real for Hermitian ``A``; exact)."""
    _check(a, psi)
    z = inner(psi, mat_vec(a, psi))
    assert z.im == 0
    return z.re


def variance(a: Mat, psi: Vec) -> Fraction:
    """``||A psi - <A> psi||^2`` (the Lean ``variance``)."""
    m = expectation(a, psi)
    r = [x - Cx(m) * y for x, y in zip(mat_vec(a, psi), psi)]
    return sum((c.abs2() for c in r), Fraction(0))


def variance_moments(a: Mat, psi: Vec) -> Fraction:
    """``<A^2> - <A>^2`` computed from matrix powers: an independent route to ``variance``."""
    m = expectation(a, psi)
    return inner(psi, mat_vec(mat_mul(a, a), psi)).re - m * m


def commutator_expectation(a: Mat, b: Mat, psi: Vec) -> Cx:
    """``<psi, (AB - BA) psi>`` using the matrix commutator."""
    _check(a, psi)
    _check(b, psi)
    return inner(psi, mat_vec(mat_sub(mat_mul(a, b), mat_mul(b, a)), psi))


def uncertainty_terms(a: Mat, b: Mat, psi: Vec) -> tuple[Fraction, Fraction, Fraction]:
    """Return ``(Var A * Var B, |<[A,B]>|^2 / 4, |<AB>_c|^2)`` exactly.

    The third term is the Schrodinger bound ``|<A psi, B psi> - <A><B>|^2``.
    Robertson: second <= first; Schrodinger: third <= first.
    """
    va, vb = variance(a, psi), variance(b, psi)
    comm = commutator_expectation(a, b, psi).abs2() / 4
    cov = inner(mat_vec(a, psi), mat_vec(b, psi)) - Cx(expectation(a, psi) * expectation(b, psi))
    return va * vb, comm, cov.abs2()


def rational_unit_vector(t: Sequence[Fraction]) -> list[Cx]:
    """Unit vector in ``C^n`` (``n = (len(t) + 1) / 2``) from inverse stereographic projection.

    ``t`` has ``2n - 1`` rational coordinates; the image is an exact rational point of ``S^{2n-1}``.
    """
    if len(t) < 1 or (len(t) + 1) % 2:
        raise ValueError("need an odd number 2n-1 of coordinates")
    s = sum((x * x for x in t), Fraction(0))
    pt = [2 * x / (s + 1) for x in t] + [(s - 1) / (s + 1)]
    return [Cx(pt[2 * j], pt[2 * j + 1]) for j in range(len(pt) // 2)]


# --- Heisenberg-scaling bound on the phase quantum Fisher information -------------------------


def law_variance(p: Sequence[Fraction], d: Sequence[Fraction]) -> Fraction:
    """Variance of the values ``d`` under the probability vector ``p`` (exact)."""
    if len(p) != len(d) or not p:
        raise ValueError("equal nonempty lengths required")
    if any(x < 0 for x in p) or sum(p) != 1:
        raise ValueError("p must be a probability vector")
    mu = sum((a * b for a, b in zip(p, d)), Fraction(0))
    return sum((a * (b - mu) ** 2 for a, b in zip(p, d)), Fraction(0))


def jz_eigenvalues(n: int) -> list[Fraction]:
    """``J_z`` eigenvalues on all ``2^n`` computational strings (``false -> +1/2``, ``true -> -1/2``)."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    return [
        sum((Fraction(-1, 2) if b else Fraction(1, 2) for b in s), Fraction(0))
        for s in product((False, True), repeat=n)
    ]


def qfi(n: int, p: Sequence[Fraction]) -> Fraction:
    """Pure-state phase QFI ``4 Var_p(J_z)`` for a computational-basis distribution ``p``."""
    return 4 * law_variance(p, jz_eigenvalues(n))


def ghz_distribution(n: int) -> list[Fraction]:
    """1/2 on all-false, 1/2 on all-true (``n >= 1``)."""
    if n < 1:
        raise ValueError("n must be at least 1")
    p = [Fraction(0)] * (2**n)
    p[0] += Fraction(1, 2)
    p[-1] += Fraction(1, 2)
    return p


def uniform_distribution(n: int) -> list[Fraction]:
    """Computational-basis law of the product state ``|+>^n``."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    return [Fraction(1, 2**n)] * (2**n)


# --- No-cloning ---------------------------------------------------------------------------------


def tensor(u: Vec, v: Vec) -> list[Cx]:
    """Kronecker product of two vectors."""
    return [a * b for a in u for b in v]


def cloner_overlap_feasible(c: Cx) -> bool:
    """Whether ``c = c^2 k`` has a solution with ``|k| <= 1`` for an overlap ``|c| <= 1``.

    Feasible iff ``c = 0`` or ``|c| = 1`` (then ``k = 1/c`` has modulus 1).
    """
    if c.abs2() > 1:
        raise ValueError("overlap of unit vectors has modulus at most 1")
    return c == ZERO or c.abs2() == 1


def cnot_clone_fidelity_on_plus() -> Fraction:
    """Squared overlap between ``CNOT (|+> |0>)`` and ``|+> |+>``; the CNOT cloner copies the
    basis states but not superpositions.  Exact rational computation; equals ``1/2``."""
    plus = [cx(1), cx(1)]  # unnormalised |+> (norm^2 = 2)
    zero = [cx(1), cx(0)]
    state = tensor(plus, zero)  # |00> + |10>, entries indexed (x, y)
    cnot = [state[0], state[1], state[3], state[2]]  # swap |10> <-> |11>
    target = tensor(plus, plus)
    num = inner(target, cnot).abs2()
    den = inner(target, target).re * inner(cnot, cnot).re
    return num / den


# --- Classical Fuchs-van de Graaf (interval arithmetic) ----------------------------------------


def _check_prob(p: Sequence[Fraction]) -> None:
    if not p or any(x < 0 for x in p) or sum(p) != 1:
        raise ValueError("probability vector (exact Fractions summing to 1) required")


def fuchs_van_de_graaf_bounds(p: Sequence[Fraction], q: Sequence[Fraction]):
    """Return ``(1 - sF, TV, sqrt(1 - sF^2))`` with ``sF = sum sqrt(p q)`` as (interval, exact Fraction, interval)."""
    _check_prob(p)
    _check_prob(q)
    if len(p) != len(q):
        raise ValueError("equal lengths required")
    sf = sum(
        (
            iv.sqrt(iv.mpf(a.numerator) * b.numerator / (a.denominator * b.denominator))
            for a, b in zip(p, q)
        ),
        iv.mpf(0),
    )
    tv = sum((abs(a - b) for a, b in zip(p, q)), Fraction(0)) / 2
    return 1 - sf, tv, iv.sqrt(1 - sf * sf)


# --- Affine depolarizing formula -----------------------------------------------------------------


def depolarizing_output_fidelity(depol_p: Fraction, dim_d: int, fid_in: Fraction) -> Fraction:
    """The affine formula ``(1 - p) F_in + p / d`` (elementary arithmetic)."""
    if not (0 < depol_p < 1) or dim_d < 2 or not (Fraction(1, dim_d) < fid_in <= 1):
        raise ValueError("invalid depolarizing parameters")
    return (1 - depol_p) * fid_in + depol_p / dim_d


def reference_overlap_after_depolarizing(
    depol_p: Fraction, dim_d: int, fid_in: Fraction
) -> Fraction:
    """Matrix computation of ``<psi| ((1-p) rho + p I/d) |psi>`` for the input
    ``rho = F |psi><psi| + (1-F)/(d-1) (I - |psi><psi|)`` and ``psi = e_0``; equals the affine
    formula (an independent derivation of the arithmetic, for overlap with a pure reference)."""
    if not (0 < depol_p < 1) or dim_d < 2 or not (0 <= fid_in <= 1):
        raise ValueError("invalid depolarizing parameters")
    rho = [[Fraction(0)] * dim_d for _ in range(dim_d)]
    rho[0][0] = fid_in
    for i in range(1, dim_d):
        rho[i][i] = (1 - fid_in) / (dim_d - 1)
    out = [
        [(1 - depol_p) * rho[i][j] + (depol_p / dim_d if i == j else 0) for j in range(dim_d)]
        for i in range(dim_d)
    ]
    return out[0][0]
