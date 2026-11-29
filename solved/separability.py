"""Sharp AUC ceiling implied by total variation between two distributions.

Companion to ``results/separability-ceiling/PROOF.md``.
"""

from __future__ import annotations


def _check(delta: float) -> float:
    delta = float(delta)
    if not 0.0 <= delta <= 1.0:
        raise ValueError(f"delta must lie in [0, 1], got {delta}")
    return delta


def tv_auc_ceiling(delta: float) -> float:
    """Sharp upper bound on AUC for any score, given TV(P, Q) = delta."""
    d = _check(delta)
    return 0.5 + d - d * d / 2.0


def naive_ceiling(delta: float) -> float:
    """The frequently quoted but incorrect bound (a Bayes *accuracy* ceiling)."""
    return (1.0 + _check(delta)) / 2.0


def construction_auc(delta: float) -> float:
    """AUC of the two-point construction that attains the ceiling.

    Shares mass 1 - delta on a common point and separates the remaining delta perfectly.
    """
    d = _check(delta)
    return 2.0 * d - d * d + 0.5 * (1.0 - d) ** 2
