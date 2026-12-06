"""Exact rational and floating-point oracles for Brier decomposition, log-loss, and calibration."""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction


def brier_calibration_decomp(
    weights: Sequence[Fraction], rates: Sequence[Fraction], preds: Sequence[Fraction]
) -> tuple[Fraction, Fraction, Fraction]:
    """Return (total Brier, refinement sum w q(1-q), calibration sum w (q-p)^2)."""
    if len(weights) == 0 or not (len(weights) == len(rates) == len(preds)):
        raise ValueError("weights, rates, preds must be non-empty and share length")
    if any(w < 0 for w in weights):
        raise ValueError("weights must be nonnegative")
    total = sum(
        (
            w * (q * (1 - p) ** 2 + (1 - q) * p**2)
            for w, q, p in zip(weights, rates, preds, strict=True)
        ),
        Fraction(0),
    )
    refine = sum((w * q * (1 - q) for w, q in zip(weights, rates, strict=True)), Fraction(0))
    calib = sum(
        (w * (q - p) ** 2 for w, q, p in zip(weights, rates, preds, strict=True)), Fraction(0)
    )
    return total, refine, calib


def binary_cross_entropy(q: float, p: float) -> float:
    """Expected binary log-loss -(q ln p + (1 - q) ln(1 - p)) for q, p in (0, 1)."""
    if not (0.0 < q < 1.0) or not (0.0 < p < 1.0):
        raise ValueError("q and p must lie strictly in (0, 1)")
    return -(q * math.log(p) + (1.0 - q) * math.log(1.0 - p))


def eps_clip_bounds(eps: float) -> tuple[float, float, float]:
    """Return (worst-case cap ln(1/eps), certainty regret -ln(1-eps), upper bound eps/(1-eps))."""
    if not (0.0 < eps < 0.5):
        raise ValueError("eps must lie strictly in (0, 0.5)")
    return math.log(1.0 / eps), -math.log(1.0 - eps), eps / (1.0 - eps)


def ece_and_cal2(
    weights: Sequence[Fraction], abs_errors: Sequence[Fraction]
) -> tuple[Fraction, Fraction]:
    """Return (ECE = sum w_b e_b, Cal2 = sum w_b e_b^2) for normalized weights and e_b in [0, 1]."""
    if len(weights) == 0 or len(weights) != len(abs_errors):
        raise ValueError("weights and abs_errors must be non-empty and share length")
    if any(w < 0 for w in weights) or sum(weights, Fraction(0)) != Fraction(1):
        raise ValueError("weights must be nonnegative and sum to 1")
    if any(not (0 <= e <= 1) for e in abs_errors):
        raise ValueError("abs_errors must lie in [0, 1]")
    ece = sum((w * e for w, e in zip(weights, abs_errors, strict=True)), Fraction(0))
    cal2 = sum((w * e * e for w, e in zip(weights, abs_errors, strict=True)), Fraction(0))
    return ece, cal2


def brier_expected(q: Fraction, p: Fraction) -> Fraction:
    """Expected Brier loss q (1-p)^2 + (1-q) p^2 of report p when the event has probability q."""
    if not (0 <= q <= 1):
        raise ValueError("q must lie in [0, 1]")
    return q * (1 - p) ** 2 + (1 - q) * p**2


def temperature_scale(logits: Sequence[Fraction], temperature: Fraction) -> list[Fraction]:
    """Divide logits by a strictly positive temperature."""
    if temperature <= 0:
        raise ValueError("temperature must be positive")
    return [z / temperature for z in logits]
