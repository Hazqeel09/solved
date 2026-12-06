"""Exact rational oracles for lossless speculative decoding, acceptance-TV duality, and speedup."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction


def speculative_acceptance_and_marginal(
    target: Sequence[Fraction], draft: Sequence[Fraction]
) -> tuple[Fraction, Fraction, list[Fraction]]:
    """Return (acceptance alpha, TV(p, q), exact reconstructed marginal distribution)."""
    if len(target) == 0 or len(target) != len(draft):
        raise ValueError("target and draft must be non-empty and share length")
    if any(p < 0 for p in target) or any(q <= 0 for q in draft):
        raise ValueError("require target >= 0 and draft > 0")
    if sum(target, Fraction(0)) != Fraction(1) or sum(draft, Fraction(0)) != Fraction(1):
        raise ValueError("target and draft must sum to 1")
    alpha = sum((min(p, q) for p, q in zip(target, draft, strict=True)), Fraction(0))
    tv = Fraction(1, 2) * sum((abs(p - q) for p, q in zip(target, draft, strict=True)), Fraction(0))
    if alpha == Fraction(1):
        reconstructed = list(draft)
    else:
        residual = [
            max(Fraction(0), p - q) / (1 - alpha) for p, q in zip(target, draft, strict=True)
        ]
        reconstructed = [
            q * min(Fraction(1), p / q) + (1 - alpha) * r
            for p, q, r in zip(target, draft, residual, strict=True)
        ]
    return alpha, tv, reconstructed


def expected_tokens_and_speedup(
    alpha: Fraction, draft_cost: Fraction, gamma: int
) -> tuple[Fraction, Fraction]:
    """Return (expected accepted tokens E[T], exact wall-clock speedup S(gamma))."""
    if not (0 <= alpha < 1) or draft_cost <= 0 or gamma < 0:
        raise ValueError("require alpha in [0, 1), draft_cost > 0, gamma >= 0")
    expected = (1 - alpha ** (gamma + 1)) / (1 - alpha)
    speedup = expected / (Fraction(gamma) * draft_cost + 1)
    return expected, speedup


def speculative_step_output_distribution(
    target: Sequence[Fraction], draft: Sequence[Fraction]
) -> list[Fraction]:
    """Exact output law of one speculative-sampling step, by enumerating its outcome tree.

    Paths: draft token X = x with probability q(x); accepted with probability
    min(1, p(x)/q(x)) (then output x); otherwise the output Y is drawn from
    (p - q)+ / sum (p - q)+. Every path probability is summed explicitly. Draft
    probabilities may be zero (such tokens are never drafted). Requires p, q >= 0 and
    both summing to 1.
    """
    if len(target) == 0 or len(target) != len(draft):
        raise ValueError("target and draft must be non-empty and share length")
    if any(p < 0 for p in target) or any(q < 0 for q in draft):
        raise ValueError("require target >= 0 and draft >= 0")
    if sum(target, Fraction(0)) != 1 or sum(draft, Fraction(0)) != 1:
        raise ValueError("target and draft must sum to 1")
    excess = [max(Fraction(0), p - q) for p, q in zip(target, draft, strict=True)]
    z = sum(excess, Fraction(0))
    out = [Fraction(0)] * len(target)
    for x, (p, q) in enumerate(zip(target, draft, strict=True)):
        if q == 0:
            continue
        accept = min(Fraction(1), p / q)
        out[x] += q * accept
        reject = q * (1 - accept)
        if reject > 0:
            # reject > 0 implies some p < q, hence z > 0 because sum p = sum q = 1
            for y, e in enumerate(excess):
                out[y] += reject * e / z
    return out


def expected_tokens_by_enumeration(alpha: Fraction, gamma: int) -> Fraction:
    """E[tokens per round] by enumerating all 2^gamma accept/reject patterns of the drafts.

    Draft positions are accepted independently with probability alpha; the round emits
    (number of leading accepted drafts) + 1 tokens (the +1 is the resample on the first
    rejection, or the bonus target token when all gamma drafts are accepted).
    """
    if not (0 <= alpha <= 1) or gamma < 0:
        raise ValueError("require alpha in [0, 1], gamma >= 0")
    total = Fraction(0)
    for mask in range(2**gamma):
        bits = [(mask >> i) & 1 for i in range(gamma)]
        prob = Fraction(1)
        for b in bits:
            prob *= alpha if b else 1 - alpha
        lead = 0
        for b in bits:
            if not b:
                break
            lead += 1
        total += prob * (lead + 1)
    return total
