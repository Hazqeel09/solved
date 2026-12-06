"""Scoped mpmath precision for interval arithmetic.

mpmath's working precision is process-global.  ``mpmath.workdps`` and ``mpmath.workprec`` scope it
for the default ``mp`` context but the interval context ``mpmath.iv`` has no such helpers, so this
module provides them.  Both results work as a ``with`` block and as a decorator, and restore the
caller's precision on exit, including when an exception is raised.  Never assign ``iv.dps``,
``iv.prec``, ``mp.dps`` or ``mp.prec`` directly: ``tests/test_repository.py`` rejects it.
"""

from mpmath import iv
from mpmath.ctx_mp import PrecisionManager


def iv_workdps(dps: int) -> PrecisionManager:
    """Context manager / decorator running with ``dps`` decimal digits on ``mpmath.iv``."""
    return PrecisionManager(iv, None, lambda _old: dps)


def iv_workprec(prec: int) -> PrecisionManager:
    """Context manager / decorator running with ``prec`` bits on ``mpmath.iv``."""
    return PrecisionManager(iv, lambda _old: prec, None)
