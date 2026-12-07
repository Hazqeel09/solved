"""Certificate data for the exact worst case of plain e-LOND on one reused panel (Result 3).

The exact worst case over all analysts and valid e-variables for a panel of N = 2^n equally likely
outcomes is a Bellman value (`solved/elond_reuse.py`; Lean: `Formal.Stats.ELONDReuse.Fv`). Evaluating
the full table in the Lean kernel as lists is too large, so this module emits a compact witness
that a Lean checker verifies on packed natural numbers (`formal/Formal/Stats/ELONDReuse/Result3Cert.lean`):

* the value function `U(t, r, v, c)` for `t < K` queries made, `r` commits, `v` null commits and a cell
  of `c` outcomes, in the scale `L = lcm(1..K)`; row `(t, r, v)` is one natural number holding the
  `N + 1` values in `W`-bit fields (the terminal layer `t = K` is recomputed by the checker);
* an optimal policy tree (`Pol` of `ELONDReuse.lean`), whose payoff is the lower bound.

Nothing here is trusted: Lean checks the Bellman inequalities `U(t,r,v,c) >= U(t+1,r+1,v',k) +
U(t+1,r,v,c-k)` for every `k` up to the cap, and the policy against the caps.

Run `python -m scripts.lean_elond_cert` to write the Lean data module, `--check` to verify it is current.
"""

from __future__ import annotations

from fractions import Fraction
from math import floor, lcm

N_LOG = 8
W = 24  # bits per field; must agree with `Formal.Stats.ELONDReuse.Result3Cert.W`
KS = (5, 6, 7, 8)
ALPHA = Fraction(1, 10)

Row = list[int]


def gamma(t: int) -> Fraction:
    """gamma_t = 1 / (t (t + 1))."""
    return Fraction(1, t * (t + 1))


def caps(t: int, r: int, n_out: int, alpha: Fraction = ALPHA) -> tuple[int, int]:
    """(null cap, any cap) at a node with `t` earlier queries and `r` earlier commits.

    Mirrors `capNull` and `capAny` of `ELONDReuse.lean`: the level is min(1, alpha (r + 1) gamma_{t+1}).
    """
    lv = min(Fraction(1), alpha * (r + 1) * gamma(t + 1))
    return floor(lv * n_out), (n_out if lv > 0 else 0)


def bellman(
    k: int, n_out: int, alpha: Fraction = ALPHA, keep_policy: bool = False
) -> tuple[dict, dict, int]:
    """Exact Bellman tables for `k` queries and `n_out` outcomes.

    Returns (table, policy, L): table[(t, r, v)] is the row (list over c = 0..n_out) of the scaled
    value with t queries made (0 <= t <= k, v <= r <= t); policy[(t, r, v)][c] = (is_null, size).
    """
    scale = lcm(*range(1, k + 1))
    table: dict[tuple[int, int, int], Row] = {}
    policy: dict[tuple[int, int, int], list[tuple[bool, int]]] = {}
    for r in range(k + 1):
        for v in range(r + 1):
            s = v * (scale // max(r, 1))
            table[(k, r, v)] = [c * s for c in range(n_out + 1)]
    for t in range(k - 1, -1, -1):
        for r in range(t + 1):
            cap_null, cap_any = caps(t, r, n_out, alpha)
            for v in range(r + 1):
                f0 = table[(t + 1, r, v)]
                fnull = table[(t + 1, r + 1, v + 1)]
                fany = table[(t + 1, r + 1, v)]
                row = [0] * (n_out + 1)
                pol: list[tuple[bool, int]] = [(True, 0)] * (n_out + 1)
                for c in range(n_out + 1):
                    best, arg = f0[c], (True, 0)
                    for k_ in range(1, min(c, cap_null) + 1):
                        val = fnull[k_] + f0[c - k_]
                        if val > best:
                            best, arg = val, (True, k_)
                    for k_ in range(1, min(c, cap_any) + 1):
                        val = fany[k_] + f0[c - k_]
                        if val > best:
                            best, arg = val, (False, k_)
                    row[c] = best
                    pol[c] = arg
                table[(t, r, v)] = row
                if keep_policy:
                    policy[(t, r, v)] = pol
    return table, policy, scale


def pack_row(row: Row, width: int = W) -> int:
    """The row as one natural number, field c in bits [width c, width (c + 1))."""
    out = 0
    for c, x in enumerate(row):
        if not 0 <= x < 1 << width:
            raise ValueError("field does not fit")
        out |= x << (width * c)
    return out


def unpack_row(x: int, count: int, width: int = W) -> Row:
    mask = (1 << width) - 1
    return [(x >> (width * c)) & mask for c in range(count)]


def policy_term(k: int, policy: dict, n_out: int) -> str:
    """Optimal analyst as a Lean `Pol` term (leaf below the horizon and on empty cells)."""

    def build(t: int, r: int, v: int, c: int) -> str:
        if t >= k or c == 0:
            return "Pol.leaf"
        is_null, size = policy[(t, r, v)][c]
        yes = build(t + 1, r + 1, v + (1 if is_null else 0), size)
        no = build(t + 1, r, v, c - size)
        return f"(Pol.node {'true' if is_null else 'false'} {size} {yes} {no})"

    out = build(0, 0, 0, n_out)
    return out[1:-1] if out.startswith("(") else out


def wrap(text: str, width: int = 100, indent: str = "    ") -> str:
    """Break a space separated term into lines of at most `width` characters."""
    lines, cur = [], indent
    for tok in text.split(" "):
        if len(cur) + len(tok) + 1 > width and cur.strip():
            lines.append(cur.rstrip())
            cur = indent
        cur += tok + " "
    lines.append(cur.rstrip())
    return "\n".join(lines)


def data_term(k: int, table: dict) -> str:
    """`List (List (List ℕ))`: entry [t][r][v] is the packed row (t = 0, ..., k - 1)."""
    out = []
    for t in range(k):
        rs = []
        for r in range(t + 1):
            vs = [hex(pack_row(table[(t, r, v)])) for v in range(r + 1)]
            rs.append("[" + ",\n      ".join(vs) + "]")
        out.append("[" + ",\n     ".join(rs) + "]")
    return "[" + ",\n    ".join(out) + "]"


# ---------------------------------------------------------------------------------------------
# A Python mirror of the Lean checker (an independent oracle for the packed arithmetic)
# ---------------------------------------------------------------------------------------------


def _rep(count: int, value: int, width: int = W) -> int:
    """`value` in each of `count` fields."""
    out = 0
    for _ in range(count):
        out = (out << width) | value
    return out


def pos_pack(oo: int, x: int, width: int = W) -> int:
    """Fieldwise positive part of offset-encoded fields (`Solved.Cert.Pack.posPack`)."""
    return x & (((x & oo) >> (width - 1)) * ((1 << (width - 1)) - 1))


def violation(n_fields: int, f0: int, fc: int, a: int, k: int, width: int = W) -> int:
    """Nonzero iff some c >= k has `fld f0 (c - k) + a > fld fc c` (the Lean `viol` with its constants)."""
    oo = _rep(2 * n_fields, 1 << (width - 1), width)
    r1 = _rep(n_fields, 1, width)
    sentinel = (1 << 22) * (1 << (width * n_fields)) * r1
    return pos_pack(oo, ((1 << (width * k)) * (f0 + a * r1) + oo) - (fc + sentinel), width)


def check_packed(k: int, table: dict, n_out: int, alpha: Fraction = ALPHA) -> bool:
    """Accept iff the Bellman inequalities hold for the table, using only packed arithmetic."""
    n_fields = n_out + 1
    packed = {key: pack_row(row) for key, row in table.items()}
    for t in range(k):
        for r in range(t + 1):
            cap_null, cap_any = caps(t, r, n_out, alpha)
            for v in range(r + 1):
                fc, f0 = packed[(t, r, v)], packed[(t + 1, r, v)]
                for cap, nxt in ((cap_null, (t + 1, r + 1, v + 1)), (cap_any, (t + 1, r + 1, v))):
                    fn = unpack_row(packed[nxt], n_fields)
                    for k_ in range(min(cap, n_out) + 1):
                        if violation(n_fields, f0, fc, fn[k_], k_):
                            return False
    return True


HEADER = """/-
Generated by `python -m scripts.lean_elond_cert` (solved/lean_elond_cert.py). Do not edit by hand.
Untrusted witness data for `Formal.Stats.ELONDReuse.Result3Cert`: the value function of the plain
e-LOND dynamic program for N = 2^8 outcomes, alpha = 1/10, gamma_t = 1/(t (t + 1)), packed in
24-bit fields, and an optimal policy tree for each K. Lean checks both.
-/
import Formal.Stats.ELONDReuse

namespace Formal.Stats.ELONDReuse.Result3Data
"""


def render(ks: tuple[int, ...] = KS, n_log: int = N_LOG) -> str:
    n_out = 2**n_log
    parts = [HEADER]
    for k in ks:
        table, policy, scale = bellman(k, n_out, keep_policy=True)
        top = table[(0, 0, 0)][n_out]
        parts.append(
            f"/-- K = {k}: scale L = {scale}; the exact supremum is {top} / ({scale} * {n_out}). -/\n"
            f"def datK{k} : List (List (List ℕ)) :=\n    {data_term(k, table)}\n"
        )
        parts.append(f"def polK{k} : Pol :=\n{wrap(policy_term(k, policy, n_out))}\n")
    parts.append("end Formal.Stats.ELONDReuse.Result3Data\n")
    return "\n".join(parts)
