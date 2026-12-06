"""Small, reproducible witnesses for subtraction, Scholz–Brauer and periodic density."""

import json
from fractions import Fraction
from itertools import combinations_with_replacement


def shortest_chain(n, product=False, star=False, *, admissible=None, counts=None):
    """Iterative deepening over increasing value chains, with an admissible growth bound."""
    if type(n) is not int or n < 1:
        raise ValueError("positive target required")

    def search(row, left):
        if counts is not None:
            counts["visited"] += 1
        last = row[-1]
        if last == n:
            return row
        if not left:
            return None
        upper = last
        for _ in range(left):
            upper = max(2 * upper, upper * upper) if product else 2 * upper
            if upper >= n:
                break
        if upper < n:
            return None
        if admissible is not None and not admissible(row, left):
            return None
        if counts is not None:
            counts["expanded"] += 1
        pairs = ((last, b) for b in row) if star else combinations_with_replacement(row, 2)
        options = set()
        for a, b in pairs:
            options.add(a + b)
            if product:
                options.add(a * b)
        for v in sorted((v for v in options if last < v <= n), reverse=True):
            result = search(row + (v,), left - 1)
            if result:
                return result
        return None

    depth = 0
    while True:
        witness = search((1,), depth)
        if witness:
            return witness
        depth += 1


def write_results(values, subtract=False):
    """All values obtainable by one further write from the retained ``values``.

    A write adds or multiplies two retained values (the same value twice is allowed) and,
    with ``subtract``, also subtracts one retained value from another. Values are
    arbitrary integers: there is no magnitude cap, no ordering and no positivity rule.
    """
    out = set()
    for i, a in enumerate(values):
        for b in values[i:]:
            out.add(a + b)
            out.add(a * b)
        if subtract:
            for b in values:
                out.add(a - b)
    return out


def exhaustive_reach(target, writes, *, subtract=False, stats=None):
    """True iff some program of at most ``writes`` writes from {1} computes ``target``.

    Exhaustive depth-first search over every instruction sequence with no pruning other
    than a memo on (retained value set, writes left): a repeated write is useless, and the
    order of writes cannot matter for which sets are reachable. ``stats['states']``
    counts the distinct (set, writes-left) states expanded.
    """
    if type(target) is not int or type(writes) is not int or writes < 0:
        raise ValueError("integer target and nonnegative integer write budget required")
    seen = set()

    def reach(values, left):
        if target in values:
            return True
        if left == 0:
            return False
        key = (values, left)
        if key in seen:
            return False
        seen.add(key)
        if stats is not None:
            stats["states"] = stats.get("states", 0) + 1
        options = write_results(sorted(values), subtract) - values
        if left == 1:
            return target in options
        return any(reach(values | {v}, left - 1) for v in sorted(options))

    return reach(frozenset({1}), writes)


def exhaustive_minimum(target, *, subtract=False, limit=8):
    """Least write budget with ``exhaustive_reach`` true, or None if above ``limit``."""
    for writes in range(limit + 1):
        if exhaustive_reach(target, writes, subtract=subtract):
            return writes
    return None


def replay(program, *, subtract=False):
    """Check a written program ``[(value, op, a, b), ...]`` from 1 and return its final value.

    Each ``op`` is '+', '*' or (with ``subtract``) '-', and ``a``, ``b`` are retained values.
    """
    have = [1]
    for value, op, a, b in program:
        if a not in have or b not in have:
            raise ValueError("operand not retained")
        if op == "+":
            got = a + b
        elif op == "*":
            got = a * b
        elif op == "-" and subtract:
            got = a - b
        else:
            raise ValueError("operation not allowed")
        if got != value:
            raise ValueError("wrong value")
        have.append(value)
    return have[-1]


# Explicit witnesses for 255; the first uses only + and *, the second also -.
WITNESS_255_ADD_MUL = [
    (2, "+", 1, 1),
    (3, "+", 1, 2),
    (5, "+", 2, 3),
    (15, "*", 3, 5),
    (17, "+", 2, 15),
    (255, "*", 15, 17),
]
WITNESS_255_SIGNED = [
    (2, "+", 1, 1),
    (4, "*", 2, 2),
    (16, "*", 4, 4),
    (256, "*", 16, 16),
    (255, "-", 256, 1),
]


def integer_255_certificate():
    """Exact exhaustive certificate that the cost of 255 is 6 (+,*) and 5 (+,-,*)."""
    out = {}
    for name, subtract, witness in (
        ("add_mul", False, WITNESS_255_ADD_MUL),
        ("add_sub_mul", True, WITNESS_255_SIGNED),
    ):
        if replay(witness, subtract=subtract) != 255:
            raise AssertionError("witness failed")
        cost = len(witness)
        failed = {}
        for budget in range(cost):
            stats = {}
            if exhaustive_reach(255, budget, subtract=subtract, stats=stats):
                raise AssertionError("shorter program exists")
            failed[str(budget)] = stats.get("states", 0)
        stats = {}
        if not exhaustive_reach(255, cost, subtract=subtract, stats=stats):
            raise AssertionError("search misses the witness")
        out[name] = {
            "minimum_writes": cost,
            "witness": [list(row) for row in witness],
            "exhausted_budgets_without_255": failed,
        }
    return out


def mersenne_chain(exponents):
    if not exponents or exponents[0] != 1:
        raise ValueError("start from exponent 1")
    values = [1]
    for i, (a, v) in enumerate(zip(exponents, exponents[1:]), 1):
        b = v - a
        if b not in exponents[:i]:
            raise ValueError("expected a star addition chain")
        # Each appended value is the sum of two entries already built.
        for _ in range(b):
            values.append(values[-1] * 2)
        values.append(values[-1] + (1 << b) - 1)
    return values


def periodic_density(bits):
    """Density for B with membership bits repeating from n=1 onward."""
    if not bits or any(type(b) is not bool for b in bits):
        raise ValueError("nonempty Boolean period required")
    return min(Fraction(sum(bits[:k]), k) for k in range(1, len(bits) + 1))


def expanded_lower_bound(bits):
    """Exact Schnirelmann density of (B∪{0})+{0,1}, treating zero separately."""
    periodic_density(bits)
    q = len(bits)
    expanded = [b or bits[(i - 1) % q] for i, b in enumerate(bits)]
    # n=1 also follows 0 regardless of B's periodic residue zero.
    actual = [True] + expanded[1:]
    # Along any residue class the prefix ratio is between its first value and
    # the limiting mean, since every additional period contributes the same counts.
    first_period = (Fraction(sum(actual[:r]), r) for r in range(1, q + 1))
    return min(Fraction(sum(expanded), q), *first_period)


def eventually_periodic_membership(prefix, period):
    """Membership function n -> bool (n>=1): ``prefix`` for n=1..len(prefix), then ``period`` repeated."""
    if not period or any(type(b) is not bool for b in (*prefix, *period)):
        raise ValueError("Boolean prefix and nonempty Boolean period required")
    pre, q = tuple(prefix), len(period)
    return lambda n: pre[n - 1] if n <= len(pre) else period[(n - len(pre) - 1) % q]


def schnirelmann_density_eventually_periodic(prefix, period, *, enlarged=False):
    """Exact Schnirelmann density (infimum over n>=1 of |X∩[1,n]|/n) of an eventually periodic set.

    X is B (given by prefix and period) or, with ``enlarged``, (B∪{0})+{0,1} counted on [1,n],
    i.e. B∪(B+1)∪{1}. After the prefix, along each residue class mod q the ratio is monotone in
    the number of periods, so the infimum is the minimum of the ratios for n<=len(prefix)+q+1
    and of the limit density. Returns (density, limit_density).
    """
    member = eventually_periodic_membership(prefix, period)
    q = len(period)
    if enlarged:

        def inside(n):
            return n == 1 or member(n) or (n > 1 and member(n - 1))

    else:
        inside = member
    horizon = len(prefix) + 2 * q + 1
    count, ratios = 0, []
    for n in range(1, horizon + 1):
        count += inside(n)
        ratios.append(Fraction(count, n))
    block = sum(inside(n) for n in range(horizon - q + 1, horizon + 1))
    limit = Fraction(block, q)
    first = ratios[: len(prefix) + q + 1]
    return min(*first, limit), limit


def main():
    checks = []
    for n in range(1, 60):
        exact = shortest_chain(n)
        star = shortest_chain(n, star=True)
        result = mersenne_chain(star)
        if (
            len(exact) != len(star)
            or len(result) - 1 != n - 1 + len(exact) - 1
            or result[-1] != 2**n - 1
        ):
            raise AssertionError("finite construction failed")
        seen = set()
        for v in result:
            if seen and not any(v - a in seen for a in seen):
                raise AssertionError("invalid chain")
            seen.add(v)
        checks.append(
            {
                "n": n,
                "shortest_addition_length": len(exact) - 1,
                "star": star,
                "mersenne_writes": len(result) - 1,
            }
        )
    print(
        json.dumps(
            {
                "am_255": shortest_chain(255, product=True),
                "integer_255": integer_255_certificate(),
                "scholz_range": checks,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
