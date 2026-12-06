"""Shared test fixtures."""

from solved.chains import Chain


def explicit_chain(values):
    """Independent all-pairs recipe search for short hand-written fixtures."""
    recipes = []
    for i, target in enumerate(values[1:], 1):
        candidates = [
            (op, a, b)
            for a in range(i)
            for b in range(a, i)
            for op, value in (("+", values[a] + values[b]), ("*", values[a] * values[b]))
            if value == target
        ]
        if not candidates:
            raise AssertionError("fixture is not an AM chain")
        recipes.append(candidates[0])
    return Chain(tuple(values), tuple(recipes))
