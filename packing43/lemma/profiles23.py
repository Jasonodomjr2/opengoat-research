"""Exact integer lower bounds for a seven-column hexary packing array on 23 rows."""
from functools import lru_cache
from itertools import combinations_with_replacement as multisets

COLUMNS = [a for a in multisets(range(6), 6) if sum(a) == 23]


@lru_cache(None)
def minimum(column, total):
    """Minimum shifted square sum with the indicated class lower bounds."""
    values = [8 if size == 5 else 0 for size in column]
    if sum(values) > total:
        return None
    for _ in range(total - sum(values)):
        # Increase the coordinate with least marginal cost.
        i = min((j for j, size in enumerate(column) if size > 0),
                key=lambda j: values[j] - 2 * (4 - column[j]))
        values[i] += 1
    return sum((x - 2 * (4 - size)) ** 2 for x, size in zip(values, column))


def verify():
    examined = within_limit = feasible = survivors = 0
    smallest_gap = None
    for columns in multisets(COLUMNS, 7):
        examined += 1
        total = 23 * 22 - sum(s * (s - 1) for a in columns for s in a)
        if not 0 <= total <= 22:
            continue
        within_limit += 1
        bounds = [minimum(a, total) for a in columns]
        if None in bounds:
            continue
        feasible += 1
        gap = sum(bounds) - (total * total + total + 204)
        smallest_gap = gap if smallest_gap is None else min(smallest_gap, gap)
        if gap <= 0:
            survivors += 1
            print("Unresolved profile", columns)
    print("Column shapes", len(COLUMNS))
    print("Seven-column multisets", examined)
    print("With 0 to 11 uncovered pairs", within_limit)
    print("With feasible class lower bounds", feasible)
    print("Smallest positive gap", smallest_gap)
    print("Unresolved profiles", survivors)
    if survivors:
        raise SystemExit(1)


if __name__ == "__main__":
    verify()
