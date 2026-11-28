"""Check the finite cycle packings and eight-row splits in the triangle proof."""
from collections import Counter
from functools import lru_cache
from itertools import combinations


def forced_edges(start, length):
    return [((start + a) % length, (start + b) % length)
            for a, b in ((0, 3), (-2, 4), (-1, 5))]


def compatible(starts, length):
    partners = {}
    for start in starts:
        for x, y in forced_edges(start, length):
            if x == y or partners.get(x, y) != y or partners.get(y, x) != x:
                return False
            partners[x] = y
            partners[y] = x
    return True


def max_good(d):
    length = 3 * d
    if not compatible([0], length):
        return 0, set()

    # A feasible set of starts is a clique in this compatibility graph.
    adjacent = [
        sum(1 << j for j in range(length) if i != j and compatible((i, j), length))
        for i in range(length)
    ]
    if d >= 5:
        assert all(not (adjacent[0] & (1 << j))
                   for j in [*range(1, 8), *range(length - 7, length)])

    @lru_cache(None)
    def clique_size(candidates):
        if candidates == 0:
            return 0
        bit = candidates & -candidates
        first = bit.bit_length() - 1
        return max(clique_size(candidates ^ bit),
                   1 + clique_size(candidates & adjacent[first]))

    maximum = clique_size((1 << length) - 1)
    witnesses = set()
    if 2 * maximum == d:
        witnesses = {starts for starts in combinations(range(length), maximum)
                     if compatible(starts, length)}
    return maximum, witnesses


def partitions(total, minimum=1):
    if total == 0:
        yield ()
        return
    for d in range(minimum, total + 1):
        for rest in partitions(total - d, d):
            yield (d, *rest)


def audit_two_blocks():
    rows = frozenset(range(8))
    splits = [frozenset(block) for block in combinations(rows, 4) if 0 in block]
    intersections = Counter()
    for a, b in combinations(splits, 2):
        counts = [len(x & y) for x in (a, rows - a) for y in (b, rows - b)]
        assert min(counts) >= 1 and max(counts) <= 3
        intersections[min(counts)] += 1
    assert len(splits) == 35 and sum(intersections.values()) == 595
    return len(splits), dict(intersections)


if __name__ == "__main__":
    maxima = {}
    for d in range(1, 13):
        maxima[d], witnesses = max_good(d)
        assert 2 * maxima[d] <= d
        if 2 * maxima[d] == d:
            assert d == 4 and witnesses == {(j, j + 6) for j in range(6)}
    cycle_types = list(partitions(12))
    extremal = [p for p in cycle_types if sum(maxima[d] for d in p) == 6]
    assert len(cycle_types) == 77 and extremal == [(4, 4, 4)]
    print("Maximal starts by cycle size 3d for d = 1 through 12:", list(maxima.values()))
    print("All 77 cycle types checked. Six starts require", extremal)
    print("Unlabeled splits and minimum intersections for distinct splits:", audit_two_blocks())
