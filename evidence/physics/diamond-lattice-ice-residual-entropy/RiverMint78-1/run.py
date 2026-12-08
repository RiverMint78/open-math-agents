from fractions import Fraction
from itertools import combinations
import json

# Guttmann and Jensen, Table 16.12, translated cycles per vertex.
CYCLE_COUNTS = (
    2, 3, 24, 94, 582, 3126, 19402, 118110, 759846,
    4930656, 32852424, 221672022, 1519813822, 10538532360,
    73902970188,
)
NEIGHBOR_OFFSETS = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
ORIGIN = (0, 0, 0, 0)


def neighbors(vertex):
    part, *position = vertex
    direction = 1 - 2 * part
    for offset in NEIGHBOR_OFFSETS:
        shifted = tuple(x + direction * dx for x, dx in zip(position, offset))
        yield (1 - part, *shifted)


def cycles_at_origin(length):
    def extend(path):
        if len(path) == length:
            if ORIGIN in neighbors(path[-1]) and path[1] < path[-1]:
                yield frozenset(path)
            return
        for vertex in neighbors(path[-1]):
            if vertex not in path:
                yield from extend((*path, vertex))

    return tuple(extend((ORIGIN,)))


def enclosure():
    for length, count in zip((6, 8, 10), CYCLE_COUNTS):
        if len(cycles_at_origin(length)) != length * count:
            raise ArithmeticError("published cycle count normalization mismatch")

    hexagons = cycles_at_origin(6)
    pair_count = sum(
        first & second == {ORIGIN}
        for first, second in combinations(hexagons, 2)
    )
    if pair_count != 12:
        raise ArithmeticError("unexpected count of singly intersecting hexagons")

    simple_cycle_weight = sum(
        Fraction(count, 3**length)
        for length, count in zip(range(6, 35, 2), CYCLE_COUNTS)
    )
    # Two splicings per pair and one A vertex per two lattice vertices.
    additional_weight = Fraction(pair_count, 3**11)
    log_four_thirds_lower = 2 * sum(
        Fraction(1, (2*j + 1) * 7**(2*j + 1))
        for j in range(6)
    )
    exponent_lower = 3 * (simple_cycle_weight + additional_weight) * log_four_thirds_lower
    # All terms of exp(x) are nonnegative for x >= 0.
    term = Fraction(1)
    exp_lower = term
    for power in range(1, 6):
        term *= exponent_lower / power
        exp_lower += term
    bound = Fraction(3, 2) * exp_lower

    scale = 10**10
    lower = Fraction(bound.numerator * scale // bound.denominator, scale)
    upper = Fraction("1.527699")
    if lower <= Fraction("1.5053744189") or lower > upper:
        raise ArithmeticError("invalid certified interval")
    return lower, upper


if __name__ == "__main__":
    print(json.dumps({"interval": [str(x) for x in enclosure()]}))
