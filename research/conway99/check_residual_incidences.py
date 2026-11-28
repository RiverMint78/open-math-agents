"""Check the triangle incidence identities on the known 243-vertex ternary Golay graph."""
from collections import defaultdict
from itertools import combinations, product


def golay_graph():
    points = list(product(range(3), repeat=5))
    index = {point: i for i, point in enumerate(points)}
    unit = (1, 0, 0, 0, 0)
    power = unit
    directions = set()
    for _ in range(11):
        directions.add(power)
        directions.add(tuple((-u) % 3 for u in power))
        # Multiply by alpha, with alpha^5 = 1 + alpha - alpha^2 + alpha^3.
        power = tuple((u + power[-1] * v) % 3
                      for u, v in zip((0,) + power[:-1], (1, 1, -1, 1, 0)))
    assert power == unit and len(directions) == 22
    graph = [{index[tuple((u + v) % 3 for u, v in zip(point, step))]
              for step in directions} for point in points]
    for x, y in combinations(range(len(points)), 2):
        assert (y in graph[x]) == (x in graph[y])
        assert len(graph[x] & graph[y]) == 2 - int(y in graph[x])
    return graph


def mate_groups(graph, triangle, vertex):
    remaining = graph[vertex] - set(triangle)
    groups = []
    while remaining:
        first = min(remaining)
        second, = remaining & graph[first]
        groups.append(frozenset((first, second)))
        remaining = remaining - {first, second}
    return groups


def check_triangle(graph, triangle):
    groups = [mate_groups(graph, triangle, x) for x in triangle]
    fibers = [set().union(*parts) for parts in groups]
    far = set(range(len(graph))) - set(triangle) - set.union(*fibers)
    tags = []
    partitions = []
    for parts in groups:
        labels = [{x for x in far if graph[x] & pair} for pair in parts]
        blocks = defaultdict(set)
        for x in far:
            pair = tuple(i for i, vertices in enumerate(labels) if x in vertices)
            assert len(pair) == 2 and all(len(graph[x] & parts[i]) == 1 for i in pair)
            blocks[pair].add(x)
        assert len(blocks) == len(parts) * (len(parts) - 1) // 2
        assert all(len(block) == 4 for block in blocks.values())
        partitions.append({frozenset(block) for block in blocks.values()})
        tags.append(labels)
    common = set.intersection(*partitions)
    residual = far.difference(*common)
    for i, j in combinations(range(3), 2):
        third = fibers[3 - i - j]
        for h, label_h in zip(groups[i], tags[i]):
            direct_total = via_total = 0
            for k, label_k in zip(groups[j], tags[j]):
                direct = sum(y in graph[x] for x in h for y in k)
                via = sum(len(graph[x] & graph[y] & third) for x in h for y in k)
                rows = label_h & label_k
                assert len(rows) == 8 - 3 * direct - via
                assert (len(rows & residual) - direct + via) % 4 == 0
                direct_total += direct
                via_total += via
            assert (direct_total, via_total) == (2, 2)
    return len(far), len(common), len(residual) // 4


if __name__ == "__main__":
    graph = golay_graph()
    triangles = [(0, x, y) for x, y in combinations(graph[0], 2) if y in graph[x]]
    assert len(triangles) == 11
    for triangle in triangles:
        assert check_triangle(graph, triangle) == (180, 0, 45)
    print("All 11 triangles through vertex zero pass the incidence and residual checks.")
    print("Each triangle has 180 far vertices and 45 mixed blocks in each partition.")
