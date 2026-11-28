"""Verify the weighted edge-deletion certificate for House of Graphs 58094."""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def edge(u, v):
    return (u, v) if u < v else (v, u)


def read_data(name):
    return json.loads(Path(__file__).with_name(name).read_text(encoding="utf-8"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pair_orbit(start, permutations):
    seen = {start}
    pending = [start]
    while pending:
        u, v = pending.pop()
        for permutation in permutations:
            image = edge(permutation[u], permutation[v])
            if image not in seen:
                seen.add(image)
                pending.append(image)
    return seen


def main():
    graph = read_data("hog58094.json")
    certificate = read_data("repair_certificate.json")
    require(graph["id"] == certificate["graphId"] == 58094, "Unexpected graph identifier")
    neighbors = [set(row) for row in graph["adjacency"]]
    vertices = set(range(99))
    require(len(neighbors) == 99, "Expected 99 vertices")
    for u, row in enumerate(neighbors):
        require(len(row) == 14 and u not in row and row <= vertices, "Bad neighborhood")
        require(all(u in neighbors[v] for v in row), "Adjacency must be symmetric")

    edges = {(u, v) for u, row in enumerate(neighbors) for v in row if u < v}
    require(len(edges) == 693, "Expected 693 edges")
    require(all(len(neighbors[u] & neighbors[v]) == 1 for u, v in edges),
            "Every edge must have one common neighbor")
    nonedge_counts = Counter(len(neighbors[u] & neighbors[v])
                             for u, v in combinations(range(99), 2) if (u, v) not in edges)
    require(nonedge_counts == {1: 840, 2: 2478, 3: 840}, "Unexpected nonedge counts")

    permutations = certificate["generators"]
    for permutation in permutations:
        require(len(permutation) == 99 and set(permutation) == vertices, "Invalid permutation")
        require(all(edge(permutation[u], permutation[v]) in edges for u, v in edges),
                "Generator must preserve every edge")

    weights = {}
    for u, v, weight in certificate["pairs"]:
        require(u in vertices and v in vertices and u < v, "Invalid representative")
        require(type(weight) is int and weight > 0, "Expected a positive integer weight")
        orbit = pair_orbit((u, v), permutations)
        require(weights.keys().isdisjoint(orbit), "Certificate orbits overlap")
        for x, y in orbit:
            require((x, y) not in edges and len(neighbors[x] & neighbors[y]) == 3,
                    "Every weighted pair must be a nonedge with three common neighbors")
            weights[x, y] = weight

    loads = dict.fromkeys(edges, 0)
    for (x, y), weight in weights.items():
        for z in neighbors[x] & neighbors[y]:
            loads[edge(x, z)] += weight
            loads[edge(y, z)] += weight

    total = sum(weights.values())
    capacity = max(loads.values())
    require(len(weights) == 462 and total == 6090, "Unexpected certificate total")
    require(capacity == certificate["capacity"] == 54, "Unexpected maximum edge load")
    lower_bound = (total + capacity - 1) // capacity
    require(lower_bound == 113, "Unexpected edit lower bound")
    print(f"{len(weights)} weighted pairs, total weight {total}, maximum edge load {capacity}.")
    print(f"At least {lower_bound} deletions and {lower_bound} additions.")


if __name__ == "__main__":
    main()
