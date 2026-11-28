"""Audit a 99-vertex graph or write its zero-based adjacency rows for the C++ search."""
import argparse
from collections import Counter
from itertools import combinations
import json
from math import comb
from pathlib import Path
import sys


def load_graph(path):
    record = json.loads(path.read_text(encoding="utf-8"))
    rows = record["adjacency"]
    if len(rows) != 99:
        raise ValueError("Expected 99 adjacency lists")
    neighbors = []
    for vertex, row in enumerate(rows):
        if any(type(u) is not int or not 0 <= u < 99 for u in row):
            raise ValueError(f"Invalid neighbor label at {vertex}")
        adjacent = set(row)
        if len(row) != 14 or len(adjacent) != 14 or vertex in adjacent:
            raise ValueError(f"Invalid degree, loop, or repeated edge at {vertex}")
        neighbors.append(adjacent)
    if any(v not in neighbors[u] for v, row in enumerate(neighbors) for u in row):
        raise ValueError("Adjacency is not symmetric")
    return record.get("score"), neighbors


def audit(neighbors):
    histograms = [Counter(), Counter()]
    score = 0
    assignments = 0
    for x, y in combinations(range(99), 2):
        adjacent = int(y in neighbors[x])
        common = len(neighbors[x] & neighbors[y])
        histograms[adjacent][common] += 1
        score += (common + adjacent - 2) ** 2
        q = 14 - adjacent - common
        assignments += comb(2 * q, q) // 2 if q else 1
    nonedges, edges = histograms
    return {
        "vertices": len(neighbors),
        "edges": sum(edges.values()),
        "adjacent_pairs_by_common_neighbors": dict(sorted(edges.items())),
        "nonadjacent_pairs_by_common_neighbors": dict(sorted(nonedges.items())),
        "violating_edges": sum(edges.values()) - edges[1],
        "violating_nonedges": sum(nonedges.values()) - nonedges[2],
        "violating_pairs": comb(99, 2) - edges[1] - nonedges[2],
        "score": score,
        "two_center_assignments_mod_center_swap": assignments,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", nargs="?", type=Path,
                        default=Path(__file__).with_name("candidate1378.json"))
    parser.add_argument("--rows", action="store_true",
                        help="emit adjacency rows for the search after checking the graph")
    args = parser.parse_args()
    claimed, neighbors = load_graph(args.graph)
    report = audit(neighbors)
    if claimed is not None and claimed != report["score"]:
        sys.exit(f"Stored score {claimed} differs from computed score {report['score']}")
    if args.rows:
        for row in neighbors:
            print(*sorted(row))
    else:
        print(json.dumps(report, indent=2))
