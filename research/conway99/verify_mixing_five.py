"""Check finite consequences used in the five-mixed-block theorem.

The unsigned tables impose necessary conditions only. The proof in
triangle_five.md shows how these conditions and the signed matchings apply
to every triangle in a putative Conway graph.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product


SHAPES = {
    "star and edge": ((0, 1), (0, 2), (0, 3), (4, 5)),
    "four-point path and edge": ((0, 1), (1, 2), (2, 3), (4, 5)),
    "two three-point paths": ((0, 1), (1, 2), (3, 4), (4, 5)),
}


def canonical(edges):
    return min(tuple(sorted(tuple(sorted((p[x], p[y]))) for x, y in edges))
               for p in permutations(range(6)))


def incidence(edges):
    return tuple(tuple(i for i, e in enumerate(edges) if u in e) for u in range(6))


def check_shapes():
    names = {canonical(edges): name for name, edges in SHAPES.items()}
    classes = Counter()
    for edges in combinations(combinations(range(6), 2), 4):
        if all(incidence(edges)):
            classes[names[canonical(edges)]] += 1
    assert sum(classes.values()) == 330
    assert {k: classes[k] for k in names.values()} == {
        "star and edge": 60, "four-point path and edge": 180,
        "two three-point paths": 90,
    }
    return classes


def edge_components(edges):
    """Return the edge indices in each connected component."""
    left = set(range(len(edges)))
    components = []
    while left:
        first = left.pop()
        component = {first}
        labels = set(edges[first])
        while True:
            added = {i for i in left if labels.intersection(edges[i])}
            if not added:
                break
            left.difference_update(added)
            component.update(added)
            labels.update(v for i in added for v in edges[i])
        components.append(frozenset(component))
    return tuple(components)


@lru_cache(None)
def compositions(total, caps):
    if not caps:
        return ((),) if total == 0 else ()
    return tuple((x, *tail) for x in range(min(caps[0], total) + 1)
                 for tail in compositions(total - x, caps[1:]))


def overlap_tables(rows, cols):
    if not rows:
        assert not any(cols)
        yield ()
        return
    for row in compositions(rows[0], cols):
        rest = tuple(x - y for x, y in zip(cols, row))
        for tail in overlap_tables(rows[1:], rest):
            yield (row, *tail)


SIX_COMPOSITIONS_OF_TWO = [
    tuple(int(i == x) + int(i == y) for i in range(6))
    for x, y in combinations_with_replacement(range(6), 2)
]


@lru_cache(None)
def row_choices(overlap):
    choices = []
    for d in SIX_COMPOSITIONS_OF_TWO:
        t = tuple((a - b) % 4 for a, b in zip(d, overlap))
        if sum(t) == 2 and all(r <= 8 - 3*a - b for r, a, b in zip(overlap, d, t)):
            choices.append((d, t))
    return tuple(choices)


def has_group_margins(overlap):
    options = sorted((row_choices(row) for row in overlap), key=len)
    if not options[0] or not all(row_choices(column) for column in zip(*overlap)):
        return False

    @lru_cache(None)
    def can_fill(row, d, t):
        if row == 6:
            return True
        for rd, rt in options[row]:
            next_d = tuple(a - b for a, b in zip(d, rd))
            next_t = tuple(a - b for a, b in zip(t, rt))
            if min(next_d + next_t) >= 0 and can_fill(row + 1, next_d, next_t):
                return True
        return False

    return can_fill(0, (2,)*6, (2,)*6)


def leaf_component_constraints(table, left, right):
    degree = [len(row) for row in incidence(left)]
    components = edge_components(right)
    for row, edge in zip(table, left):
        leaf_count = sum(degree[x] == 1 for x in edge)
        counts = [sum(row[j] for j in component) for component in components]
        if leaf_count >= 1 and any(count % 2 for count in counts):
            return False
        if leaf_count == 2 and max(counts) != 4:
            return False
    return True


def check_pair_tables():
    tables = list(overlap_tables((4,)*4, (4,)*4))
    assert len(tables) == 10147
    retained = {}
    for (lname, left), (rname, right) in product(SHAPES.items(), repeat=2):
        left_stars, right_stars = incidence(left), incidence(right)
        left_components, right_components = edge_components(left), edge_components(right)
        count = 0
        for table in tables:
            transposed = tuple(zip(*table))
            if not leaf_component_constraints(table, left, right):
                continue
            if not leaf_component_constraints(transposed, right, left):
                continue
            residual = tuple(tuple(sum(table[i][j] for i, j in product(a, b))
                                   for b in right_stars) for a in left_stars)
            if not has_group_margins(residual):
                continue
            count += 1
            for table_or_transpose, source_components in ((table, left_components),
                                                           (transposed, right_components)):
                for component in source_components:
                    if len(component) == 1:
                        row, = component
                        assert max(table_or_transpose[row]) == 4
            if len(left_components[0]) == len(left_components[1]) == 2 and \
               len(right_components[0]) == len(right_components[1]) == 2:
                # Each row lies in a single opposite component. For different
                # partitions, the two blocks in a component map to the same one.
                different = any(max(row) != 4 for row in table)
                for component in left_components:
                    images = set()
                    for i in component:
                        used = [k for k, parts in enumerate(right_components)
                                if any(table[i][j] for j in parts)]
                        assert len(used) == 1
                        images.update(used)
                    assert not different or len(images) == 1
        assert count > 0
        retained[lname, rname] = count
    return retained


def signed_mate(point):
    f, component, sign = point
    return f, component, 1 - sign


def center_matchings(points):
    if not points:
        yield {}
        return
    u, *rest = points
    for v in rest:
        if u[0] != v[0] and u[1] != v[1]:
            for mate_map in center_matchings([w for w in rest if w != v]):
                yield {**mate_map, u: v, v: u}


def possible_leaf_images(component, leaves):
    for z, z_mate_image in (leaves, leaves[::-1]):
        if z[0] != component:
            if z_mate_image != (z[0], z[1], 1 - z[2]):
                return False
        elif (z[0], z[1]) == (z_mate_image[0], z_mate_image[1]):
            # Four residual rows need this incidence, but two direct links
            # leave at most two common neighbors in the entire subtable.
            return False
    return True


def check_centers():
    points = list(product(range(3), range(2), range(2)))
    leaves = list(product(range(2), range(2), range(2)))
    count = paired = trials = 0
    for links in center_matchings(points):
        count += 1
        if any(links[signed_mate(u)][0] != links[u][0] for u in points):
            continue
        paired += 1
        for u in points:
            v = links[u]
            if u[2] != 0 or u[0] >= v[0]:
                continue
            assert links[signed_mate(u)] == signed_mate(v)
            for images in permutations(leaves, 2):
                trials += 1
                assert not (possible_leaf_images(u[1], images) and
                            possible_leaf_images(v[1], images))
    assert paired == 16 and trials == 16 * 3 * 8 * 7
    return count, paired, trials


if __name__ == "__main__":
    print("All labeled four-edge shapes with no isolated label:", dict(check_shapes()))
    print("Allowed pair overlap counts after leaf and incidence tests:")
    for shapes, count in check_pair_tables().items():
        print(" ", "/".join(shapes), count)
    print("Center matchings, group-preserving cases, and rejected leaf assignments:",
          check_centers())
