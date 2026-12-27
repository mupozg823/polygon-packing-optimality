"""Exhaust all noncanonical sets of five cells, in units of 1/1000."""

from functools import lru_cache
from itertools import combinations
from math import isqrt

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
M = 10**6
N = 16


# Bound components of unit normals over consecutive rays in all octants.
def turn(x, y):
    return -y, x


def rays():
    first = [(N, k) for k in range(N)] + [(k, N) for k in range(N, 0, -1)]
    for _ in range(4):
        yield from first
        first = [turn(*v) for v in first]


def unit(x, y):
    def interval(q):
        u = isqrt((M * q) ** 2 // (x * x + y * y))
        return (u, u + 1) if q >= 0 else (-u - 1, -u)

    return interval(x), interval(y)


def upper(x, X, cs):
    return max(x * cs[0], x * cs[1], X * cs[0], X * cs[1])


# Vertex coordinates for edge normal zero, multiplied by M; errors < 1.
vertices = [
    (688190, 500000),
    (688190, -500000),
    (-262865, 809016),
    (-262865, -809016),
    (-850650, 0),
]


def sectors():
    endpoints = [unit(*v) for v in rays()]
    for a, b in zip(endpoints, endpoints[1:] + endpoints[:1]):
        c, s = [(min(l, L), max(h, H)) for (l, h), (L, H) in zip(a, b)]
        # h(-n - wall angle) = support of the wall-rotated pentagon at -n.
        costs = []
        V = vertices
        for _ in range(4):
            # Subtract 2/M for the two vertex-coordinate errors.
            lower = max(-upper(x, x, c) - upper(y, y, s) for x, y in V) - 2 * M
            costs.append(lower // 1000)  # now in 1/(1000*M)
            V = [turn(*v) for v in V]
        yield c, s, costs


cones = list(sectors())
assert len(cones) == 8 * N


@lru_cache(6000)
def reach(box):
    x, X, y, Y = box
    a, b, c, d = [(z - 1775) * M for z in (x, y, -X, -Y)]
    return tuple(
        upper(x, X, u) + upper(y, Y, v) - max(0, a + i, b + j, c + k, d + l)
        for u, v, (i, j, k, l) in cones
    )


@lru_cache(100000)
def possible(p, q):
    if sum(max(p[i + 1] - q[i], q[i + 1] - p[i]) ** 2 for i in (0, 2)) < 1376**2:
        return False
    A, B = reach(p), reach(q)
    return any(x + B[i - 4 * N] >= 1376 * M for i, x in enumerate(A))


def exclude(boxes, stats):
    if not all(possible(a, b) for a, b in combinations(boxes, 2)):
        stats[0] += 1
        return
    width, i, j = max(
        (b[j + 1] - b[j], i, j) for i, b in enumerate(boxes) for j in (0, 2)
    )
    assert width > 1, ("unresolved", boxes)
    stats[1] += 1
    for end in (j, j + 1):
        b = list(boxes[i])
        b[end] = (b[j] + b[j + 1]) // 2
        exclude(boxes[:i] + [tuple(b)] + boxes[i + 1 :], stats)


def check():
    cells = [(250, 1087, 0, 1087), (0, 250, 250, 1087)]
    for _ in range(3):
        cells.extend([(-Y, -y, x, X) for x, X, y, Y in cells[-2:]])
    cells.append((-250, 250, -250, 250))
    assert all((X - x) ** 2 + (Y - y) ** 2 < 1376**2 for x, X, y, Y in cells)
    counts = [0, 0, 0]
    stats = [0, 0]
    for ids in combinations(range(9), 5):
        if 8 in ids and len({i // 2 for i in ids}) == 5:
            counts[2] += 1
            continue
        counts[int(8 in ids)] += 1
        exclude([cells[i] for i in ids], stats)
    assert counts == [56, 54, 16] and stats[0] == stats[1] + 110
    print("root classes", counts, "leaves, splits", stats, "nodes", sum(stats))


if __name__ == "__main__":
    check()
