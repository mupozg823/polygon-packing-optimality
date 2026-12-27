"""Unit pentagons. Rebuild the proof with integer boxes and quartic arithmetic.
Angles are indexed in steps of 18 degrees. No numerical optimizer or input files.
"""

import sys
from pathlib import Path
from fractions import Fraction
from itertools import product, combinations
from functools import cache

sys.path.insert(0, str(Path(__file__).resolve().parent))
from field5 import Q, sign, g
import centres

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

one = Q(1)
zero = Q()
root = 2 * g * g - 5
assert sign(root) > 0 and root * root == 5
S = (29 + 15 * root) / 4 - (6 + 3 * root) * g / 2
T = S / 2


def quartic(y):
    return (((4 * y - 116) * y + 114) * y + 754) * y + 439


lo, hi = map(Fraction, ("3.549034755212990", "3.549034755212991"))
assert quartic(S) == 0 and quartic(lo) > 0 > quartic(hi)
assert sign(S - lo) > 0 and sign(hi - S) > 0
assert 16 * hi**3 + 228 * hi + 754 < 348 * lo**2
cosines = [one, g / 2]
while len(cosines) < 20:
    cosines.append(g * cosines[-1] - cosines[-2])


def cos(i):
    return cosines[i % 20]


def sin(i):
    return cos(5 - i)


def h(i):
    return R * cos(i % 4 - 2)


R = one / (2 * sin(2))
r = h(0)
P = (r - h(3)) / (cos(3) + sin(3))
assert sign(T - 2 * R) > 0 and sign(-P) > 0 and sign(T + P - R) > 0
assert sign(Q(1775) / 1000 - T) > 0 and sign(r - Q(688) / 1000) > 0
assert 1337**2 + 250**2 < 1376**2
for angle, coords in zip([2, -2, 6, -6, 10], centres.vertices, strict=True):
    for a, b in zip((R * cos(angle), R * sin(angle)), coords):
        v = centres.M * a - b
        assert sign(1 - v) > 0 and sign(1 + v) > 0


def placements():
    # In the proof frame, return (x, y, outward edge-normal phase).
    yield P, zero, 0
    for k, b in enumerate((15, 15, 10, 10)):
        x, y = T - h(10 - b), T - h(15 - b)
        for _ in range(k):
            x, y = -y, x
        yield x, y, (b + 10 + 5 * k) % 4


points = list(placements())


def upper():
    walls = []
    contacts = []
    for i, (x, y, b) in enumerate(points):
        for w in range(0, 20, 5):
            slack = T - x * cos(w) - y * sin(w) - h(w - b)
            assert sign(slack) >= 0
            if slack == 0:
                walls.append((i, w * 18))
    for i, j in combinations(range(5), 2):
        x, y, b = points[i]
        u, v, d = points[j]

        def gap(a):
            return (u - x) * cos(a) + (v - y) * sin(a) - h(a - b) - h(a + 10 - d)

        # Either an edge normal or a coordinate direction suffices here.
        assert any(sign(gap(a)) >= 0 for a in range(20))
        if i == 0:
            a = [3, 8, 12, 17][j - 1]
            assert gap(a) == 0
            contacts.append((j, a * 18))
    assert len(walls) == 8
    print("20 wall tests, 10 pair tests. Tight walls (piece, degrees)", walls)
    print("Central contacts (piece, degrees)", contacts)


def arena():
    # Independent simplification of the radical data in the P86 current answer.
    # The account history is separate from when the radicals were published.
    v = 4 * sin(2)
    assert sign(v) > 0 and v * v == 10 - 2 * root
    w = root * v
    radius = (1320 - 180 * root - 365 * v + 389 * w) / 8780
    assert radius * S == R
    A = (778 - 146 * root + 21 * v + 57 * w) / 3512
    B = (105 + 285 * root + 395 * v + 6 * w) / 8780
    C = (2310 - 315 * root - 90 * v + 132 * w) / 4390
    t = (4 + 4 * root - 3 * v - w) / 4
    for index, (X, Y, q) in zip(
        (2, 0, 3, 1, 4),
        (
            (A, B, t),
            (one / 2, C, -t),
            (1 - A, B, t),
            (B, 1 - A, zero),
            (1 - B, 1 - A, (w - 5 * v) / 20),
        ),
        strict=True,
    ):
        x, y, b = points[index]
        assert S * X == T - y and S * Y == T + x
        # +90 degrees, plus 36 degrees from edge normal to vertex.
        assert any(
            cos(i) * (1 + q * q) == 1 - q * q and sin(i) * (1 + q * q) == 2 * q
            for i in range(b + 7, b + 27, 4)
        )
    print("P86 current radical radius, five centres and vertex phases: exact match")


breaks = (0, 2, 3, 5)
E = {a: r + cos(a) * h(10 - a) + sin(a) * h(15 - a) for a in breaks}
assert E[0] == E[5] == r + R and E[2] == E[3]
assert sign(E[0] + r - T - one / 4) > 0


def coefficients(vals):
    # Recover a polynomial of degree <= d from samples at 0, ..., d.
    # Lagrange interpolation uses only rational and field operations.
    result = [zero] * len(vals)
    for i, v in enumerate(vals):
        poly = [one]
        for j in range(len(vals)):
            if j == i:
                continue
            poly = [(a - j * b) / (i - j) for a, b in zip([zero] + poly, poly + [zero])]
        result = [b + v * a for a, b in zip(poly, result)]
    return [sign(a) for a in result]


def corners():
    for l, u in zip(breaks, breaks[1:]):
        for a, b in product((l, u), (10, 15)):
            assert sign(h(a - b) + cos(a) * h(10 - b) + sin(a) * h(15 - b) - E[a]) >= 0
        vals = []
        for t in range(5):
            x, y = cos(l) + t * cos(u), sin(l) + t * sin(u)
            d = x * x + y * y
            F = (
                r * d
                + x * (h(10 - l) + t * h(10 - u))
                + y * (h(15 - l) + t * h(15 - u))
            )
            L = E[l] + t * E[u]
            vals.append(F * F - d * L * L)
        signs = coefficients(vals)
        assert min(signs) >= 0
        print("corner", 18 * l, 18 * u, "ascending signs", signs)


# A direction (i,j) in quadrant k means local angle 18*i+j*theta.
options = [
    [(2, 0), (3, 0)] + [(i, 1) for i in range(5) if (i + 5 * k) % 4 == 0]
    for k in range(4)
]
assert [len(o) for o in options] == [4, 3, 3, 3]
assert sign((1 + cos(1)) / 2 - Q(143**2) / 145**2) > 0


@cache
def direction(i, j, t):
    # Return B times cosine and sine, with no division by B.
    assert j in (-1, 0, 1)
    a, b = 12 * (1 + t), j * t
    return (a * a - b * b) * cos(i) - 2 * a * b * sin(i) + (1 - j * j) * t * t * cos(
        i
    ), (a * a - b * b) * sin(i) + 2 * a * b * cos(i) + (1 - j * j) * t * t * sin(i)


@cache
def deficit(k, index, t):
    i, j = options[k][index]
    x, y = direction(i, j, t)
    den = 144 * (1 + t) ** 2 + t * t
    if j:
        l, u = next((a, b) for a, b in zip(breaks, breaks[1:]) if a <= i < b)
        left = x * sin(u) - y * cos(u)
        right = y * cos(l) - x * sin(l)
        expense = (left * E[l] + right * E[u]) / sin(u - l)
        support = r * den
    else:
        expense = E[i] * den
        # Continue from the left at each multiple of 72 degrees.
        phase = i + 5 * k
        vertex = 4 * ((phase - 1) // 4) + 2
        support = R * direction(phase - vertex, -1, t)[0]
    return expense + support - (x + y) * T


@cache
def determinant(a, b, t):
    k, index = a
    l, other = b
    i, j = options[k][index]
    u, v = options[l][other]
    return direction(5 * (l - k) + u - i, v - j, t)[1]


@cache
def weight_signs(a, b):
    return min(coefficients([determinant(a, b, t) for t in range(3)]))


def triple(ids):
    pairs = [(ids[1], ids[2]), (ids[2], ids[0]), (ids[0], ids[1])]
    small = [weight_signs(a, b) for a, b in pairs]
    if min(small) < 0 or max(small) <= 0:
        return False
    values = [
        sum(
            determinant(a, b, t) * deficit(k, j, t)
            for (a, b), (k, j) in zip(pairs, ids)
        )
        for t in range(5)
    ]
    return min(coefficients(values)) >= 0


def balance():
    triples = {}
    assignments = 0
    for choice in product(*(range(len(o)) for o in options)):
        ok = False
        for ids in combinations(enumerate(choice), 3):
            if ids not in triples:
                triples[ids] = triple(ids)
            ok |= triples[ids]
        assert ok, choice
        assignments += 1
    assert assignments == 108 and len(triples) == 135
    print(
        "direction assignments",
        assignments,
        "valid triples",
        sum(triples.values()),
        "of",
        len(triples),
    )


if __name__ == "__main__":
    upper()
    arena()
    corners()
    balance()
    a, b = (-1087, -1020, 354, 459), (-669, -565, -816, -748)
    assert sum(max(a[i + 1] - b[i], b[i + 1] - a[i]) ** 2 for i in (0, 2)) == 1898109
    assert (
        max(x + centres.reach(b)[i - 64] for i, x in enumerate(centres.reach(a)))
        == 1353796121
    )
    assert not centres.possible(a, b)
    centres.check()
    print("PASS: 3.549034755212990 < S < 3.549034755212991")
