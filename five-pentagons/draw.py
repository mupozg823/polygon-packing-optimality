"""Original vector diagram derived solely from the reconstruction formulas."""

from math import sin, cos, pi, sqrt
from cmath import rect
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import points, S, R


def value(q):
    root = sqrt((5 + sqrt(5)) / 2)
    return sum(float(c) * root**i for i, c in enumerate(q.v))


def xy(z):
    return f"{320 + 300 * z.real:.5f},{320 - 300 * z.imag:.5f}"


def polygon(p):
    x, y, b = p
    return [
        (complex(value(x), value(y)) + value(R) * rect(1, (b + 2 + 4 * i) * pi / 10))
        * 2
        / value(S)
        for i in range(5)
    ]


def circle(p, r, color):
    x, y = xy(p).split(",")
    return f'<circle cx="{x}" cy="{y}" r="{r}" fill="{color}"/>'


def interval(poly, angle, sg):
    projections = [(v * rect(1, -angle)).real for v in poly]
    h = max(sg * x for x in projections) * sg
    ends = [
        (v * rect(1, -angle)).imag
        for v in poly
        if abs((v * rect(1, -angle)).real - h) < 1e-9
    ]
    return h, min(ends), max(ends)


parts = [
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 640" width="640" height="640">',
    "<title>Five unit regular pentagons in the proof frame</title>",
    "<desc>Dots mark centres. Orange marks two point contacts and two shared edge segments.</desc>",
    '<rect x="20" y="20" width="600" height="600" fill="white"/>',
]
polys = list(map(polygon, points))
for i, p in enumerate(polys):
    colour = "#a2d6ce" if i == 0 else "#dfebf4"
    parts.append(
        '<polygon points="'
        + " ".join(map(xy, p))
        + f'" stroke="#19364b" stroke-width="2" fill="{colour}"/>'
    )
    parts.append(circle(sum(p) / 5, 4, "#19364b"))
for k, a in enumerate((3, 8, 12, 17), 1):
    angle = a * pi / 10
    x, l, u = interval(polys[0], angle, 1)
    y, v, w = interval(polys[k], angle, -1)
    assert abs(x - y) < 1e-9 and max(l, v) <= min(u, w) + 1e-9
    p = rect(1, angle) * complex(x, max(l, v))
    q = rect(1, angle) * complex(x, min(u, w))
    if abs(p - q) < 1e-8:
        parts.append(circle(p, 5, "#b83e1f"))
    else:
        parts.append(
            f'<path d="M {xy(p)} L {xy(q)}" stroke="#b83e1f" stroke-linecap="round" stroke-width="5"/>'
        )
parts.append(
    '<rect x="20" y="20" width="600" height="600" fill="none" stroke="#132c41" stroke-width="3"/></svg>'
)
Path(__file__).with_name("pentagons.svg").write_text("\n".join(parts) + "\n")
