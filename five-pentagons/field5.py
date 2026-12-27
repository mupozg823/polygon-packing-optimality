"""Exact arithmetic in Q(g), g=2*cos(18 degrees), g^4=5*g^2-5."""

from fractions import Fraction as F
from functools import cache

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


class Q:
    def __init__(self, a=0, b=0, c=0, d=0):
        self.v = tuple(map(F, (a, b, c, d)))

    def __eq__(self, y):
        return self.v == as_q(y).v

    def __hash__(self):
        if not any(self.v[1:]):
            return hash(self.v[0])
        return hash(self.v)

    def __neg__(self):
        return Q(*(-a for a in self.v))

    def __add__(self, y):
        return Q(*(a + b for a, b in zip(self.v, as_q(y).v)))

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return y + (-self)

    def __mul__(self, y):
        a, b, c, d = self.v
        p, q, r, s = as_q(y).v
        u = a * p
        v = a * q + b * p
        w = a * r + b * q + c * p
        z = a * s + b * r + c * q + d * p
        t = b * s + c * r + d * q + 5 * d * s
        return Q(
            u - 5 * t,
            v - 5 * (c * s + d * r),
            w + 5 * t - 5 * d * s,
            z + 5 * (c * s + d * r),
        )

    __rmul__ = __mul__

    @cache
    def inverse(self):
        a, b, c, d = self.v
        conjugate = Q(a, -b, c, -d)
        u, v, w, z = (self * conjugate).v
        assert v == z == 0
        # g^2 and 5-g^2 are the two roots of X^2-5X+5.
        norm = u * u + 5 * u * w + 5 * w * w
        inv = conjugate * Q((u + 5 * w) / norm, 0, -w / norm)
        assert self * inv == 1
        return inv

    def __truediv__(self, y):
        return self * as_q(y).inverse()


def as_q(x):
    return x if isinstance(x, Q) else Q(x)


def f(x):
    return x**4 - 5 * x**2 + 5


low = F("1.902113032590307144232878666758")
high = low + F(1, 10**30)
assert F(19, 10) < low < high < 2 and f(low) < 0 < f(high)


@cache
def sign(x):
    if x == 0:
        return 0
    a = b = F(0)
    for q in reversed(as_q(x).v):
        a, b = min(a * low, a * high) + q, max(b * low, b * high) + q
    assert a > 0 or b < 0, ("unresolved algebraic sign", x.v)
    return 1 if a > 0 else -1


g = Q(0, 1)
assert g * g * g * g == 5 * g * g - 5
