"""Elementary floating-point check, written without using the Lean checker's logic.

1. The placed pieces have the stated side lengths, lie in the container of size s, and do not overlap.
2. Random placements of one piece in that container always cover weight >= need,
   and the total weight is < n * need.
   For three theorems a lighter placement is allowed if its centre and angle lie in a stored zone; it still covers >= low,
   and the total weight is < need + (n - 1) * low, so every piece of a packing would have to be in a zone.
It does not read the half-planes stored in the certificates: Lean proves that those are the pieces and containers
defined in Optima.lean. A pass is evidence that the files describe the stated problem. It is not a proof; the proof is the Lean theorem.
Needs numpy.   python3 tools/check_numbers.py [samples per theorem]
"""
import itertools, math, sys
import numpy as np
from placements import ROWS, PIECE, load
def planes(V):
    V = np.asarray(V, float); E = np.roll(V, -1, 0)-V; N = np.stack([E[:, 1], -E[:, 0]], 1)/np.linalg.norm(E, axis=1)[:, None]
    return N, (N*V).sum(1)
def gap(A, B): return max(max(((Y@N.T).min(0)-h).max() for N, h in [planes(X)]) for X, Y in ((A, B), (B, A)))
def convex(V):
    if len(V) == 6 and abs(np.linalg.norm(np.subtract(V[1], V[0]))-2) < 1e-9: # tromino: corner, two arms
        o, a, b = np.array(V[0]), np.subtract(V[1], V[0])/2, np.subtract(V[5], V[0])/2
        return [np.array([o, o+2*a, o+2*a+b, o+b]), np.array([o, o+a, o+a+2*b, o+2*b])]
    return [np.asarray(V, float)]
def inside(kind, s, V): # signed margin of a vertex set (..., k, 2) in the container; for the L the caller also tests the notch
    if kind == 'ell': return s-np.abs(V).max((-1, -2))
    if kind == 'cir': return s-np.linalg.norm(V, axis=-1).max(-1)
    from placements import container
    N, h = planes(container(kind, s)); return (h-(V@N.T).max(-2)).min(-1)
def notch(s, C): # piece (convex) against the open quadrant x>0, y>0
    big = np.array([[0, 0], [9*s, 0], [9*s, 9*s], [0, 9*s]]); return gap(C, big)
SIDES = {'octagon': [1]*8, 'hexagon': [1]*6, 'pentagon': [1]*5, 'domino': [2, 1, 2, 1], 'tromino': [2, 1, 1, 1, 1, 2],
         'square': [1]*4, 'tan': [1, math.sqrt(2), 1], 'tri': [1]*3}
def side_error(piece, V): # a wrong stored rotation (cos² + sin² ≠ 1) shows up here as well
    V = np.asarray(V, float); return np.abs(np.linalg.norm(np.roll(V, -1, 0)-V, axis=1)-SIDES[piece]).max()
def main(m):
    rng = np.random.default_rng(1); ok = True
    for r in ROWS:
        d = load(r); s, k = d['s'], d['box']; P = [convex(V) for V in d['pieces']]
        fit = min(inside(k, s, np.asarray(V)) for V in d['pieces'])
        if k == 'ell': fit = min([fit]+[notch(s, c) for q in P for c in q])
        sep = min(gap(a, b) for p, q in itertools.combinations(P, 2) for a in p for b in q) if len(P) > 1 else 0.
        side = max(side_error(d['piece'], V) for V in d['pieces'])
        if not d['points']: # the proof uses no weighted points, so only the packing is tested
            good_row = len(P) == d['n'] and side < 1e-9 and fit > -1e-9 and sep > -1e-9; ok &= bool(good_row)
            print(f"{r:10} sides {side:.0e} fit {fit:+.1e} gap {sep:+.1e} | packing only | {'ok' if good_row else 'FAIL'}"); continue
        need = d['need']
        W = np.array([p[2] for p in d['points']], float)/need; X = np.array([p[:2] for p in d['points']]); base = convex(PIECE[d['piece']]); allv = np.vstack(base)
        th = np.concatenate([rng.uniform(0, 2*math.pi, m), rng.integers(0, 48, m)*math.pi/24+rng.choice([0, 1e-3, -1e-3], m)])
        c, sn = np.cos(th), np.sin(th); Rm = np.stack([np.stack([c, -sn], -1), np.stack([sn, c], -1)], -2)
        V = np.einsum('mij,kj->mki', Rm, allv); lo, hi = V.min(1), V.max(1); O = np.asarray(d['outline']); a, b = O.min(0)-lo, O.max(0)-hi
        u = rng.uniform(-.15, 1.15, (len(th), 2)).clip(0, 1); t = a+(b-a)*u
        good = inside(k, s, V+t[:, None]) > -1e-12
        if k == 'ell':
            z = np.stack([np.zeros(len(th))]*2, -1); sepq = np.zeros(len(th), bool)
            for N, h in [planes(allv)]:
                Nr = np.einsum('mij,kj->mki', Rm, N); sepq |= ((Nr >= -1e-12).all(-1) & (h+(Nr*t[:, None]).sum(-1) <= 1e-12)).any(-1)
            hiV = (V+t[:, None]).max(1); good &= sepq | (hiV <= 1e-12).any(-1)
        Q = np.einsum('mji,mkj->mki', Rm[good], X[None]-t[good][:, None]); cov = np.zeros(Q.shape[:2], bool)
        for part in base:
            N, h = planes(part); cov |= (Q@N.T <= h+1e-9).all(-1)
        wt = (cov*W).sum(1); low = wt.min() if good.any() else float('nan'); part, note = 1., ''
        if 'zones' in d:
            part = d['low']/need; per = {'octagon': math.pi/4, 'hexagon': math.pi/3}[d['piece']]; light = wt < 1-1e-12; held = np.zeros(light.sum(), bool); tl, al = t[good][light], th[good][light]
            for x0, x1, y0, y1, t0, t1 in d['zones']:
                held |= (tl[:, 0] >= x0-1e-9) & (tl[:, 0] <= x1+1e-9) & (tl[:, 1] >= y0-1e-9) & (tl[:, 1] <= y1+1e-9) & ((al-t0+1e-9) % per <= t1-t0+2e-9)
            note = f', {light.sum()} below 1, all in zones' if held.all() else f', {(~held).sum()} below 1 OUTSIDE the zones'; low = low if held.all() else -1.
        good_row = len(P) == d['n'] and side < 1e-9 and fit > -1e-9 and sep > -1e-9 and low >= part-1e-12 and W.sum() < 1+(d['n']-1)*part
        ok &= bool(good_row)
        print(f"{r:10} sides {side:.0e} fit {fit:+.1e} gap {sep:+.1e} | total weight {W.sum():.6f} < {1+(d['n']-1)*part:.4g} | {good.sum():7d} placements, least weight {low:.6f}{note} | {'ok' if good_row else 'FAIL'}")
    print('all ok' if ok else 'FAILED'); return 0 if ok else 1
if __name__ == '__main__': sys.exit(main(int(sys.argv[1]) if len(sys.argv) > 1 else 20000))
