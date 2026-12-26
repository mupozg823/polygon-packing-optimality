"""For the angle strip on the web page: at each of 180 angles, the lightest place for one piece in the container of size s.

The edges of the regions "the piece covers point p" cut the possible places into cells. Every cell has a corner, so it is enough to look
next to each corner. The numbers are ordinary floating point and are for looking at. The proof is the Lean theorem, which covers every angle.
Writes docs/angles.js. A row is computed again only if its points changed.   python3 tools/angles.py [id ...]   (needs numpy)"""
import hashlib, json, math, os, sys
import numpy as np
from placements import ROOT, ROWS, PIECE, load
OUT, N = f'{ROOT}/docs/angles.js', 180
PERIOD = {'octagon': 45, 'hexagon': 60, 'pentagon': 72, 'domino': 180, 'square': 90, 'tri': 120}
def planes(V): # x·n <= h
    V = np.asarray(V, float); E = np.roll(V, -1, 0)-V; n = np.stack([E[:, 1], -E[:, 0]], 1)/np.linalg.norm(E, axis=1)[:, None]; return n, (n*V).sum(1)
def turned(V, a): c, s = math.cos(a), math.sin(a); return np.asarray(V, float)@np.array([[c, s], [-s, c]])
def parts(piece, V): # the L-tromino is two rectangles
    if piece != 'tromino': return [V]
    o, a, b = V[0], (V[1]-V[0])/2, (V[5]-V[0])/2; return [np.array([o, o+2*a, o+2*a+b, o+b]), np.array([o, o+a, o+a+2*b, o+2*b])]
def rooms(d, V): # where the centre can be: convex regions
    if d['box'] != 'ell': n, h = planes(d['outline']); return [(n, h-(V@n.T).max(0))]
    s, wall = d['s'], np.array([[1, 0], [-1, 0], [0, 1], [0, -1.]]); n, h = planes(V); cut = (n > -1e-9).all(1); o = []
    for m, k in [(wall[0], -V[:, 0].max()), (wall[2], -V[:, 1].max()), *zip(n[cut], -h[cut])]:
        o.append((np.vstack([wall, m]), np.append(s-(V@wall.T).max(0), k)))
    return o
def weight(d, H, X): # covered weight and distance to the nearest change
    P = np.array([p[:2] for p in d['points']]); w = np.array([p[2] for p in d['points']], float)/d['need']; worst = np.full((len(X), len(P)), np.inf)
    for n, h in H:
        a, b, m = P@n.T-h, X@n.T, np.full((len(X), len(P)), -np.inf)
        for k in range(len(h)): np.maximum(m, a[None, :, k]-b[:, k, None], out=m)
        np.minimum(worst, m, out=worst)
    return (worst <= 1e-9)@w, np.abs(worst).min(1)
def corners(d, polys, n, h):
    """Places next to a crossing of two edges, inside the region n·x <= h."""
    A = np.concatenate([q for q in polys]); D = np.concatenate([np.roll(q, -1, 0)-q for q in polys]); far = 4*max(abs(v) for p in d['outline'] for v in p)+9
    A = np.vstack([A, n*h[:, None]-far*np.stack([-n[:, 1], n[:, 0]], 1)]); D = np.vstack([D, 2*far*np.stack([-n[:, 1], n[:, 0]], 1)]); o = []
    for i in range(len(A)-1):
        B, F = A[i+1:], D[i+1:]; t = D[i, 0]*F[:, 1]-D[i, 1]*F[:, 0]; ok = np.abs(t) > 1e-9*np.linalg.norm(F, axis=1)*np.linalg.norm(D[i]); B, F, t = B[ok], F[ok], t[ok]
        q = B-A[i]; u, v = (q[:, 0]*F[:, 1]-q[:, 1]*F[:, 0])/t, (q[:, 0]*D[i, 1]-q[:, 1]*D[i, 0])/t; ok = (u > -1e-7) & (u < 1+1e-7) & (v > -1e-7) & (v < 1+1e-7)
        X = A[i]+u[ok, None]*D[i]; F = F[ok]/np.linalg.norm(F[ok], axis=1)[:, None]; e = D[i]/np.linalg.norm(D[i]); ok = (X@n.T <= h+1e-7).all(1); X, F = X[ok], F[ok]
        for a in (e+F, e-F, -e+F, -e-F): o.append(X+2e-5*a/np.linalg.norm(a, axis=1)[:, None])
    X = np.concatenate(o); return X[(X@n.T <= h).all(1)]
def lightest(d, a, rng):
    V = turned(PIECE[d['piece']], a); C = parts(d['piece'], V); H = [planes(q) for q in C]; R = [r for r in rooms(d, V)]
    polys = [np.array(p[:2])-q for p in d['points'] for q in C]; best = None
    for n, h in R:
        X = corners(d, polys, n, h)
        for i in range(0, len(X), 40000):
            w, m = weight(d, H, X[i:i+40000]); j = np.lexsort((-m, w))[0]
            if best is None or w[j] < best[0]-1e-12: best = (w[j], m[j], X[i+j], n, h)
    if best is None: return None # the piece does not fit at this angle
    w, m, x, n, h = best
    for r in (.1, .03, .01, .003, .001, .0003, .0001)*3: # step away from the edges of the cell
        X = x+rng.normal(size=(60, 2))*r; u, k = weight(d, H, X); k = np.where((np.abs(u-w) < 1e-12) & (X@n.T <= h).all(1), k, -1); j = k.argmax()
        if k[j] > m: m, x = k[j], X[j]
    for digits in (3, 4, 5, 6, 7):
        y = np.round(x, digits)
        if abs(weight(d, H, y[None])[0][0]-w) < 1e-12 and (y@n.T <= h+1e-9).all(): return [round(float(w), 6), float(y[0]), float(y[1])]
    return [round(float(w), 6), float(x[0]), float(x[1])]
def mark(d): return hashlib.sha256(json.dumps([d['points'], d['s'], d['piece'], d['box'], N]).encode()).hexdigest()[:12]
def read(): return json.loads(open(OUT, encoding='utf-8').read().split('=', 1)[1].rstrip().rstrip(';')) if os.path.exists(OUT) else {}
if __name__ == '__main__':
    asked, all_ = sys.argv[1:], [r for r in ROWS if load(r)['points']]
    for r in asked or all_:
        d = load(r); old = read().get(r)
        if old and old['of'] == mark(d): print(r, 'unchanged'); continue
        per = math.radians(PERIOD.get(d['piece'], 360)); rng = np.random.default_rng(1); L = [lightest(d, per*(i+.5)/N, rng) for i in range(N)] # between the special angles
        now = read(); now[r] = dict(of=mark(d), at=L); now = {k: now[k] for k in ROWS if k in now}
        open(OUT, 'w', encoding='utf-8').write('window.ANGLES = '+json.dumps(now, separators=(',', ':'))+';\n'); w = [x[0] for x in L if x]; print(f'{r:10} least {min(w, default=0):.6f} most {max(w, default=0):.6f}', flush=True)
