"""Elementary floating-point check, written without using the Lean checker's logic.

1. The placed pieces have the stated side lengths, lie in the container of size s, and do not overlap.
2. Random placements of one piece in that container always cover weight >= need,
   and the total weight is < n * need.
   For four theorems a lighter placement is allowed if its centre and angle lie in a stored zone; it still covers >= low,
   and the total weight is < need + (n - 1) * low, so every piece of a packing would have to be in a zone.
3. Pieces placed at random in a slightly smaller container: some point lies strictly inside two of them, or (four theorems) all centres are in zones.
4. docs/angles.js, the strip on the web page: every place listed there lies in the container and covers the weight listed, never below the least allowed.
5. docs/checks.js, the cases on the web page. Short certificates: random placements go down the tree of cases and always end where the points inside weigh enough,
   and the lines of a case without room exclude each other. Zones: the listed cases leave out no way to choose n zones, random pieces placed in them overlap,
   and none overlap less than the ones drawn.
With --spoiled, test 3 gets a quarter of the points (or no zones), test 4 gets weights that are 1% too low, and test 5 gets points moved by 5% or one case less. The run then succeeds only if these tests reject every row.
It does not read the half-planes stored in the certificates: Lean proves that those are the pieces and containers
defined in Optima.lean. A pass is evidence that the files describe the stated problem. It is not a proof; the proof is the Lean theorem.
Needs numpy.   python3 tools/check_numbers.py [samples per theorem] [--spoiled]
"""
import itertools, json, math, os, sys
import numpy as np
from placements import ROOT, ROWS, PIECE, load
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
PERIOD = {'octagon': 45, 'hexagon': 60, 'pentagon': 72, 'domino': 180, 'square': 90, 'tri': 120}
def fits(d, s, base, Rm, t): # which placements lie in the container of size s, for pieces turned by Rm and moved by t
    allv = np.vstack(base); V = np.einsum('mij,kj->mki', Rm, allv)+t[:, None]; good = inside(d['box'], s, V) > -1e-9
    if d['box'] == 'ell': # the piece leaves the open quadrant x, y > 0 free if an edge of the piece or an axis separates them
        N, h = planes(allv); Nr = np.einsum('mij,kj->mki', Rm, N); good &= ((Nr >= -1e-12).all(-1) & (h+np.einsum('mki,mi->mk', Nr, t) <= 1e-9)).any(-1) | (V.max(1) <= 1e-9).any(-1)
    return good
def covered(base, X, Rm, t, slack): # slack > 0 counts the edge, slack < 0 only what is strictly inside
    Q = np.einsum('mji,mkj->mki', Rm, X[None]-t[:, None]); c = np.zeros(Q.shape[:2], bool)
    for part in base: N, h = planes(part); c |= (Q@N.T <= h+slack).all(-1)
    return c
turn = lambda a: np.stack([np.stack([np.cos(a), -np.sin(a)], -1), np.stack([np.sin(a), np.cos(a)], -1)], -2)
def stand(V, P): # angle and place of a piece in the packing
    V, P = np.asarray(V), np.asarray(P); best = (9, 0, 0)
    for k in range(len(V)):
        W = np.roll(V, -k, 0); a = math.atan2(*(W[1]-W[0])[::-1])-math.atan2(*(P[1]-P[0])[::-1]); Q = P@turn(np.array([a]))[0].T; t = W[0]-Q[0]; best = min(best, (float(np.abs(Q+t-W).max()), a, tuple(t)))
    return best
def board(d, base, X, rng, m):
    """All n pieces in a container of size f*s, with the points moved in by the factor f: shaken packings, mixed with places at random.
    Returns the number of boards, and how many have no point strictly inside two pieces although some centre is outside the zones."""
    many = bad = 0; per = math.radians(PERIOD.get(d['piece'], 360)); O = np.asarray(d['outline']); poses = [stand(V, PIECE[d['piece']]) for V in d['pieces']]; assert max(p[0] for p in poses) < 1e-6
    for f in (.9, .95, .98, .99, .999):
        P, Z = [], []
        for _, a0, t0 in poses:
            wild = rng.random(m) < .1; big = .5*rng.random(m)**6; th = np.where(wild, rng.uniform(0, 7, m), a0+big*rng.normal(size=m)*(rng.random(m) < .7)); Rm = turn(th); V = np.einsum('mij,kj->mki', Rm, np.vstack(base)); a, b = f*O.min(0)-V.min(1), f*O.max(0)-V.max(1)
            t = np.where(wild[:, None], a+(b-a)*rng.random((m, 2)), f*np.asarray(t0)+big[:, None]*rng.normal(size=(m, 2))); t = np.minimum(np.maximum(t, a), b); i = fits(d, f*d['s'], base, Rm, t); u = t[i]/f; al = th[i]; z = np.zeros(len(u), bool)
            for x0, x1, y0, y1, t0_, t1_ in d.get('zones', []): z |= (u[:, 0] >= x0-1e-9) & (u[:, 0] <= x1+1e-9) & (u[:, 1] >= y0-1e-9) & (u[:, 1] <= y1+1e-9) & ((al-t0_+1e-9) % per <= t1_-t0_+2e-9)
            P.append(covered(base, f*X, Rm[i], t[i], -1e-7)); Z.append(z)
        if not all(len(p) for p in P): continue
        pick = [rng.integers(0, len(p), 4*m) for p in P]; twice = (sum(p[i].astype(np.int16) for p, i in zip(P, pick)) > 1).any(1); zone = np.all([z[i] for z, i in zip(Z, pick)], 0); many += 4*m; bad += int((~(twice | zone)).sum())
    return many, bad
def strip(d, base, X, W, part, listed, spoiled):
    """The places in docs/angles.js: inside, and covering what is listed."""
    N = len(listed['at']); i = [k for k, x in enumerate(listed['at']) if x]; L = np.array([listed['at'][k] for k in i]); th = math.radians(PERIOD.get(d['piece'], 360))*(np.array(i)+.5)/N; t = L[:, 1:]; Rm = turn(th); L[:, 0] *= .99 if spoiled else 1
    wt = covered(base, X, Rm, t, 1e-9)@W; return bool(fits(d, d['s'], base, Rm, t).all() and np.abs(wt-L[:, 0]).max() < 2e-6 and L[:, 0].min() >= part-1e-6)
def tree(d, c, m, rng, spoiled):
    """A short certificate from docs/checks.js, followed with floating-point numbers."""
    r = math.sqrt(c['d']); v = lambda x: x[0]+x[1]*r; L = c['L']; E, H = (np.array([[v(x) for x in t] for t in c[k]]) for k in ('edges', 'walls')); X = np.array([[v(x)/L for x in s] for s, _ in c['sites']]); w = [k for _, k in c['sites']]; base = convex(PIECE[d['piece']]); V0 = np.array([[v(x)/L for x in t] for t in c['verts']])
    if not spoiled and not (np.allclose(X, [q[:2] for q in d['points']], atol=1e-9) and w == [q[2] for q in d['points']] and c['need'] == d['need']): return False
    if spoiled: X = X*1.05
    end = 0.
    for arc in c['arcs']:
        head, *ins = arc.split(' '); h = [int(x) for x in head.split(',')]; lo, hi = (2*math.atan2(v(h[i+2:i+4]), v(h[i:i+2])) for i in (0, 4)); todo = [((), (), 0)]; nodes = {}; leaves = []
        if abs(lo-end) > 1e-9: return False
        end = hi
        for i in ins: # the state is the points inside, the points past a side, and how the piece avoids the missing square
            g = todo.pop(); nodes[g] = i
            if i[0] == 's': j = int(i[1:]); todo += [(g[0], g[1]+((j, e),), g[2]) for e in reversed(range(len(E)))]+[(g[0]+(j,), g[1], g[2])]
            elif i == 'q': todo += [(g[0], g[1], q) for q in reversed(range(1, 3+len(E)))]
            else: leaves.append((g, i))
        if todo: return False
        for a in rng.uniform(lo, hi, 3): # the cases without room
            R = turn(np.array([a]))[0]; N, V = E[:, :2]@R.T, V0@R.T
            def con(x):
                i, *j = map(int, x[1:].split('.')); j = j[0] if j else 0
                if x[0] == 'W': return np.r_[H[i, :2], H[i, 2]-H[i, :2]@V[j]]
                if x[0] in 'XY': k = 'XY'.index(x[0]); return np.r_[np.eye(2)[k], -V[i][k]]
                if x[0] == 'Q': return np.r_[N[i], -E[i, 2]]
                return np.r_[N[j], N[j]@X[i]-E[j, 2]]*(1 if x[0] == 'O' else -1)
            for g, i in leaves:
                if i == 'w':
                    if sum(w[j] for j in g[0]) < c['need']: return False
                elif i == 'n':
                    if N[g[2]-3].min() > 1e-9: return False
                else:
                    x, y, z = map(con, i.split(',')); u = np.array([y[0]*z[1]-y[1]*z[0], z[0]*x[1]-z[1]*x[0], x[0]*y[1]-x[1]*y[0]])
                    if not all((k in g[0] if q[0] == 'I' else (k, int(q.split('.')[1])) in g[1] if q[0] == 'O' else g[2] == {'X': 1, 'Y': 2, 'Q': 3+k}.get(q[0], g[2])) for q in i.split(',') for k in [int(q[1:].split('.')[0])]): return False
                    if u.min() < -1e-9 or u@[x[2], y[2], z[2]] > 1e-7: return False
        a = rng.uniform(lo, hi, m); Rm = turn(a); O = np.asarray(d['outline']); Q = np.einsum('mij,kj->mki', Rm, np.vstack(base)); l, u = O.min(0)-Q.min(1), O.max(0)-Q.max(1); t = l+(u-l)*rng.random((m, 2)); ok = fits(d, d['s'], base, Rm, t); Rm, t = Rm[ok], t[ok]
        N = np.einsum('mij,kj->mki', Rm, E[:, :2]); past = np.einsum('mei,mji->mje', N, X[None]-t[:, None]) > E[:, 2]; Q = np.einsum('mij,kj->mki', Rm, V0)+t[:, None]; face = np.concatenate([(Q <= 1e-9).all(1), (np.einsum('mei,mi->me', N, -t) > E[:, 2]-1e-9) & (N > -1e-12).all(-1)], 1)
        for k in range(len(t)):
            g = ((), (), 0)
            while True:
                i = nodes[g]
                if i[0] == 's': j = int(i[1:]); e = np.flatnonzero(past[k, j]); g = (g[0], g[1]+((j, int(rng.choice(e))),), g[2]) if len(e) else (g[0]+(j,), g[1], g[2])
                elif i == 'q': g = (g[0], g[1], 1+int(rng.choice(np.flatnonzero(face[k]))))
                else: break
            if i != 'w': return False
    return abs(end-math.radians(PERIOD.get(d['piece'], 360))) < 1e-9
def zoned(d, cases, m, rng, spoiled):
    """The cases of two and of n zones from docs/checks.js."""
    n = d['n']; Z = np.array(d['zones']); V0 = np.asarray(PIECE[d['piece']]); E, h = planes(V0); W, H = planes(d['outline'])
    if spoiled: cases = cases[1:]
    pairs, sets = ({tuple(c) for c, _ in cases if len(c) == k} for k in (2, n))
    if any(not pairs & set(itertools.combinations(c, 2)) and c not in sets for c in itertools.combinations_with_replacement(range(len(Z)), n)): return False
    def overlap(X): # X: boards, pieces, (x, y, angle). Added up over the pairs
        Rm = turn(X[..., 2]); V = np.einsum('mpij,kj->mpki', Rm, V0)+X[:, :, None, :2]; N = np.einsum('mpij,kj->mpki', Rm, E); o = 0.
        for i, j in itertools.combinations(range(X.shape[1]), 2):
            g = [(np.einsum('mei,mki->mek', N[:, a], V[:, b]-X[:, a, None, :2]).min(-1)-h).max(-1) for a, b in ((i, j), (j, i))]; o = o+np.maximum(0, -np.maximum(*g))
        return o, (H-(V@W.T).max(2)).min((1, 2))
    for c, X in cases:
        q = Z[c]; lo, hi = q[:, ::2], q[:, 1::2]; X = np.array(X); o, room = overlap(X[None])
        if (X < lo-2e-5).any() or (X > hi+2e-5).any() or room[0] < -1e-5 or len(c) == 2 and o[0] < 1e-4: return False
        near = rng.random((m, 1, 1)) < .5; Y = np.clip(np.where(near, X+.05*rng.random((m, 1, 1))**3*rng.normal(size=(m, len(c), 3)), lo+(hi-lo)*rng.random((m, len(c), 3))), lo, hi); p, room = overlap(Y)
        if (p[room > -1e-9] < o[0]-1e-5).any(): return False
    return True
def main(m, spoiled=False):
    rng = np.random.default_rng(1); ok = True; passed = []; path = f'{ROOT}/docs/angles.js'; angles = json.loads(open(path, encoding='utf-8').read().split('=', 1)[1].rstrip().rstrip(';')) if os.path.exists(path) else {}; cases = json.loads(open(f'{ROOT}/docs/checks.js', encoding='utf-8').read().split('=', 1)[1].rstrip().rstrip(';'))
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
        th = np.concatenate([rng.uniform(0, 2*math.pi, m), rng.integers(0, 48, m)*math.pi/24+rng.choice([0, 1e-3, -1e-3], m)]); Rm = turn(th)
        V = np.einsum('mij,kj->mki', Rm, allv); lo, hi = V.min(1), V.max(1); O = np.asarray(d['outline']); a, b = O.min(0)-lo, O.max(0)-hi
        u = rng.uniform(-.15, 1.15, (len(th), 2)).clip(0, 1); t = a+(b-a)*u; good = fits(d, s, base, Rm, t); cov = covered(base, X, Rm[good], t[good], 1e-9)
        wt = (cov*W).sum(1); low = wt.min() if good.any() else float('nan'); part, note = 1., ''
        if 'zones' in d:
            part = d['low']/need; per = {'octagon': math.pi/4, 'hexagon': math.pi/3}[d['piece']]; light = wt < 1-1e-12; held = np.zeros(light.sum(), bool); tl, al = t[good][light], th[good][light]
            for x0, x1, y0, y1, t0, t1 in d['zones']:
                held |= (tl[:, 0] >= x0-1e-9) & (tl[:, 0] <= x1+1e-9) & (tl[:, 1] >= y0-1e-9) & (tl[:, 1] <= y1+1e-9) & ((al-t0+1e-9) % per <= t1-t0+2e-9)
            note = f', {light.sum()} below 1, all in zones' if held.all() else f', {(~held).sum()} below 1 OUTSIDE the zones'; low = low if held.all() else -1.
        good_row = len(P) == d['n'] and side < 1e-9 and fit > -1e-9 and sep > -1e-9 and low >= part-1e-12 and W.sum() < 1+(d['n']-1)*part
        boards, bad = board(dict(d, zones=[]) if spoiled else d, base, X[:(len(X)+3)//4] if spoiled and 'zones' not in d else X, rng, max(300, m//40)); drawn = strip(d, base, X, W, part, angles[r], spoiled) if r in angles else False; good_row &= not bad and drawn
        told = zoned(d, cases['zones'][r]['cases'], m//40, rng, spoiled) if r in cases['zones'] else tree(d, cases['cells'][r], m//40, rng, spoiled) if r in cases['cells'] else None if 'zones' not in d else False; good_row &= told is not False
        passed += [(bad == 0, drawn, bool(told))]; ok &= bool(good_row); note += f' | {boards} boards, {bad} without a shared point | strip '+('ok' if drawn else 'WRONG' if r in angles else 'MISSING')+('' if told is None else ' | cases '+('ok' if told else 'WRONG'))
        print(f"{r:10} sides {side:.0e} fit {fit:+.1e} gap {sep:+.1e} | total weight {W.sum():.6f} < {1+(d['n']-1)*part:.4g} | {good.sum():7d} placements, least weight {low:.6f}{note} | {'ok' if good_row else 'FAIL'}")
    if spoiled: ok = not any(any(p) for p in passed); print('every spoiled row was caught' if ok else 'a spoiled row was not caught'); return 0 if ok else 1
    print('all ok' if ok else 'FAILED'); return 0 if ok else 1
if __name__ == '__main__': n = [int(a) for a in sys.argv[1:] if a.isdigit()]; sys.exit(main(n[0] if n else 20000, '--spoiled' in sys.argv))
