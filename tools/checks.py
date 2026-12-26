"""For the section "The cases Lean goes through" on the web page. Writes docs/checks.js.   python3 tools/checks.py [id ...]

cells: the small certificates exactly as Lean reads them (integers a+b√d and the text of each interval of angles). The page only evaluates them.
zones: for the theorems with zones, the pairs of zones and the sets of n zones that Lean closes, read from the `done` and `bad` lists.
  For each of these a search looks for the placement with the least overlap, so that the page can show who is in the way.
  That search is ordinary floating point and is for looking at. A row is searched again only if its zones or lists changed. Needs numpy and scipy."""
import ast, glob, hashlib, itertools, json, math, os, re, sys
import numpy as np
from placements import ROOT, ROWS, PIECE, load
OUT, SMALL = f'{ROOT}/docs/checks.js', 16000 # characters of a certificate that is still short enough to step through
PERIOD = {'octagon': 45, 'hexagon': 60, 'pentagon': 72, 'domino': 180, 'square': 90, 'tri': 120}
def text(row): # every Lean file of one theorem, in order
    f = [x for d, p in (('Pack2', 'D_'), ('PackAudit', 'C_')) for x in glob.glob(f'{ROOT}/{d}/{p}{row}*.lean') if re.fullmatch(rf'{p}{row}(_\w+)?\.lean', os.path.basename(x))]
    return '\n'.join(open(x, encoding='utf-8').read() for x in sorted(f, key=lambda x: [int(a) if a.isdigit() else a for a in re.split(r'(\d+)', x)]))
def shapes(): # the lists of edges and walls, as defined in Lean
    t = ''.join(open(f'{ROOT}/{f}', encoding='utf-8').read() for f in ('PackAudit/Shapes.lean', 'Pack2/Shapes2.lean')); o = {}
    for name, args, body in re.findall(r'^def (\w+)((?: \([qS] : \w+\))*) : List \(Z2 × Z2 × Z2\) :=(.*(?:\n  .*)*)', t, re.M):
        *lets, last = [x.strip() for x in re.split(r';|\n', re.sub(r'\bS\.([12])', lambda m: f'S[{int(m[1])-1}]', body)) if x.strip()]
        o[name] = (args.count(':'), [re.sub(r'^let (\w+) : Z2 := ', r'\1 = ', x) for x in lets], last)
    return o
SHAPE = shapes()
def field(t, name): # one field of `def p : Prob`
    v = re.search(rf'^  {name} := (.*)$', t, re.M)[1]; f, *a = re.findall(r'\([^)]*\)|\S+', v) if v[0].isalpha() else ('', )
    if f not in SHAPE: return v == 'true' if v in ('true', 'false') else ast.literal_eval(v)
    k, lets, last = SHAPE[f]; env = dict(zip('qS', map(ast.literal_eval, a))); assert k == len(a)
    for x in lets: exec(x, {}, env)
    return eval(last, {}, env)
def cells(row):
    t = text(row)
    if len(t) > SMALL or 'def p : Prob where' not in t or 'arc! "' not in t: return None
    return dict(d=field(t, 'd'), L=field(t, 'L'), need=field(t, 'need'), ell=field(t, 'ell'), edges=field(t, 'edges'), verts=field(t, 'verts'), walls=field(t, 'walls'), sites=field(t, 'sites'), arcs=re.findall(r'arc! "([^"]*)"', t))
def lists(row): # the cases, from the last theorem of the file
    t = open(f'{ROOT}/Pack2/D_{row}.lean', encoding='utf-8').read(); return [ast.literal_eval(re.search(rf'\({k} := (\[.*?\])\)(?= |\)|$)', t, re.M)[1]) for k in ('bad', 'done')]
def planes(V):
    V = np.asarray(V, float); E = np.roll(V, -1, 0)-V; n = np.stack([E[:, 1], -E[:, 0]], 1)/np.linalg.norm(E, axis=1)[:, None]; return n, (n*V).sum(1)
def rot(a): c, s = math.cos(a), math.sin(a); return np.array([[c, -s], [s, c]])
J = np.array([[0, -1.], [1, 0]])
class Search:
    def __init__(s, d):
        s.V = np.asarray(PIECE[d['piece']], float); s.N, s.h = planes(s.V); s.W, s.H = planes(d['outline']); s.zones = np.array(d['zones'])
    def axis(s, p, q): # the best line along a side of p that keeps q away
        m = ((q[:2]+s.V@rot(q[2]).T-p[:2])@(s.N@rot(p[2]).T).T).min(0)-s.h; k = int(m.argmax()); return m[k], k
    def gaps(s, X): # distance between two pieces, negative when they overlap
        return [max(s.axis(X[i], X[j])[0], s.axis(X[j], X[i])[0]) for i, j in itertools.combinations(range(len(X)), 2)]
    def step(s, X, Z, r):
        from scipy.optimize import linprog
        n = len(X); prs = list(itertools.combinations(range(n), 2)); A, b = [], []
        for i, x in enumerate(X): # stay in the container
            R = s.V@rot(x[2]).T; P = R@s.W.T; D = (R@J.T)@s.W.T
            for v in range(len(R)):
                for w in range(len(s.W)): a = np.zeros(3*n+len(prs)); a[3*i:3*i+3] = [*s.W[w], D[v, w]]; A.append(a); b.append(s.H[w]-s.W[w]@x[:2]-P[v, w])
        for e, (i, j) in enumerate(prs): # apart, or overlapping by the last variables
            (g, k), (g2, k2) = s.axis(X[i], X[j]), s.axis(X[j], X[i])
            if g2 > g: i, j, k = j, i, k2
            n_ = rot(X[i][2])@s.N[k]; R = s.V@rot(X[j][2]).T
            for v in R:
                u = X[j][:2]+v-X[i][:2]; a = np.zeros(3*n+len(prs)); a[3*i:3*i+3] = [*n_, -(J@n_)@u]; a[3*j:3*j+3] = [*-n_, -n_@(J@v)]; a[3*n+e] = -1; A.append(a); b.append(n_@u-s.h[k])
        lo, hi = Z[:, [0, 2, 4]]-X, Z[:, [1, 3, 5]]-X; bd = [(max(l, -r), min(h, r)) for l, h in zip(lo.ravel(), hi.ravel())]; bd = [(min(l, h), max(l, h)) for l, h in bd]
        q = linprog(np.r_[np.zeros(3*n), np.ones(len(prs))], np.array(A), np.array(b), bounds=bd+[(0, None)]*len(prs), method='highs')
        return X+q.x[:3*n].reshape(n, 3) if q.status == 0 else None
    def cost(s, X): return sum(max(0., -g) for g in s.gaps(X))+5*sum(max(0., (((x[:2]+s.V@rot(x[2]).T)@s.W.T)-s.H).max()) for x in X)
    def best(s, combo, tries, rng):
        Z = s.zones[list(combo)]; top = None
        for _ in range(tries):
            X = Z[:, [0, 2, 4]]+(Z[:, [1, 3, 5]]-Z[:, [0, 2, 4]])*rng.random((len(Z), 3)); c, r = s.cost(X), .2
            for _ in range(60):
                Y = s.step(X, Z, r); e = s.cost(Y) if Y is not None else 9e9
                if e < c-1e-10: X, c = Y, e; r = min(.3, 1.5*r)
                else: r *= .3
                if r < 1e-7: break
            if top is None or c < top[0]-1e-7: top = (c, X)
        return top
def zones(row, old):
    d = load(row); bad, done = lists(row); of = hashlib.sha256(json.dumps([d['zones'], d['s'], bad, done]).encode()).hexdigest()[:12]
    if old and old['of'] == of: return old
    s, rng, o = Search(d), np.random.default_rng(1), []
    for c in [*bad, *done]:
        k, X = s.best(c, 40 if len(c) == 2 else 24, rng); o.append([list(c), [[round(float(v), 6) for v in x] for x in X]]); print(row, c, f'{k:.6f}', flush=True)
    return dict(of=of, cases=o)
def read(): return json.loads(open(OUT, encoding='utf-8').read().split('=', 1)[1].rstrip().rstrip(';')) if os.path.exists(OUT) else dict(cells={}, zones={})
if __name__ == '__main__':
    for r in sys.argv[1:] or ROWS:
        new = dict(cells=cells(r), zones=zones(r, read()['zones'].get(r)) if 'zones' in load(r) else None); now = read()
        for k, v in new.items():
            now[k].pop(r, None)
            if v: now[k][r] = v; print(r, k)
            now[k] = {x: now[k][x] for x in ROWS if x in now[k]}
        open(OUT, 'w', encoding='utf-8').write('window.CHECKS = '+json.dumps(now, separators=(',', ':'))+';\n')
