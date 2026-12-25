"""Read the exact packings and the weighted points out of the Lean files.

Every number is an integer combination of 1, sqrt(2), sqrt(3), ... stored in the certificate
that Lean checks. This script only evaluates them in floating point, for the pictures and for
an elementary sanity check. It is not part of the proof.
Four proofs also store zones: a piece that covers less than `need` has its centre and angle in one of them, and still covers `low`.
A theorem whose proof does not store its packing has a file data/placements/<id>.json instead:
each piece starts as in its Lean definition, is flipped (x, y) -> (x, -y) if `flip`, turned `angle` degrees
counterclockwise about 0, then moved by (x, y).
"""
import ast, glob, json, math, os, re
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S = math.sqrt
r2, r3, r5 = S(2), S(3), S(5)
# id: (piece, container, n, exact value as text, value)
ROWS = {
 'octinl4':  ('octagon', 'ell', 4, '(6+5√2)/4', (6+5*r2)/4),
 'octinl5':  ('octagon', 'ell', 5, '(5+4√2)/3', (5+4*r2)/3),
 'octinl6':  ('octagon', 'ell', 6, '2+4√2/3', 2+4*r2/3),
 'octinl7':  ('octagon', 'ell', 7, '2+3√2/2', 2+3*r2/2),
 'octindom3':('octagon', 'dom', 3, '(3+√2+(2+√2)√(2−√2))/2', (3+r2+(2+r2)*S(2-r2))/2),
 'octindom4':('octagon', 'dom', 4, '(10+7√2)/5', (10+7*r2)/5),
 'octindom5':('octagon', 'dom', 5, '(13+9√2)/6', (13+9*r2)/6),
 'octindom6':('octagon', 'dom', 6, '(16+11√2)/7', (16+11*r2)/7),
 'octintan5':('octagon', 'tan', 5, '(9+6√2)/2', (9+6*r2)/2),
 'octinoct3':('octagon', 'oct', 3, '5−2√2', 5-2*r2),
 'hexindom3':('hexagon', 'dom', 3, '6−2√3', 6-2*r3),
 'hexindom4':('hexagon', 'dom', 4, '22−11√3', 22-11*r3),
 'hexindom6':('hexagon', 'dom', 6, '(315−42√3)/71', (315-42*r3)/71),
 'hexinl5':  ('hexagon', 'ell', 5, '3√3/2', 3*r3/2),
 'penindom4':('pentagon', 'dom', 4, '(−1220−236√5+(723+363√5)√(10−2√5))/796', (-1220-236*r5+(723+363*r5)*S(10-2*r5))/796),
 'penindom5':('pentagon', 'dom', 5, '(−105−√5+(54+32√5)√(10−2√5))/76', (-105-r5+(54+32*r5)*S(10-2*r5))/76),
 'domintan4':('domino', 'tan', 4, '2+2√2', 2+2*r2),
 'domintri5':('domino', 'tri', 5, '2+2√3', 2+2*r3),
 'linsqu3':  ('tromino', 'squ', 3, '(3+3√2)/2', (3+3*r2)/2),
 'hexinsqu3':('hexagon', 'squ', 3, '(54−9√3)/11', (54-9*r3)/11),
 'hexinsqu4':('hexagon', 'squ', 4, '(7√2−√6)/2', (7*r2-S(6))/2),
 'hexinsqu5':('hexagon', 'squ', 5, '(21−7√3)/2', (21-7*r3)/2),
 'hexinhex5':('hexagon', 'hex', 5, '8/3', 8/3),
 'hexinoct4':('hexagon', 'oct', 4, '(22−√2−8√3+√6)√(2−√2)/4', (22-r2-8*r3+S(6))*S(2-r2)/4),
 'octinhex4':('octagon', 'hex', 4, '(33+24√2−16√3−12√6)/3', (33+24*r2-16*r3-12*S(6))/3),
 'octintri4':('octagon', 'tri', 4, '(−6−3√2+11√3+7√6)/3', (-6-3*r2+11*r3+7*S(6))/3),
 'penintan4':('pentagon', 'tan', 4, '(−11+3√5+(3+3√5)√(10−2√5))/4', (-11+3*r5+(3+3*r5)*S(10-2*r5))/4),
}
def regular(m, turn=0.):
    R = 1/(2*math.sin(math.pi/m))
    return [(R*math.cos(2*math.pi*k/m+turn), R*math.sin(2*math.pi*k/m+turn)) for k in range(m)]
_u = lambda u, v: ((u-v)/r2, (u+v)/r2)
PIECE = {
 'octagon': regular(8, math.pi/8), 'hexagon': regular(6), 'pentagon': regular(5, math.pi/2),
 'domino': [(-1, -.5), (1, -.5), (1, .5), (-1, .5)],
 'tromino': [_u(*p) for p in [(-.5, -.5), (1.5, -.5), (1.5, .5), (.5, .5), (.5, 1.5), (-.5, 1.5)]],
}
PIECE['square'] = [(-.5, -.5), (.5, -.5), (.5, .5), (-.5, .5)]; PIECE['tan'] = [(0, 0), (1, 0), (0, 1)]; PIECE['tri'] = [(0, 0), (1, 0), (.5, r3/2)]
LEAN = dict(PIECE, tromino=[(-1, -1), (1, -1), (1, 0), (0, 0), (0, 1), (-1, 1)]) # `ell 1`, before it is moved
JSON = {}
def add(d):
    JSON[d['row']] = d; ROWS[d['row']] = (d['piece'], d['container'], d['n'], d['tex'], d['s'])
for _f in sorted(glob.glob(f'{ROOT}/data/placements/*.json')): add(json.load(open(_f, encoding='utf-8')))
def moved(V, p): # keeps the corners counterclockwise, starting from the same corner
    if p.get('flip'): V = [(a, -b) for a, b in [V[0], *V[:0:-1]]]
    t = math.radians(p['angle']); c, s = math.cos(t), math.sin(t); return [(p['x']+c*a-s*b, p['y']+s*a+c*b) for a, b in V]
def container(kind, s):
    return {'ell': [(-s, -s), (s, -s), (s, 0), (0, 0), (0, s), (-s, s)], 'dom': [(0, 0), (2*s, 0), (2*s, s), (0, s)],
            'tan': [(0, 0), (s, 0), (0, s)], 'tri': [(0, 0), (s, 0), (s/2, s*r3/2)], 'squ': [(0, 0), (s, 0), (s, s), (0, s)],
            'oct': [(x*s, y*s) for x, y in regular(8, math.pi/8)], 'hex': [(x*s, y*s) for x, y in regular(6)],
            'pen': [(x*s, y*s) for x, y in regular(5, math.pi/2)], 'cir': [(s*math.cos(k*math.pi/90), s*math.sin(k*math.pi/90)) for k in range(180)]}[kind]
def _files(row):
    for d, p in (('Pack2', 'D_'), ('PackAudit', 'C_')):
        f = [x for x in (f'{ROOT}/{d}/{p}{row}_0.lean', f'{ROOT}/{d}/{p}{row}.lean') if os.path.exists(x)]
        if f: return f
    raise FileNotFoundError(row)
def _value(field, x):
    if field in ('Q2T3', 'QP2', 'QP3'): return _value(field[:-1], x[0])+_value(field[:-1], x[1])*S(int(field[-1]))
    if isinstance(x[0], tuple):
        b, w = {'QP': (r5, S(10-2*r5)), 'Q23': (r2, r3)}.get(field, (r2, S(2-r2)))
        return x[0][0]+x[0][1]*b+(x[1][0]+x[1][1]*b)*w
    return x[0]+x[1]*field
def load(row):
    if row in JSON:
        d = JSON[row]; pts = [tuple(p) for p in d.get('points', [])]
        return dict(row=row, n=d['n'], piece=d['piece'], box=d['container'], s=d['s'], need=d.get('need', 1), outline=container(d['container'], d['s']),
                    pieces=[moved(LEAN[d['piece']], p) for p in d['pieces']], points=pts)
    text = next(t for t in (open(f, encoding='utf-8').read() for f in _files(row)) if 'def poses' in t)
    kinds = dict(re.findall(r'def (p2?) : Prob (Q2T3|Q2T|QP2|QP3|QP|Q23|Q2|Q3)\b', text)) # p holds the points, p2 the packing if it is separate
    number = lambda k: {'Q2': r2, 'Q3': r3}.get(k, k) if k else S(int(re.search(r'\bd := (\d+)', text)[1]))
    field, laid = number(kinds.get('p') or kinds.get('p2')), number(kinds.get('p2') or kinds.get('p'))
    L = int(re.search(r'\bL := (\d+)', text)[1])
    need = int(re.search(r'need := (\d+)', text)[1])
    D = int(re.search(r'theorem place : place\w+ p2? (\d+) poses', text)[1])
    poses = ast.literal_eval(re.search(r'def poses[^=]*:= (\[.*\])', text)[1].replace('⟨', '(').replace('⟩', ')'))
    sites = ast.literal_eval(re.search(r'\bsites := (\[.*\])', text)[1])
    piece, box, n, _, s = ROWS[row]
    out = []
    for C, Sn, R, x, y in poses:
        c, sn, x, y = (_value(laid, C)/_value(laid, R), _value(laid, Sn)/_value(laid, R), _value(laid, x)/D, _value(laid, y)/D)
        out.append([(x+c*a-sn*b, y+sn*a+c*b) for a, b in PIECE[piece]])
    pts = [(_value(field, q[0])/L, _value(field, q[1])/L, w) for q, w in sites]
    d = dict(row=row, n=n, piece=piece, box=box, s=s, need=need, outline=container(box, s), pieces=out, points=pts)
    c = re.search(r'def cv : CV := ⟨at! "\d+ ([^"]*)", bx! "\d+ ([^"]*)", (\d+), (\d+), \d+⟩', open(_files(row)[0], encoding='utf-8').read())
    if c: # points in units of 2^-41, zones in units of 2^-40, with the centre of the container at 0
        ox, oy = {'squ': (s/2, s/2), 'tri': (s/2, s*r3/6)}.get(box, (0., 0.)); a, b = ([int(x) for x in g.split()] for g in c.groups()[:2]); u = 2.**-40
        d.update(need=int(c[3]), low=int(c[4]), points=[(a[i]*u/2+ox, a[i+1]*u/2+oy, a[i+2]) for i in range(0, len(a), 3)],
                 zones=[tuple(v*u+(ox, ox, oy, oy, 0., 0.)[j] for j, v in enumerate(b[i:i+6])) for i in range(0, len(b), 6)]) # x0 x1 y0 y1, then the angle from t0 to t1
    return d
