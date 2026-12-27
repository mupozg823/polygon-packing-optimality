"""Read the numbers for two sections of the web page: five pentagons in a square, and two hexagons at every height.
The pentagon data come from the exact checker in five-pentagons/, the heights for two hexagons from the statements in Theory.lean.
Writes docs/more.js and docs/figures/{five-pentagons,two-hexagons}*.svg.
python3 tools/pictures/more.py   (standard library only)"""
import json, os, re, sys
from fractions import Fraction
from itertools import combinations
from math import cos, pi, radians, sin, sqrt
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path[:0] = [f'{ROOT}/five-pentagons', f'{ROOT}/tools']
import field5, verify, centres
from figures import INK, THEME, f

real = lambda q: float(sum(Fraction(c)*field5.low**i for i, c in enumerate(field5.as_q(q).v))) # field5.low is within 1e-30 of the root
S, T, R, r = map(real, (verify.S, verify.T, verify.R, verify.r))
turn = lambda p: (p[1], -p[0]) # the page shows the proof's square after a quarter turn clockwise, with the middle pentagon upright

# ---------- the known packing: exact places, and where the pieces touch ----------
poses = [(real(x), real(y), 18*b) for x, y, b in verify.points]
body = lambda x, y, b: [(x+R*cos(radians(b+36+72*i)), y+R*sin(radians(b+36+72*i))) for i in range(5)]
Q = [body(*p) for p in poses]
def side(V, a): # the part of the outline furthest in the direction a: its distance, and its two ends along the line
    c, s = cos(radians(a)), sin(radians(a)); m = max(c*x+s*y for x, y in V); t = [c*y-s*x for x, y in V if c*x+s*y > m-1e-9]; return m, min(t), max(t)
def touch(i, j, a):
    m, u, v = side(Q[i], a); n, w, z = side(Q[j], a+180); lo, hi = max(u, -z), min(v, -w); assert abs(m+n) < 1e-9 and lo <= hi+1e-9
    c, s = cos(radians(a)), sin(radians(a)); return [turn((m*c-t*s, m*s+t*c)) for t in (lo, max(lo, hi))]+[turn((c, s))]
touching = [touch(0, k, a) for k, a in enumerate((54, 144, 216, 306), 1)] # verify.upper() checks that these four gaps are exactly zero
def wall(i, a):
    m, u, v = side(Q[i], a); assert abs(m-T) < 1e-9; c, s = cos(radians(a)), sin(radians(a)); return [turn((m*c-t*s, m*s+t*c)) for t in (u, v)]
walls = [wall(i, a) for i in range(1, 5) for a in range(0, 360, 90) if abs(side(Q[i], a)[0]-T) < 1e-9]; assert len(walls) == 8

# ---------- the places of the five centres: every choice of five cells, with what the checker needed for it ----------
cells = [(250, 1087, 0, 1087), (0, 250, 250, 1087)]
for _ in range(3): cells += [(-Y, -y, x, X) for x, X, y, Y in cells[-2:]]
cells.append((-250, 250, -250, 250))
cases, total = [], [0, 0]
for ids in combinations(range(9), 5):
    if 8 in ids and len({i//2 for i in ids}) == 5: cases.append([ids, -1, None]); continue
    st = [0, 0]; B = [cells[i] for i in ids]; centres.exclude(B, st); total = [total[0]+st[0], total[1]+st[1]]
    cases.append([ids, st[1], next(([ids[a], ids[b]] for a, b in combinations(range(5), 2) if not centres.possible(B[a], B[b])), None)])
assert total == [75484, 75374] and sum(c[1] < 0 for c in cases) == 16 and all((c[1] == 0) == (c[2] is not None) for c in cases)
cases.sort(key=lambda c: (c[1] < 0, c[1]))

# ---------- the corners: for each one the directions that settle it, as [angle, moves with the turn?] ----------
lines = [[[18*i, j] for i, j in o] for o in verify.options]
E = [[18*a, real(v)] for a, v in verify.E.items()]

# ---------- two hexagons: the heights as Theory.lean states them ----------
lean = open(f'{ROOT}/Theory.lean', encoding='utf-8').read()
def heights(name, formula):
    left, right = re.search(rf'^theorem {name} .*?: IsLeast {{L : ℝ \| Fits 2 hexagon \(Rows.rect L H\)}} \((.*?)\) ↔ (.*?) :=', lean, re.M | re.S).groups(); assert left == formula, left
    a, s, b, t, c = re.match(r'\((\S+) (≤|<) H ∧ H (≤|<) (.+?)\)(.*)$', right).groups(); assert (s, b) in (('≤', '≤'), ('≤', '<'))
    return {'from': a, 'to': t, 'closed': b == '≤', 'single': re.findall(r'∨ H = (\S+)', c)}
two = {'flat': heights('two_flat_hexagons', '5-H/√3'), 'high': heights('two_hexagons_on_corner', '√3*(5-H)')}
def number(t):
    assert re.fullmatch(r'[\d√*/+\-]+', t), t; return eval(re.sub(r'√(\d+)', r'sqrt(\1)', t), {'sqrt': sqrt})
for w in two.values(): w['at'] = [number(w['from']), number(w['to']), *map(number, w['single'])]

near = lambda x: round(x, 12)+0 # twelve decimals, so that every machine writes the same file
deep = lambda v: {k: deep(x) for k, x in v.items()} if isinstance(v, dict) else [deep(x) for x in v] if isinstance(v, (list, tuple)) else near(v) if isinstance(v, float) else v
five = {'S': S, 'T': T, 'R': R, 'r': r, 'E': E, 'lines': lines, 'pieces': [[turn(p) for p in V] for V in Q], 'middle': turn(poses[0][:2]), 'touch': touching, 'walls': walls,
        'cells': [[y/1000, Y/1000, -X/1000, -x/1000] for x, X, y, Y in cells], 'cases': cases, 'splits': total[1], 'leaves': total[0]}

# ---------- still pictures for the README ----------
def group(t, k, x0, y0): # draws in units of the pentagon side, origin in the middle
    P = lambda V: ' '.join(f'{f(x0+a*k)},{f(y0-b*k)}' for a, b in V)
    poly = lambda V, **a: f'<polygon points="{P(V)}" '+' '.join(f'{q.replace("_", "-")}="{v}"' for q, v in a.items())+'/>'
    line = lambda a, b, **s: f'<path d="M{P([a])}L{P([b])}" '+' '.join(f'{q.replace("_", "-")}="{v}"' for q, v in s.items())+'/>'
    return poly, line
square = lambda h: [(-h, -h), (h, -h), (h, h), (-h, h)]
def cut(V, n, c): # keep n·p <= c
    o = []
    for a, b in zip(V, V[1:]+V[:1]):
        u, v = n[0]*a[0]+n[1]*a[1]-c, n[0]*b[0]+n[1]*b[1]-c; o += [a] if u <= 0 else []
        if u*v < 0: o.append((a[0]+(b[0]-a[0])*u/(u-v), a[1]+(b[1]-a[1])*u/(u-v)))
    return o
h = lambda v: R*cos(radians(v % 72-36))
def bound(k, a, theta, s): # the piece in corner k is kept off by a line with normal a: then n·p < c for the middle centre p
    (l, p), (u, q) = next((x, y) for x, y in zip(E, E[1:]) if x[0] <= a <= y[0]); A = radians(a)
    D = (p*sin(radians(u-a))+q*sin(radians(a-l)))/sin(radians(u-l)); N = radians(a+90*k)
    return turn((cos(N), sin(N))), s/2*(cos(A)+sin(A))-D-h(a+90*k-theta)
def blocked(k, theta, s, half=.25): # the places of the middle centre that corner k rules out
    V = square(half)
    for i, j in lines[k]:
        n, c = bound(k, i+j*theta, theta, s); V = cut(V, (-n[0], -n[1]), -c) if V else V
    return V
WORDS = {'': ('1  It fits', '2  Where the centres are', '3  Nothing smaller', 'four corners rule out every centre'), '-ko': ('1  들어간다', '2  중심이 있을 곳', '3  더 작으면 안 된다', '네 구석이 모든 자리를 막는다')}
def picture(t, lang):
    k, W, gap, top = 78, S*78, 44, 40; o = []; words = WORDS[lang]; seam = dict(stroke=t['seam'], stroke_width=1.6, stroke_linejoin='round'); red = '#d63048'
    for j in range(3):
        x0 = 8+W/2+j*(W+gap); poly, line = group(t, k, x0, top+W/2)
        o.append(f'<text x="{f(x0-W/2)}" y="23" font-size="20" font-weight="700" fill="{t["text"]}">{words[j]}</text>')
        if j < 2:
            o.append(poly(square(T), fill=t['tray']))
        if j == 0:
            o += [poly(V, fill=INK['pentagon'], **seam) for V in five['pieces']]
            for a, b, n in touching: m = ((a[0]+b[0])/2, (a[1]+b[1])/2); o.append(line((m[0]-.75*n[1], m[1]+.75*n[0]), (m[0]+.75*n[1], m[1]-.75*n[0]), stroke=t['text'], stroke_width=1.8, stroke_dasharray='6 5'))
        if j == 1:
            for i, (x, X, y, Y) in enumerate(five['cells']): o.append(poly([(x, y), (X, y), (X, Y), (x, Y)], fill='#ffd84d' if i == 8 else INK['octagon'], fill_opacity=.9 if i == 8 else .3, stroke=t['tray'], stroke_width=2))
            for V in five['pieces']: c = [sum(p[i] for p in V)/5 for i in (0, 1)]; o.append(f'<circle cx="{f(x0+c[0]*k)}" cy="{f(top+W/2-c[1]*k)}" r="5" fill="{t["text"]}"/>')
        if j == 2:
            K = W/.5; big, _ = group(t, K, x0, top+W/2); o.append(big(square(.25), fill=t['tray']))
            for c in range(4): o.append(big(blocked(c, 0, .99*S), fill=INK['octagon'], fill_opacity=.42, stroke=t['edge'], stroke_width=1.4))
            o.append(big(square(.25), fill='none', stroke=t['edge'], stroke_width=2.6))
        else: o.append(poly(square(T), fill='none', stroke=t['edge'], stroke_width=3, stroke_linejoin='round'))
    w = 3*W+2*gap+16; return f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {f(w)} {f(top+W+10)}" role="img" aria-label="{" / ".join(words)}" font-family="Avenir Next, Segoe UI, Helvetica, Arial, sans-serif">{"".join(o)}</svg>\n'

def least(H, steps=1500): # two hexagons in height H: the least width, from the theorem on two pieces, by trying turns of one hexagon (rounded numbers)
    best = (9, 0)
    for i in range(steps+1):
        a = i*pi/6/steps; hw, hh = cos(a), (sqrt(3)*cos(a)+sin(a))/2 # half the width and half the height, turned by a from lying flat
        if 2*hh > H+1e-12: continue
        for q in (-1, 1, 3): # a side with outward normal q·30° + a must keep the centre of the rectangle out
            x, y = abs(cos(q*pi/6+a)), abs(sin(q*pi/6+a)); need = sqrt(3)/2-y*(H/2-hh); w = 2*hw if need <= 1e-12 else 2*hw+2*need/x if x > 1e-9 else 9
            best = min(best, (w, a))
    return best
if __name__ == '__main__':
    open(f'{ROOT}/docs/more.js', 'w', encoding='utf-8').write('// Made by tools/pictures/more.py from five-pentagons/ and Theory.lean. Do not edit.\nconst FIVE = '+json.dumps(deep(five), separators=(',', ':'))+';\nconst HEXTWO = '+json.dumps(deep(two), separators=(',', ':'), ensure_ascii=False)+';\n')
    for lang in WORDS:
        for name, t in THEME.items(): open(f'{ROOT}/docs/figures/five-pentagons{lang}-{name}.svg', 'w', encoding='utf-8').write(picture(t, lang))
    print('S', S, '| cases', len(cases), '| settled at once', sum(c[1] == 0 for c in cases), '| most splits', max(c[1] for c in cases), '|', two)
