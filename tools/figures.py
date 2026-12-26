"""Draw the packings from the coordinates in the Lean files. Writes docs/figures/*.svg and docs/data.js.
python3 tools/figures.py   (standard library only)"""
import json, os
from placements import ROOT, ROWS, PIECE, load
INK = {'octagon': '#2f6fde', 'hexagon': '#f0a81c', 'pentagon': '#e0527a', 'domino': '#1f9d74', 'tromino': '#8a5be0', 'square': '#1f9d74', 'tan': '#8a5be0', 'tri': '#e0527a'}
THEME = {'light': dict(tray='#dfe6f1', edge='#22304a', text='#22304a', soft='#5b6880', pin='#ffffff', seam='#ffffff'),
         'dark': dict(tray='#24314a', edge='#aebcd6', text='#eef2fa', soft='#a9b5cb', pin='#ffffff', seam='#131b2b')}
LABEL = {'octagon': 'octagons', 'hexagon': 'hexagons', 'pentagon': 'pentagons', 'domino': 'dominoes', 'tromino': 'L-trominoes', 'square': 'squares', 'tan': 'right triangles', 'tri': 'triangles'}
BOX = {'ell': 'L', 'dom': '2:1 rectangle', 'tan': 'right isosceles triangle', 'tri': 'equilateral triangle', 'squ': 'square', 'oct': 'octagon', 'hex': 'hexagon', 'pen': 'pentagon', 'cir': 'circle'}
f = lambda x: f'{x:.2f}'.rstrip('0').rstrip('.')
def tray(d, t, k, x0, y0, pins=True):
    ys = [p[1] for p in d['outline']]; xs = [p[0] for p in d['outline']]; top, left = max(ys), min(xs)
    P = lambda p: f'{f(x0+(p[0]-left)*k)},{f(y0+(top-p[1])*k)}'
    o = [f'<polygon points="{" ".join(map(P, d["outline"]))}" fill="{t["tray"]}"/>']
    for q in d['pieces']: o.append(f'<polygon points="{" ".join(map(P, q))}" fill="{INK[d["piece"]]}" stroke="{t["seam"]}" stroke-width="1.6" stroke-linejoin="round"/>')
    o.append(f'<polygon points="{" ".join(map(P, d["outline"]))}" fill="none" stroke="{t["edge"]}" stroke-width="2.4" stroke-linejoin="round"/>')
    if pins:
        m = max([p[2] for p in d['points']], default=1); few = min(1, (45/max(1, len(d['points'])))**.5) # many pins are drawn smaller
        for x, y, w in d['points']:
            a, b = P((x, y)).split(','); o.append(f'<circle cx="{a}" cy="{b}" r="{f(few*(1.5+2.7*(w/m)**.5))}" fill="{t["pin"]}" stroke="#131b2b" stroke-width="{f(1.5*few)}"/>')
    return ''.join(o), (max(xs)-left)*k, (top-min(ys))*k
def gallery(name, t):
    rows = [['octindom3', 'octindom4', 'octindom5', 'octindom6'], ['hexindom3', 'hexindom4', 'hexindom6', 'penindom4', 'penindom5'],
            ['octinl4', 'octinl5', 'octinl6', 'octinl7', 'hexinl5'], ['hexinsqu3', 'hexinsqu4', 'hexinsqu5', 'linsqu3', 'hexinoct4'],
            ['hexinhex5', 'octinhex4', 'octinoct3', 'octintri4'], ['octintan5', 'penintan4', 'domintan4', 'domintri5']]
    W, k, y, o = 1200, 27, 26, []
    for r in rows:
        D = [load(x) for x in r]; w = [(max(p[0] for p in d['outline'])-min(p[0] for p in d['outline']))*k for d in D]
        h = [(max(p[1] for p in d['outline'])-min(p[1] for p in d['outline']))*k for d in D]
        sp = (W-40-sum(w))/(len(r)-1); x = 20; H = max(h)
        for d, a, b in zip(D, w, h):
            o.append(tray(d, t, k, x, y+H-b)[0])
            o.append(f'<text x="{f(x)}" y="{f(y+H+23)}" font-size="15.5" font-weight="600" fill="{t["text"]}">{d["n"]} {LABEL[d["piece"]]}</text><text x="{f(x)}" y="{f(y+H+42)}" font-size="14" fill="{t["soft"]}">s ≈ {d["s"]:.5f}</text>')
            x += a+sp
        y += H+76
    alt = 'Twenty-seven smallest containers with their packings, drawn at one scale, and the weighted points used in the proofs.'
    return f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {f(y-20)}" role="img" aria-label="{alt}" font-family="Avenir Next, Segoe UI, Helvetica, Arial, sans-serif">{"".join(o)}</svg>'
STEPS = {'': ('1  Assume', 'cannot exist', '2  Enlarge', '3  Count', '{n} pieces need {n} pins,', 'but there are {m}.'), '-ko': ('1  가정', '있을 수 없는 배치', '2  키우기', '3  세기', '조각 {n}개에는 점 {n}개가 필요하다.', '점은 {m}개뿐이다.')}
def clip(A, B): # the common part of two convex polygons
    for p, q in zip(B, B[1:]+B[:1]):
        e = lambda r: (q[1]-p[1])*(r[0]-p[0])-(q[0]-p[0])*(r[1]-p[1]); o = []
        for a, b in zip(A, A[1:]+A[:1]):
            u, v = e(a), e(b); o += [a] if u <= 0 else []
            if u*v < 0: o.append((a[0]+(b[0]-a[0])*u/(u-v), a[1]+(b[1]-a[1])*u/(u-v)))
        A = o
        if len(A) < 3: return []
    return A
def steps(t, lang, row='octindom4', small=.91):
    """The three steps of the proof as one still picture, for a problem in a rectangle where every piece needs one pin."""
    d = load(row); s, k, gap, top, words = d['s'], 33.5, 22, 34, STEPS[lang]; W = 2*s*k; o, Q = [], []
    for V in d['pieces']: # shrink the packing, then move each piece back inside
        cx, cy = sum(p[0] for p in V)/len(V), sum(p[1] for p in V)/len(V); hw, hh = max(p[0] for p in V)-cx, max(p[1] for p in V)-cy
        x, y = min(max(cx*small, hw), 2*s*small-hw), min(max(cy*small, hh), s*small-hh); Q.append((x, y, [(p[0]-cx, p[1]-cy) for p in V]))
    for j, g in enumerate((small, 1, 1)):
        x0, y0, m = 8+j*(W+gap), top+s*k, g/small; P = lambda q: ' '.join(f'{f(x0+a*k)},{f(y0-b*k)}' for a, b in q); wall = lambda z: P([(0, 0), (2*s*z, 0), (2*s*z, s*z), (0, s*z)])
        big = [[(m*(x+a), m*(y+b)) for a, b in V] for x, y, V in Q]; copy = [[(m*x+a, m*y+b) for a, b in V] for x, y, V in Q]; label = (words[0], words[2], words[3])[j]
        o.append(f'<text x="{f(x0)}" y="21" font-size="19" font-weight="700" fill="{t["text"]}">{label}</text>'+(f'<text x="{f(x0+W)}" y="21" font-size="16" text-anchor="end" fill="{t["soft"]}">{words[1]}</text>' if j == 0 else ''))
        if j == 0: o.append(f'<polygon points="{wall(1)}" fill="none" stroke="{t["soft"]}" stroke-width="1.6" stroke-dasharray="6 5"/>')
        o.append(f'<polygon points="{wall(g)}" fill="{t["tray"]}"/>'); o += [f'<polygon points="{P(V)}" fill="{INK[d["piece"]]}" fill-opacity=".78" stroke="{t["seam"]}" stroke-width="1.6"/>' for V in big]
        o.append(f'<polygon points="{wall(g)}" fill="none" stroke="{t["edge"]}" stroke-width="3" stroke-linejoin="round"/>')
        o += [f'<polygon points="{P(c)}" fill="url(#h)" stroke="#d63048" stroke-width=".8"/>' for i, a in enumerate(big) for b in big[i+1:] for c in [clip(a, b)] if c]
        if j: o += [f'<polygon points="{P(V)}" fill="none" stroke="#fff" stroke-width="1.5" stroke-dasharray="5 3"/>' for V in copy]
        if j == 2:
            for x, y, _ in d['points']:
                hits = sum(all((q[1]-p[1])*(x-p[0])-(q[0]-p[0])*(y-p[1]) <= 1e-9 for p, q in zip(V, V[1:]+V[:1])) for V in copy)
                o.append(f'<circle cx="{f(x0+x*k)}" cy="{f(y0-y*k)}" r="{8 if hits > 1 else 6.5}" fill="{"#d63048" if hits > 1 else "#ffd84d"}" stroke="#131b2b" stroke-width="2.2"/>')
    x, y = 8+2*(W+gap), top+s*k; say = [w.format(n=d['n'], m=len(d['points'])) for w in words[4:]]
    o.append(f'<text x="{f(x)}" y="{f(y+25)}" font-size="16" fill="{t["text"]}">{say[0]}</text><text x="{f(x)}" y="{f(y+46)}" font-size="16" fill="{t["text"]}">{say[1]}</text>')
    alt = {'': f'Three pictures. A smaller container is assumed to hold {d["n"]} octagons, which overlap in the drawing. It is enlarged to size s, and an octagon of the right size fits inside each piece. Each of these needs a pin, and there are {len(d["points"])} pins.', '-ko': f'그림 셋. 더 작은 그릇에 팔각형 {d["n"]}개가 들어갔다고 하자. 그림에서는 겹친다. 그릇이 s가 될 때까지 키우면 조각마다 제 크기의 팔각형이 안에 들어간다. 그 하나하나에 점이 필요한데 점은 {len(d["points"])}개다.'}[lang]
    return f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {f(16+3*W+2*gap)} {f(y+56)}" role="img" aria-label="{alt}" font-family="Avenir Next, Segoe UI, Helvetica, Apple SD Gothic Neo, Malgun Gothic, Arial, sans-serif"><defs><pattern id="h" width="7" height="7" patternUnits="userSpaceOnUse" patternTransform="rotate(45)"><rect width="7" height="7" fill="#fff" fill-opacity=".85"/><rect width="3.2" height="7" fill="#d63048"/></pattern></defs>{"".join(o)}</svg>'
if __name__ == '__main__':
    os.makedirs(f'{ROOT}/docs/figures', exist_ok=True)
    for t in THEME: open(f'{ROOT}/docs/figures/gallery-{t}.svg', 'w').write(gallery(t, THEME[t]))
    for t in THEME:
        for g in STEPS: open(f'{ROOT}/docs/figures/steps{g}-{t}.svg', 'w', encoding='utf-8').write(steps(THEME[t], g))
    out = {}
    for r in ROWS:
        d = load(r); g = lambda q: [[round(a, 9), round(b, 9)] for a, b in q]
        out[r] = dict(n=d['n'], piece=d['piece'], box=d['box'], s=d['s'], need=d['need'], outline=g(d['outline']), pieces=[g(q) for q in d['pieces']], points=[[round(a, 9), round(b, 9), w] for a, b, w in d['points']])
        if 'zones' in d: out[r].update(low=d['low'], zones=[[round(v, 6) for v in z] for z in d['zones']])
        body, w, h = tray(d, THEME['light'], 60, 4, 4)
        open(f'{ROOT}/docs/figures/{r}.svg', 'w').write(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {f(w+8)} {f(h+8)}" role="img" aria-label="{d["n"]} {LABEL[d["piece"]]} in the smallest {BOX[d["box"]]}">{body}</svg>')
    out = {'rows': out, 'piece': {k: [[round(a, 9), round(b, 9)] for a, b in v] for k, v in PIECE.items() if k in {r[0] for r in ROWS.values()}}}
    open(f'{ROOT}/docs/data.js', 'w').write('window.PACK = '+json.dumps(out, separators=(',', ':'))+';\n')
