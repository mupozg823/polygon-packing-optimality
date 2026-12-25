"""Draw the packings from the coordinates in the Lean files. Writes docs/figures/*.svg and docs/data.js.
python3 tools/figures.py   (standard library only)"""
import json, os
from placements import ROOT, ROWS, PIECE, load
INK = {'octagon': '#2f6fde', 'hexagon': '#f0a81c', 'pentagon': '#e0527a', 'domino': '#1f9d74', 'tromino': '#8a5be0'}
THEME = {'light': dict(tray='#dfe6f1', edge='#22304a', text='#22304a', soft='#5b6880', pin='#ffffff', seam='#ffffff'),
         'dark': dict(tray='#24314a', edge='#aebcd6', text='#eef2fa', soft='#a9b5cb', pin='#ffffff', seam='#131b2b')}
LABEL = {'octagon': 'octagons', 'hexagon': 'hexagons', 'pentagon': 'pentagons', 'domino': 'dominoes', 'tromino': 'L-trominoes'}
BOX = {'ell': 'L', 'dom': '2:1 rectangle', 'tan': 'right isosceles triangle', 'tri': 'equilateral triangle', 'squ': 'square', 'oct': 'octagon', 'hex': 'hexagon'}
f = lambda x: f'{x:.2f}'.rstrip('0').rstrip('.')
def tray(d, t, k, x0, y0, pins=True):
    ys = [p[1] for p in d['outline']]; xs = [p[0] for p in d['outline']]; top, left = max(ys), min(xs)
    P = lambda p: f'{f(x0+(p[0]-left)*k)},{f(y0+(top-p[1])*k)}'
    o = [f'<polygon points="{" ".join(map(P, d["outline"]))}" fill="{t["tray"]}"/>']
    for q in d['pieces']: o.append(f'<polygon points="{" ".join(map(P, q))}" fill="{INK[d["piece"]]}" stroke="{t["seam"]}" stroke-width="1.6" stroke-linejoin="round"/>')
    o.append(f'<polygon points="{" ".join(map(P, d["outline"]))}" fill="none" stroke="{t["edge"]}" stroke-width="2.4" stroke-linejoin="round"/>')
    if pins:
        m = max(p[2] for p in d['points']); few = min(1, (45/len(d['points']))**.5) # many pins are drawn smaller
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
            o.append(f'<text x="{f(x)}" y="{f(y+H+23)}" font-size="15.5" font-weight="600" fill="{t["text"]}">{d["n"]} {LABEL[d["piece"]]}</text><text x="{f(x)}" y="{f(y+H+42)}" font-size="14" fill="{t["soft"]}">s = {d["s"]:.5f}</text>')
            x += a+sp
        y += H+76
    alt = 'Twenty-seven smallest containers with their packings, drawn at one scale, and the weighted points used in the proofs.'
    return f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {f(y-20)}" role="img" aria-label="{alt}" font-family="Avenir Next, Segoe UI, Helvetica, Arial, sans-serif">{"".join(o)}</svg>'
if __name__ == '__main__':
    os.makedirs(f'{ROOT}/docs/figures', exist_ok=True)
    for t in THEME: open(f'{ROOT}/docs/figures/gallery-{t}.svg', 'w').write(gallery(t, THEME[t]))
    out = {}
    for r in ROWS:
        d = load(r); g = lambda q: [[round(a, 9), round(b, 9)] for a, b in q]
        out[r] = dict(n=d['n'], piece=d['piece'], box=d['box'], s=d['s'], need=d['need'], outline=g(d['outline']), pieces=[g(q) for q in d['pieces']], points=[[round(a, 9), round(b, 9), w] for a, b, w in d['points']])
        if 'zones' in d: out[r].update(low=d['low'], zones=[[round(v, 6) for v in z] for z in d['zones']])
        body, w, h = tray(d, THEME['light'], 60, 4, 4)
        open(f'{ROOT}/docs/figures/{r}.svg', 'w').write(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {f(w+8)} {f(h+8)}" role="img" aria-label="{d["n"]} {LABEL[d["piece"]]} in the smallest {BOX[d["box"]]}">{body}</svg>')
    out = {'rows': out, 'piece': {k: [[round(a, 9), round(b, 9)] for a, b in v] for k, v in PIECE.items() if k in {r[0] for r in ROWS.values()}}}
    open(f'{ROOT}/docs/data.js', 'w').write('window.PACK = '+json.dumps(out, separators=(',', ':'))+';\n')
