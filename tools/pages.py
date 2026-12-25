"""Write data/theorems.csv, the tables in README.md and README.ko.md, and docs/index.html from one list.
python3 tools/pages.py   (standard library only)"""
import csv, re
from placements import ROOT, ROWS, load
V, A, G, E, I = 'Jonathan Viquerat', 'Aapo Lipponen', 'Serhiy Grabarchuk', 'Erich Friedman', 'Ignacio Vallejo'
FOUND = dict(octinl4=(V, 'June 2026'), octinl5=(V, 'June 2026'), octinl6=(V, 'June 2026'), octinl7=(V, 'June 2026'), octindom3=(A, 'July 2026'), octindom4=(A, 'July 2026'),
 octindom5=(V, 'May 2026'), octindom6=(V, 'May 2026'), octintan5=(V, 'May 2026'), octinoct3=(I, 'March 2026'), hexindom3=(V, 'April 2026'), hexindom4=(V, 'April 2026'),
 hexindom6=(V, 'April 2026'), hexinl5=(V, 'June 2026'), penindom4=(V, 'May 2026'), penindom5=(V, 'May 2026'), domintan4=(E, 'May 2026'), domintri5=(V, 'April 2026'), linsqu3=(G, 'July 2005'))
TEX = dict(octinl4=r'\frac{6+5\sqrt2}{4}', octinl5=r'\frac{5+4\sqrt2}{3}', octinl6=r'2+\frac{4\sqrt2}{3}', octinl7=r'2+\frac{3\sqrt2}{2}',
 octindom3=r'\frac{3+\sqrt2+(2+\sqrt2)\sqrt{2-\sqrt2}}{2}', octindom4=r'\frac{10+7\sqrt2}{5}', octindom5=r'\frac{13+9\sqrt2}{6}', octindom6=r'\frac{16+11\sqrt2}{7}',
 octintan5=r'\frac{9+6\sqrt2}{2}', octinoct3=r'5-2\sqrt2', hexindom3=r'6-2\sqrt3', hexindom4=r'22-11\sqrt3', hexindom6=r'\frac{315-42\sqrt3}{71}', hexinl5=r'\frac{3\sqrt3}{2}',
 penindom4=r'\frac{(723+363\sqrt5)\sqrt{10-2\sqrt5}-1220-236\sqrt5}{796}', penindom5=r'\frac{(54+32\sqrt5)\sqrt{10-2\sqrt5}-105-\sqrt5}{76}',
 domintan4=r'2+2\sqrt2', domintri5=r'2+2\sqrt3', linsqu3=r'\frac{3+3\sqrt2}{2}')
GROUPS = [('dom', 'In a 2:1 rectangle', 's is the short side.', ['octindom3', 'octindom4', 'octindom5', 'octindom6', 'hexindom3', 'hexindom4', 'hexindom6', 'penindom4', 'penindom5']),
 ('ell', 'In an L made of three squares', 's is the side of one square.', ['octinl4', 'octinl5', 'octinl6', 'octinl7', 'hexinl5']),
 ('', 'In triangles, a square and an octagon', 's is the side; for the right triangle, one of the two equal sides.', ['octintan5', 'domintan4', 'domintri5', 'linsqu3', 'octinoct3'])]
P = dict(octagon=('regular octagons', '정팔각형'), hexagon=('regular hexagons', '정육각형'), pentagon=('regular pentagons', '정오각형'), domino=('dominoes', '도미노'), tromino=('L-trominoes', 'L 트로미노'))
B = dict(dom=('2:1 rectangle', '2:1 직사각형'), ell=('L of three squares', '정사각형 셋으로 된 L'), tan=('right isosceles triangle', '직각이등변삼각형'), tri=('equilateral triangle', '정삼각형'), squ=('square', '정사각형'), oct=('regular octagon', '정팔각형'))
url = lambda r: 'https://erich-friedman.github.io/packing/'+re.sub(r'\d+$', '', r).replace('inl', 'inL')+'/'
src = lambda r: next(p for p in (f'Pack2/D_{r}.lean', f'PackAudit/C_{r}.lean') if __import__('os').path.exists(f'{ROOT}/{p}'))
ALL = [r for g in GROUPS for r in g[3]]
def mathml(t):
    """Just enough LaTeX: \\frac{}{}, \\sqrt2, \\sqrt{}, numbers, + - ( )."""
    def group(i):
        if t[i] != '{': return atom(t[i]), i+1
        d, j = 1, i+1
        while d: d += (t[j] == '{')-(t[j] == '}'); j += 1
        return mathml(t[i+1:j-1]), j
    atom = lambda c: f'<mn>{c}</mn>'
    o, i = '', 0
    while i < len(t):
        if t.startswith(r'\frac', i): a, i = group(i+5); b, i = group(i); o += f'<mfrac>{a}{b}</mfrac>'
        elif t.startswith(r'\sqrt', i): a, i = group(i+5); o += f'<msqrt>{a}</msqrt>'
        elif t[i].isdigit():
            j = i
            while j < len(t) and t[j].isdigit(): j += 1
            o += f'<mn>{t[i:j]}</mn>'; i = j
        else: o += f'<mo{" stretchy=\"false\"" if t[i] in "()" else ""}>{t[i].replace("-", "−")}</mo>'; i += 1
    return f'<mrow>{o}</mrow>'
def table(k):
    head = ('| Pieces | Container | Smallest size s, exactly | | Packing found by | Proof |', '| 조각 | 그릇 | 가장 작은 크기 s(정확한 값) | 소수 | 배치를 찾은 사람 | 증명 |')[k]
    o = [head, '|---|---|---|---|---|---|']
    for r in ALL:
        p, b, n, _, s = ROWS[r]; name = f'{n} {P[p][0]}' if k == 0 else f'{P[p][1]} {n}개'
        o.append(f'| [{name}]({url(r)}) | {B[b][k]} | ${TEX[r]}$ | {s:.6f} | {FOUND[r][0]}, {FOUND[r][1]} | [`{r}`]({src(r)}) |')
    return '\n'.join(o)
def put(path, tag, body):
    t = open(path, encoding='utf-8').read(); a, b = f'<!-- {tag} -->', f'<!-- /{tag} -->'
    i, j = t.index(a)+len(a), t.index(b); open(path, 'w', encoding='utf-8').write(t[:i]+'\n'+body+'\n'+t[j:])
if __name__ == '__main__':
    with open(f'{ROOT}/data/theorems.csv', 'w', newline='', encoding='utf-8') as f:
        w = csv.writer(f); w.writerow(['id', 'n', 'piece', 'container', 'minimum_latex', 'minimum_decimal', 'points_in_proof', 'lean_theorem', 'packing_found_by', 'found', 'listing'])
        for r in ALL:
            p, b, n, _, s = ROWS[r]; w.writerow([r, n, P[p][0], B[b][0], TEX[r], f'{s:.12f}', len(load(r)['points']), f'Optima.{r}', *FOUND[r], url(r)])
    put(f'{ROOT}/README.md', 'table', table(0)); put(f'{ROOT}/README.ko.md', 'table', table(1))
    o = []
    for _, title, note, rows in GROUPS:
        o.append(f'<h3>{title}</h3><p class="note">{note}</p><div class="shelf">')
        for r in rows:
            p, b, n, _, s = ROWS[r]
            o.append(f'<figure data-row="{r}"><svg></svg><figcaption><strong>{n} {P[p][0].replace("regular ", "")}</strong><math displaystyle="true">{mathml(TEX[r])}</math><span>s = {s:.6f}</span><span>Packing: <a href="{url(r)}">{FOUND[r][0]}, {FOUND[r][1][-4:]}</a></span></figcaption></figure>')
        o.append('</div>')
    put(f'{ROOT}/docs/index.html', 'gallery', '\n'.join(o))
