"""A few seconds of checks before the long build: the settings, the imports and the lists agree with each other.
python3 tools/check_files.py   (Python 3.11 or later, standard library only)"""
import json, os, re, sys, tomllib
from placements import ROOT, ROWS
bad = []; need = lambda ok, text: None if ok else bad.append(text)
read = lambda p: open(f'{ROOT}/{p}', encoding='utf-8').read()
lake, man = tomllib.loads(read('lakefile.toml')), json.loads(read('lake-manifest.json'))
libs = {x['name'] for x in lake['lean_lib']}; name = lake['name']
need(man['name'] in ({name} if re.fullmatch(r'\w+', name) else {f'«{name}»'}), f"lake-manifest.json names the package {man['name']}; Lake expects «{name}»")
mathlib = [p for p in man['packages'] if p['name'] == 'mathlib'][0]['inputRev']
need(mathlib == lake['require'][0]['rev'] and read('lean-toolchain').strip().endswith(mathlib), 'lakefile.toml, lake-manifest.json and lean-toolchain name different versions')
seen, todo = set(), ['Optima', 'Theory']
while todo:
    m = todo.pop()
    if m in seen: continue
    seen.add(m); p = m.replace('.', '/')+'.lean'
    if not os.path.exists(f'{ROOT}/{p}'): bad.append(f'{p} is imported but missing'); continue
    need(m.split('.')[0] in libs, f"{m} is in a folder that lakefile.toml does not list as a lean_lib")
    text = read(p); need(not re.search(r'\b(sorry|native_decide)\b', re.sub(r'--.*', '', re.sub(r'/-.*?-/', '', text, flags=re.S))), f'{p} uses sorry or native_decide')
    todo += [x for x in re.findall(r'^import (\S+)', text, re.M) if x.split('.')[0] not in ('Mathlib', 'Lean', 'Init', 'Std', 'Batteries')]
files = {os.path.relpath(os.path.join(d, f), ROOT)[:-5].replace('/', '.') for l in libs for d, _, fs in os.walk(f'{ROOT}/{l}') for f in fs if f.endswith('.lean')} | {l for l in libs if os.path.exists(f'{ROOT}/{l}.lean')}
need(files == seen, f'never imported: {sorted(files-seen)[:5]}')
opt = read('Optima.lean'); claims = set(re.findall(r'^theorem (?!def_)(\w+) : IsLeast', opt, re.M)); general = {'Theory.'+x for x in re.findall(r'^theorem (?!def_)(\w+)', read('Theory.lean'), re.M)}; axioms = set(re.findall(r'print axioms (?:Optima\.)?(\w+)', opt)) or claims
kernel = set(re.findall(r'[\w.]+', re.search(r'theorem: \[(.*?)\]', read('.github/workflows/lean.yml'), re.S)[1]))
csv = {l.split(',')[0] for l in read('data/theorems.csv').splitlines()[1:]}
for what, s in (('axiom checks in Optima.lean', axioms), ('second-kernel list in lean.yml', kernel), ('data/theorems.csv', csv), ('pictures', set(ROWS))):
    if what.startswith('second'): need(general <= s, f'not in lean.yml: {sorted(general-s)}'); s = s-general
    need(s == claims, f'{what} and the theorems differ: {sorted(s ^ claims)}')
for p in ('README.md', 'README.ko.md', 'docs/index.html'): # links to a line of a Lean file; tools/pages.py sets them
    t = read(p); links = [(a, b, c) for a, b, c in re.findall(r'\[`(\w+)`\]\((Optima|Theory)\.lean#L(\d+)\)', t)]+[(c, a, b) for a, b, c in re.findall(r'(Optima|Theory)\.lean#L(\d+)"><code>(\w+)<', t)]
    need(links and all(read(f'{f}.lean').splitlines()[int(n)-1].startswith(f'theorem {x} ') for x, f, n in links), f'{p} links to a wrong line of a Lean file; run python3 tools/pages.py')
print('\n'.join(bad) or f'{len(seen)} Lean files, {len(claims)} theorems: ok'); sys.exit(bool(bad))
