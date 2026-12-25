"""What each proof costs on GitHub's machines: read the job logs of one complete run and write data/costs.csv.
python3 tools/costs.py DIR   DIR holds jobs.tsv (id, name, started, completed) and ID.log for every job, saved with `gh api`"""
import csv, datetime, glob, os, re, sys
from placements import ROOT
D = sys.argv[1]; T = [r['id'] for r in csv.DictReader(open(f'{ROOT}/data/theorems.csv', encoding='utf-8'))]
imports, size = {}, {}
for d in ('PackAudit', 'Pack2', 'Pack3'):
    for f in glob.glob(f'{ROOT}/{d}/*.lean'):
        m = f'{d}.{os.path.basename(f)[:-5]}'; imports[m] = re.findall(r'^import (\S+)', open(f, encoding='utf-8').read(), re.M); size[m] = os.path.getsize(f)
def needs(m, seen):
    if m in imports and m not in seen:
        seen.add(m)
        for k in imports[m]: needs(k, seen)
    return seen
root = {t: next(m for m in imports if re.fullmatch(rf'\w+\.[CD]_{t}', m)) for t in T}; own = {t: needs(root[t], set()) for t in T}
shared = {m for m in imports if sum(m in s for s in own.values()) > 1}
took, kernel = {}, {}
for j in open(f'{D}/jobs.tsv', encoding='utf-8').read().splitlines():
    i, name, a, b = j.split('\t'); log = re.sub(r'\x1b\[[0-9;]*m', '', open(f'{D}/{i}.log', encoding='utf-8', errors='replace').read())
    for m, x, u in re.findall(r'Built (\S+) \(([\d.]+)(ms|s)\)', log): took[m] = max(took.get(m, 0), float(x)/(1000 if u == 'ms' else 1))
    c = re.search(r'Checked (\d+) declarations with no errors', log)
    if c:
        st = [datetime.datetime.fromisoformat(x[:19]) for x in re.findall(r'^(\S+Z).*(?:Run tools/second_kernel|Checked \d+ declarations with no errors)', log, re.M)]
        kernel[name.split(', ')[1]] = (int(c[1]), round((st[-1]-st[0]).total_seconds()))
out = csv.writer(open(f'{ROOT}/data/costs.csv', 'w', encoding='utf-8', newline=''), lineterminator='\n')
out.writerow(['theorem', 'lean_files', 'source_kilobytes', 'lean_seconds', 'slowest_file_seconds', 'nanoda_declarations', 'nanoda_seconds'])
for t in T:
    mine = own[t]-shared; miss = [m for m in mine if m not in took]
    if miss: print(t, 'no time for', len(miss), miss[:3])
    out.writerow([t, len(mine), f'{sum(size[m] for m in mine)/1e3:.0f}', '' if miss else round(sum(took[m] for m in mine)), '' if miss else round(max(took[m] for m in mine)), *kernel.get(t, ('', ''))])
