"""The long part of the build is a few hundred certificate files that do not depend on each other. Share them out.
python3 tools/shard.py names I N      the modules for machine I of N; the last HEAVY machines take the files that need over 6 GB each
python3 tools/shard.py stage I N DIR  copy what machine I built into DIR, laid out like .lake/build"""
import glob, os, re, shutil, sys
from placements import ROOT
HEAVY, BIG = 3, r'octintan5|octinl6' # measured on GitHub's machines, 25 December 2026
def pieces():
    imports = {}
    for d in ('PackAudit', 'Pack2', 'Pack3'):
        for f in glob.glob(f'{ROOT}/{d}/*.lean'):
            imports[f'{d}.{os.path.basename(f)[:-5]}'] = (re.findall(r'^import (\S+)', open(f, encoding='utf-8').read(), re.M), os.path.getsize(f))
    num = {m for m in imports if re.search(r'_[1-9]\d*$', m)}
    return sorted((m for m in num if not num & set(imports[m][0])), key=lambda m: (-imports[m][1], m)) # large files first, dealt like cards
if __name__ == '__main__':
    what, i, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); light = n-HEAVY; big = [m for m in pieces() if re.search(BIG, m)]
    mine = big[i-light::HEAVY] if i >= light else [m for m in pieces() if m not in big][i::light]
    if what == 'names': print(' '.join(mine))
    else:
        base = f'{ROOT}/.lake/build'; count = 0
        for m in mine:
            for p in glob.glob(f'{base}/**/{m.replace(".", "/")}.*', recursive=True):
                q = os.path.join(sys.argv[4], os.path.relpath(p, base)); os.makedirs(os.path.dirname(q), exist_ok=True); shutil.copy2(p, q); count += p.endswith('.olean')
        print(f'{count} of {len(mine)} modules staged'); sys.exit(count != len(mine))
