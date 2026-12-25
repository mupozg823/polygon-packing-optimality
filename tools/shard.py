"""The long part of the build is about a thousand certificate files. Share them out; files that import each other stay together, and files that only gather many others are left to the last job.
python3 tools/shard.py names I N      the modules for machine I of N; the last HEAVY machines take the files that need over 6 GB each
python3 tools/shard.py stage I N DIR  copy what machine I built into DIR, laid out like .lake/build"""
import glob, os, re, shutil, sys
from placements import ROOT
GATHER = 8 # imports
HEAVY, BIG = 3, r'octintan5|octinl6' # measured on GitHub's machines, 25 December 2026
def pieces():
    imports = {}
    for d in ('PackAudit', 'Pack2', 'Pack3'):
        for f in glob.glob(f'{ROOT}/{d}/*.lean'):
            imports[f'{d}.{os.path.basename(f)[:-5]}'] = (re.findall(r'^import (\S+)', open(f, encoding='utf-8').read(), re.M), os.path.getsize(f))
    num = {m for m in imports if re.search(r'_[1-9]\d*b?$', m)}; num -= {m for m in num if len(num & set(imports[m][0])) > GATHER}
    # a file above a gathering file cannot be built early either
    while late := {m for m in num if any(re.search(r'_[1-9]\d*b?$', k) and k in imports and k not in num for k in imports[m][0])}: num -= late
    group = {m: {m} for m in num}
    for m in sorted(num):
        for k in num & set(imports[m][0]):
            if group[k] is not group[m]:
                group[m] |= group[k]
                for x in group[k]: group[x] = group[m]
    return sorted({min(g): sorted(g) for g in group.values()}.values(), key=lambda g: (-len(g), g))
def deal(light): # large groups first, each to the machine with the fewest files; a file takes about half a minute
    hand, big = [[] for _ in range(light)], []
    for g in pieces():
        if any(re.search(BIG, m) for m in g): big += g
        else: min(hand, key=len).extend(g)
    return hand+[big[i::HEAVY] for i in range(HEAVY)]
if __name__ == '__main__':
    what, i, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); mine = deal(n-HEAVY)[i]
    if what == 'names': print(' '.join(mine))
    else:
        base = f'{ROOT}/.lake/build'; count = 0
        for m in mine:
            for p in glob.glob(f'{base}/**/{m.replace(".", "/")}.*', recursive=True):
                q = os.path.join(sys.argv[4], os.path.relpath(p, base)); os.makedirs(os.path.dirname(q), exist_ok=True); shutil.copy2(p, q); count += p.endswith('.olean')
        print(f'{count} of {len(mine)} modules staged'); sys.exit(count != len(mine))
