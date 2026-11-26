"""Scan selected desk targets offline (id,rows,cols,mask,budget).

python orbit_scan.py orbit targets.csv 3 6 --one-shared
python orbit_scan.py orbit targets.csv 4 6 --seed-cost 4

One-shared scans every minimum-formula orbit that can precede the output gate.
For each representative prefix, the Rust solver tries all relabelings of the
inputs and builds a minimum-size formula with those wires as additional leaves.
Prefix intermediate wires can also be reused, so a hit can have more sharing.
A miss is not a general DAG lower bound. With --tight --one-shared it is
exhaustive on nonconstant targets: a row is mandatory when its 1 is above some
other row's 0 in one column (otherwise monotonicity on the read wires would
force the latter output true). The analogous test holds for each column. A
connected binary output cone with g gates and l distinct leaves has 2g input
references. Giving every wire except the output one outgoing reference leaves
g+1-l extras. At g <= l there is at most one repeated internal wire. Its
upstream cone is a formula, and cutting there makes the output a formula over
the inputs plus a shared leaf. Its minimum tree uses no more gates than the
upstream cone and is covered by one of the seed representatives. Missing wires,
constants, and unary gates can be simplified on a nonconstant monotone circuit.
Constant true at budget zero cannot be represented: individual inputs are not
always true on these grids and missing outputs read false.
"""
import argparse
import itertools
import csv
import os
from pathlib import Path
import subprocess
import sys

def goals(path, r, c):
    with Path(path).open(newline='', encoding='utf-8') as f:
        for v in csv.DictReader(f):
            R, C, mask, budget = (int(v[k]) for k in ('rows', 'cols', 'mask', 'budget'))
            if (R, C) == (r, c):
                yield v['id'], R, C, mask, budget


def tight(g):
    _,r,c,m,budget = g
    rows = [(m >> (c*i)) & ((1<<c)-1) for i in range(r)]
    cols = [sum(((x>>j)&1) << i for i,x in enumerate(rows)) for j in range(c)]
    mandatory = sum(any(x & ~y for y in side) for side in (rows, cols) for x in side)
    return budget <= mandatory


def independent_pairs(r, c):
    """Canonicalize a two-gate prefix by first-appearance labeling in each part."""
    opts = [(op, i, j) for i, j in itertools.combinations(range(r+c), 2)
            for op in ('|&' if i < r <= j else '|')]
    def key(a, b):
        labels = {}; counts = [0, r]; result = []
        for op, i, j in (a, b):
            for x in (i, j):
                if x not in labels:
                    side = int(x >= r); labels[x] = counts[side]; counts[side] += 1
            result.append(f'{op},{labels[i]},{labels[j]}')
        return ';'.join(result)
    def both(g):
        op, i, j = g
        return (g, (op, j, i))
    return sorted({min(key(x, y) for g, h in ((a,b), (b,a)) for x in both(g) for y in both(h))
                   for a, b in itertools.combinations(opts, 2)})


def scan(exe, data, r, c, seed_cost, one_shared, pairs):
    if not data:
        return
    budget = max(g[-1] for g in data)
    cap = min(budget-1, budget-1 if one_shared else seed_cost)
    cmd = [str(Path(exe).resolve()), str(r), str(c)]
    prefixes = ['none']
    if cap >= 1:
        gen = subprocess.run(cmd+[str(cap), 'none'], input='', text=True, capture_output=True,
                             check=True, env={**os.environ, 'SEEDGEN':'1'})
        prefixes += gen.stdout.splitlines()
    if pairs:
        prefixes += independent_pairs(r, c)
    prefixes = list(dict.fromkeys(prefixes))
    hits = set()
    for s in prefixes:
        k = 0 if s == 'none' else len(s.split(';'))
        remaining = [g for g in data if g[-1] >= k and g[0] not in hits]
        if not remaining:
            continue
        inp = ''.join(' '.join(map(str,g))+'\n' for g in remaining)
        result = subprocess.run(cmd+[str(max(g[-1] for g in remaining)-k), s], input=inp,
                                text=True, capture_output=True, check=True)
        for ln in result.stdout.splitlines():
            if ln.startswith('FOUND '):
                hits.add(ln.split()[1]); print(ln, flush=True)
    print(f'{r}x{c}: {len(data)} targets; {len(prefixes)} prefixes including no prefix; '
          f'{len(hits)} in range', file=sys.stderr, flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('exe'); p.add_argument('targets'); p.add_argument('r',type=int); p.add_argument('c',type=int)
    p.add_argument('--seed-cost',type=int,default=1); p.add_argument('--one-shared',action='store_true')
    p.add_argument('--independent-pairs',action='store_true')
    p.add_argument('--tight',action='store_true',help='only budgets no larger than the mandatory source count')
    a = p.parse_args()
    data = list(goals(a.targets,a.r,a.c))
    if a.tight:
        data = list(filter(tight, data))
    scan(a.exe, data, a.r, a.c, a.seed_cost, a.one_shared, a.independent_pairs)
