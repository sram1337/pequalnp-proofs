#!/usr/bin/env python3
"""Dependency-free DIMACS replay of the exact-size synthesizer for L-meta-24122.

Usage: python3 exact24122.py [size [mask]] > exact.cnf (size >= 1).
For why refuting exactly 10 gates suffices for this mask see TwoLit24122.md.
"""
import sys
from itertools import combinations, combinations_with_replacement

size = int(sys.argv[1]) if len(sys.argv) > 1 else 10
mask = int(sys.argv[2]) if len(sys.argv) > 2 else 266833
if size < 1:
    sys.exit('expected a positive gate count')
clauses = []
ids = {}

def var(*key):
    return ids.setdefault(key, len(ids) + 1)

def add(*lits):
    clauses.append(lits)

def choose(xs):
    add(*xs)
    for a, b in combinations(xs, 2):
        add(-a, -b)

readers = [[] for _ in range(5 + size)]
for g in range(5, 5 + size):
    and_, or_, not_ = [var('op', g, t) for t in range(3)]
    choose([and_, or_, not_])
    L, R = [[var('source', g, side, i) for i in range(g)] for side in (0, 1)]
    for choices in (L, R):
        choose(choices)
        for i, s in enumerate(choices):
            readers[i].append(s)
    for i in range(g):
        add(-not_, -L[i], R[i]); add(-L[i], -R[i], not_)
        for j in range(i):
            add(-L[i], -R[j])
        if i >= 5:
            add(-not_, -L[i], -var('op', i, 2))
    if g > 5:
        # (maximum, minimum) source key never decreases.
        for i in range(g - 1):
            for j in range(i):
                add(-prevR[i], -R[j])
            for a in range(i + 1):
                for b in range(a):
                    add(-prevR[i], -R[i], -prevL[a], -L[b])
    prevL, prevR = L, R
    for k, (a, b) in enumerate(combinations_with_replacement(range(5), 2)):
        x, z = [var('arg', g, side, k) for side in (0, 1)]
        y = var('wire', g, k)
        for refs, val in ((L, x), (R, z)):
            for i, s in enumerate(refs):
                if i < 5:
                    add(-s, val if i in (a, b) else -val)
                else:
                    w = var('wire', i, k)
                    add(-s, -w, val); add(-s, w, -val)
        add(-and_, -x, -z, y); add(-and_, x, -y); add(-and_, z, -y)
        add(-or_, x, z, -y); add(-or_, -x, y); add(-or_, -z, y)
        add(-not_, x, y); add(-not_, -x, -y)
        if g == 4 + size:
            add(y if (mask >> (5 * a + b)) & 1 else -y)
for readers_of_gate in readers[5:-1]:
    add(*readers_of_gate)
print('p cnf', len(ids), len(clauses))
for clause in clauses:
    print(*clause, 0)
