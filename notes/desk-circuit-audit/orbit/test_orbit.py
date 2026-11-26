"""Offline checks: python test_orbit.py /path/to/compiled/orbit"""
import ast
import subprocess
import sys
from pathlib import Path


def formula_levels(r, c, depth):
    rows = [((1 << c)-1) << (i*c) for i in range(r)]
    cols = [sum(1 << (i*c+j) for i in range(r)) for j in range(c)]
    levels = [set(rows + cols)]; seen = set(levels[0])
    for k in range(1, depth+1):
        new = set()
        for i in range((k+1)//2):
            for x in levels[i]:
                for y in levels[k-1-i]:
                    new.update((x&y, x|y))
        levels.append(new - seen); seen.update(new)
    return levels


def run(r,c,depth,seed,targets):
    text = ''.join(f'm{m} {r} {c} {m} {b}\n' for m,b in targets.items())
    result = subprocess.run([str(Path(sys.argv[1]).resolve()),str(r),str(c),str(depth),seed],
                            input=text,text=True,capture_output=True,check=True)
    found = set()
    for ln in result.stdout.splitlines():
        tag, id_, R, C, M, B, O, gates = ln.split(' ',7)
        assert tag=='FOUND' and (int(R),int(C))==(r,c)
        m,b,out = map(int,(M,B,O)); assert b==targets[m] and id_==f'm{m}'
        gs = ast.literal_eval(gates); assert len(gs)<=b
        # Independent pointwise Boolean replay, not the searcher's mask arithmetic.
        for i in range(r):
            for j in range(c):
                w = [k==i for k in range(r)]+[k==j for k in range(c)]
                for op, a, h in gs:
                    assert op in ('|','&') and 0<=a<len(w) and 0<=h<len(w)
                    w.append((w[a] or w[h]) if op=='|' else (w[a] and w[h]))
                assert w[out]==bool(m & (1<<(i*c+j)))
        found.add(m)
    return found


if __name__=='__main__':
    levels = formula_levels(2,3,7)
    assert len(set.union(*levels))==64
    for d in range(len(levels)):
        wants = set.union(*levels[:d+1])
        assert run(2,3,d,'none',{x:d for x in range(64)})==wants
    print('2x3 orbit enumeration agrees with labeled AND/OR enumeration through each cost 0..7; all witness wires replayed.')
    # 3x4 mask 123 extended with two silent columns: rows 1011,0111,0000.
    m = 11+(7<<6)
    assert m not in set.union(*formula_levels(3,6,6))
    assert run(3,6,6,'none',{m:6})==set()
    assert run(3,6,5,'cc',{m:6})=={m}
    # Column relabeling that moves the reusable pair away from the stored prefix.
    shift = sum(((m>>(6*i+j))&1)<<(6*i+(j+3)%6) for i in range(3) for j in range(6))
    assert run(3,6,5,'cc',{shift:6})=={shift}
    print('3x6 synthetic control: a shared column union gives 6 gates where every tree needs >6; verified in two labelings.')
