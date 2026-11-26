"""Render one standalone Lean certificate from a desk target and an upper witness."""
import json
import re
import sys
from pathlib import Path


def render(t):
    r, c, mask, cap = (t[k] for k in ('rows', 'cols', 'mask', 'cap'))
    gates = t['gates']
    assert len(gates) == cap + 1
    assert all(op in ('and', 'or') and 0 <= a < r+c+i and 0 <= b < r+c+i
               for i, (op, a, b) in enumerate(gates))
    assert 0 <= t['output'] < r+c+len(gates)
    assert 0 < mask < (1 << (r*c))-1
    pos, neg = [], []
    for i in range(r):
        for j in range(c):
            (pos if (mask >> (i*c+j)) & 1 else neg).append((i, j))
    h = len(pos)*len(neg)
    samples = neg * len(pos) + [p for p in pos for _ in neg]
    inputs = [sum(1 << k for k, (i, j) in enumerate(samples) if w in (i, r+j))
              for w in range(r+c)]
    values = dict(ID=t['id'], WIDTH=2*h, HALF=h, MASK=mask, R=r, C=c, POS=pos, NEG=neg,
                  NEGCOUNT=len(neg), INPUTS='['+', '.join(map(hex, inputs))+']', CAP=cap,
                  UP=cap+1, GATES='['+', '.join(f'⟨.{op}, [{a}, {b}]⟩' for op, a, b in gates)+']',
                  OUTPUT=t['output'])
    text = Path(__file__).with_name('Family.lean.in').read_text(encoding='utf-8')
    return re.sub('@([A-Z]+)@', lambda m: str(values[m[1]]), text)


if __name__ == '__main__':
    targets = json.loads(Path(__file__).with_name('targets.json').read_text())
    for t in targets:
        file = Path(sys.argv[1], f"Exact{t['id']}.lean")
        file.write_text(render(t), encoding='utf-8', newline='\n')
        print(file.resolve())
