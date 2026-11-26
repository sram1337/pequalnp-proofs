#!/usr/bin/env python3
"""Generate the kernel-checkable >=7 theorem from the six-slot CNF and text LRAT."""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
if len(sys.argv) != 4:
    sys.exit('usage: kernel24122.py six.cnf six-ascii.lrat Lower7.lean')
cnf, proof, out = map(Path, sys.argv[1:])
with TemporaryDirectory() as tmp:
    generic = Path(tmp) / 'cert.lean'
    # Only the packed evidence and checker applications are reused; the generic
    # full-truth-table theorem/target are replaced with our promise-specific ones.
    subprocess.run([sys.executable, here / 'genrow.py', cnf, proof, generic,
                    'Cert', '5', '6', '1', 'false', '--not', '--seg', '10000'], check=True)
    source = generic.read_text(encoding='utf-8')
    cert = source[source.index('def c_Kw_0'):source.rindex('/-- Every circuit')]
base = (here / 'TwoLit24122.lean').read_text(encoding='utf-8').split('end TwoLit24122')[0]
out.write_text(base + '\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
               'def F := formula 6 266833\n\n' + cert + '''theorem lower_seven (C : Circuit) (hc : FanInTwo C) (h : ∀ i j, C.eval (input i j) = label 266833 i j) : 7 ≤ C.size := lower_of_unsat unsat C hc h
#print axioms lower_seven
end TwoLit24122
''', encoding='utf-8', newline='\n')
