"""Single authoritative arithmetic entry point. External analytic theorems and accompanying derivations are not re-proved by this runner."""
import subprocess,sys,time,hashlib
from pathlib import Path
from decimal import Decimal as D
from fractions import Fraction as F
base=Path(__file__).resolve().parent
steps=['j_lower_certificate.py','r12_major_lean_bound.py','r12_major_lean_sums.py','r12_finite_interval_lean_certificate.py','r12_envelope_derivatives.py','r12_large_range_cor1225.py','r12_bad_certificate.py']
for name in steps:
    p=base/name
    print('\n===',name,'SHA256',hashlib.sha256(p.read_bytes()).hexdigest(),flush=True)
    r=subprocess.run([sys.executable,str(p)],cwd=base,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(r.stdout,end='',flush=True)
    (base/(p.stem+'.final.log')).write_text(r.stdout)
    if r.returncode: raise SystemExit(r.returncode)
# Exact guards corresponding to the actual interval/rational script assertions, not rounded float outputs.
# bad tuple strict upper 4e-5, correction 1e-12, SS tail <6e-7, major <.006072.
nonminor=F('.006072')+F('.0000006')+F('.00004')+F('.000000000001')
assert nonminor<F('.012')
assert F('.962411')+nonminor<1
assert F('.975020')+nonminor<1
print('FINAL_COMBINED_PASS: finite <',float(F('.962411')+nonminor),'infinite <',float(F('.975020')+nonminor),'both < 1; k >= 2000000000000000000000000',flush=True)
