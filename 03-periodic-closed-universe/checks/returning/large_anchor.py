"""The first interval of each family contains d=0, and the zero of the linear problem lies inside the uniqueness box at d=0:
P (0,0,pi/(2 sqrt 8)), R (0,sqrt(3)/2,pi/(3 sqrt 8)).  Also: h>0 in every box, and the last end point is >= 77/100, 32/100.  usage: P|R files"""
import sys,json
from fractions import Fraction
from large_proof import *
name=sys.argv[1];R=sorted((json.loads(l) for f in sys.argv[2:] for l in open(f)),key=lambda q:q['dl']);q=R[0];w=arb(8).sqrt();pi=arb.pi()
assert q['dl']==0 and Fraction(R[-1]['dr'])>=(Fraction(77,100) if name=='P' else Fraction(32,100))
lin=[arb(0),arb(0),pi/(2*w)] if name=='P' else [arb(0),arb(3).sqrt()/2,pi/(3*w)];hw=arb(q['dr'])/2;ok=[]
for i in range(3):
    c=arb(q['z'][i])-arb(q['zp'][i])*hw;ok.append(bool(abs(lin[i]-c)<arb(q['r'][i])*arb(.999999)))
hmin=min((arb(p['z'][2])+arb(p['zp'][2])*arb(0,(p['dr']-p['dl'])/2*1.000001)+arb(0,p['r'][2]*1.000001)).lower() for p in R);assert hmin>0
print(name,'first interval [0,%.6g]'%q['dr'],'linear zero inside the box at d=0:',ok,' distance/radius',[float(abs(lin[i]-arb(q['z'][i])+arb(q['zp'][i])*hw).upper())/q['r'][i] for i in range(3)],' h >= %.5f'%float(hmin))
