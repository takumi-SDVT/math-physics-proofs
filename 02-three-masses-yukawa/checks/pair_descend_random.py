"""Run pair_descend.descend on every line of examples_two_maxima.txt (output of minima.cpp: random configurations with two maxima of V).
Usage: python3 pair_descend_random.py PART PARTS [SECONDS_PER_EXAMPLE]"""
import re,sys
argv=sys.argv; part,parts=int(argv[1]),int(argv[2]); sec=float(argv[3]) if len(argv)>3 else 12
import numpy as np
sys.argv=['x','0','0','1','0']
import pair_descend as p
for i,line in enumerate(open('examples_two_maxima.txt')):
    if i%parts!=part: continue
    f=[float(v) for v in re.findall(r'-?\d+\.?\d*(?:e[-+]?\d+)?',line)]
    la,mu,cx,cy=f[:4]; m=f[4:7]; pts=np.array(f[8:12]).reshape(2,2)*mu
    P=np.array([[0,0],[1,0],[cx,cy]])*mu
    z,e,q=p.descend(p.start(P,10**la,pts[0],pts[1]),.02,sec)
    print('example %2d: log10 alpha %.3f -> %.5f (alpha=%.6g) eq %.0e ineq %.0e  r1,r2,r3 (mu=1): %s'%(i,la,z[8]/np.log(10),np.exp(z[8]),e,q,np.round(np.exp(z[:3]),2)),flush=True)
