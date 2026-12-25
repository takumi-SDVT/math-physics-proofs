"""Gluing: at each common end point d the zero is enclosed in a tiny box, which must lie in the uniqueness boxes on both sides.  usage: P|R nst part parts files"""
import sys,json
from large_proof import *
name,nst,pt,pn=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
R=sorted((json.loads(l) for f in sys.argv[5:] for l in open(f)),key=lambda q:q['dl']);bad=0;n=0
for k in range(len(R)-1):
    if k%pn!=pt: continue
    p,q=R[k],R[k+1];assert p['dr']==q['dl'];d=p['dr'];wp=(arb(p['dr'])-arb(p['dl']))/2;wq=(arb(q['dr'])-arb(q['dl']))/2
    o=prove(name,np.array(q['z'])-np.array(q['zp'])*(q['dr']-q['dl'])/2,d-1e-7,d+1e-7,nst);assert o
    for i in range(3):
        X=arb(o[2][i])+arb(0,o[1][i]*1.000001)
        bad+=not (arb(p['z'][i])+arb(p['zp'][i])*wp+arb(0,p['r'][i]*.999999)).contains(X);bad+=not (arb(q['z'][i])-arb(q['zp'][i])*wq+arb(0,q['r'][i]*.999999)).contains(X)
    n+=1
print(name,'part',pt,'junctions',n,'failures',bad,'range',R[0]['dl'],R[-1]['dr'],'min C',min(z['Clow'] for z in R))
