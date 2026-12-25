"""usage: large_proof_run.py P|R dstart dend nsteps outfile ; or: large_proof_run.py check P|R dend files...   (floats are written with repr, exact)"""
import sys,json,time
from large_proof import *
w8=8**.5
def run(name,a,b,nst,out):
    t0=time.time();z=np.array([0,0,np.pi/2/w8]) if name=='P' else np.array([0,3**.5/2,np.pi/3/w8])
    zp=np.zeros(3);d=0.
    while True:   # floating point continuation to the start of the segment
        z,J,zp,G=newton(name,z,d,nst)
        if d>=a:break
        e=min(d+.04,a);z=z+zp*(e-d);d=e
    wd=.002;f=open(out,'w')
    while d<b:
        dr=min(d+2*wd,b)
        try:o=prove(name,z+zp*(dr-d)/2,d,dr,nst)
        except ArithmeticError:o=None
        if o is None or not (o[4]>0):
            wd/=2
            if wd<1e-6:print(name,'stuck at',d,o and o[4]);break
            continue
        r,kr,zm,zp,C=o
        f.write(json.dumps(dict(n=name,dl=d,dr=dr,z=[float(q) for q in zm],zp=[float(q) for q in zp],r=[float(q) for q in r],k=[float(q) for q in kr],Clow=float(C.lower())))+'\n');f.flush()
        z=zm+zp*(dr-d)/2;d=dr
        wd=min(wd*1.4,.006)
        if time.time()-t0>float(sys.argv[6]) : print(name,'time, reached',d);break
    print(name,a,b,'reached',d,'%.0fs'%(time.time()-t0))
def check(name,b,files):   # no gaps, min C; gluing: large_glue.py
    R=sorted((json.loads(l) for f in files for l in open(f)),key=lambda q:q['dl']);assert R[0]['dl']==0 and R[-1]['dr']==b
    for p,q in zip(R,R[1:]): assert p['dr']==q['dl'],(p['dr'],q['dl'])
    print(name,'boxes',len(R),'from 0 to',b,' no gaps; min of C=phi\'^2 >=',min(q['Clow'] for q in R))
if __name__=='__main__':
    if sys.argv[1]=='check': check(sys.argv[2],float(sys.argv[3]),sys.argv[4:])
    else: run(sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),sys.argv[5])
