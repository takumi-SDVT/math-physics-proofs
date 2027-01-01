"""For odd N: the number X (second-order coefficient of omega^2 for which the short wave (k,j) continues, Section 6 of returning_spherical.md)
as a rational function R_N(K), K=k^2, on the conic j^2-(N^2-5)k^2=5, by rational interpolation, then proved by the degree bound:
n1=2(N+2), n2=2(2N+1): deg det <= 2(n2-1)+4+4n1; identity D*num-N*den has degree <= that + 2*deg_K(R), in the slope t twice this.
All rows are used at every point; ranks are recorded.  Output: R_N, W_2, sign of R_N-W_2 for K>=K0.  usage: resonance_N.py N ..."""
import sys,time
from collections import Counter
from multiprocessing import Pool
from flint import fmpq,fmpq_poly,fmpq_mat
import stage8_N as S
def point(N,a):
    w=N*N-5;t=fmpq(a,3)+3*N if a%2 else fmpq(-a,3)-3*N      # line through (N,1): j=N+t s,k=1+s
    s=(2*w-2*N*t)/(t*t-w);return t,N+t*s,1+s
def one(arg):
    N,a=arg;t,j,k=point(N,a);S.CERT.clear()
    try: X=S.run(j,k)
    except AssertionError as e: return t,j,k,str(e)
    return t,k*k,X,tuple(S.CERT)
def interp(P,d):
    M=fmpq_mat([[K**i for i in range(d+1)]+[-X*K**i for i in range(d+1)] for K,X in P[:2*d+1]]);r,rk=M.rref();n=2*d+2
    piv=[next(c for c in range(n) if r[i,c]!=0) for i in range(rk)]
    if rk<n-1: return None                       # lower degree possible: caller goes down
    fr=[c for c in range(n) if c not in piv][0];v=[fmpq(0)]*n;v[fr]=fmpq(1)
    for i,c in enumerate(piv): v[c]=-r[i,fr]
    return fmpq_poly(v[:d+1]),fmpq_poly(v[d+1:])
def main(N):
    t0=time.time();S.init(N);W=S.BG[3];n1=2*(N+2);n2=2*(2*N+1);base=2*(n2-1)+4+4*n1
    with Pool(4) as P:
        R=[];BAD=[];m=0;sol=None;d=3
        while sol is None:
            new=P.map(one,[(N,a) for a in range(m+1,m+81)],chunksize=4);R+=[x for x in new if not isinstance(x[3],str)];BAD+=[x for x in new if isinstance(x[3],str)];m+=80;pts=[(x[1],x[2]) for x in R]
            while 2*d+6<=len(pts):
                s=interp(pts,d)
                if s and all(s[0](K)==X*s[1](K) for K,X in pts[2*d+1:]): sol=s;break
                d+=1
        need=2*(base+2*d)+1
        while len(R)<need:
            new=P.map(one,[(N,a) for a in range(m+1,m+41)],chunksize=4);m+=40
            R+=[x for x in new if not isinstance(x[3],str)];BAD+=[x for x in new if isinstance(x[3],str)]
    p,q=sol;c=q.coeffs()[-1];p=p/c;q=q/c
    ok=all(p(x[1])==x[2]*q(x[1]) for x in R)
    print(f'N={N} deg_K R={d} points {len(R)} (bound {need-1}) distinct t {len({str(x[0]) for x in R})} identity holds at all: {ok}')
    print('  left out points (j,k):',[(str(x[1]),str(x[2]),x[3]) for x in BAD])
    print('  systems:',dict(Counter(c for x in R for c in x[3])),'expected ranks',n1,n2,n2-1)
    print('  W_2 =',W,float(int(W.p)/int(W.q)));print('  q (monic) =',q.factor() if hasattr(q,'factor') else q);print('  p =',p)
    lim=p[d]/q[d];print('  limit K->inf',lim,int(lim.p)/int(lim.q))
    return N,p,q,W
if __name__=='__main__':
    for a in sys.argv[1:]: r=main(int(a));sys.stdout.flush()
