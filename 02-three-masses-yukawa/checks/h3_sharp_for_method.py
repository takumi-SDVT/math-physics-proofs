# shows that kappa can have a strict local maximum (kappa'=0, kappa''<0) just above alpha=3175, already for two sources, if the second is roughly 1000 or more times farther (see the second block). First block: chords with a very small share, no failure.
import sys; sys.argv=['x']
import io,contextlib,mpmath as mp
with contextlib.redirect_stdout(io.StringIO()): import check_kappa as c
K=c.K
def test(al,x1,x2,lam1):
    k1,k2=K(mp.mpf(1),mp.mpf(al),mp.mpf(1)),K(mp.mpf(1),mp.mpf(al),mp.mpf(1))
    R1,R2=mp.mpf(x1)**2,mp.mpf(x2)**2
    w1,w2=lam1,1-lam1; k1.m=w1/-k1.ds(R1)[1]; k2.m=w2/-k2.ds(R2)[1]   # s=1 at v=V
    v=k1.ds(R1)[0]+k2.ds(R2)[0]; best=None
    for c0 in [mp.mpf(i)/20 for i in range(-400,401)]:
        # choose delta so that sum delta=0 only up to projective scaling: delta=(d,-d)
        break
    d=mp.mpf(1)*lam1*(1-lam1)
    return c.kap([k1,k2],[lam1,1-lam1],[d,-d],v)[1]
for al in (3000,3500,10000):
    print(al,[mp.nstr(test(al,14.425,x2,mp.mpf(10)**-p),5) for p in (2,4,6) for x2 in (5,14.4,40)])
print('--- kappa along the chord near a point with kappa\'=0; x1=14.425, far second source')
def two(al,x1,x2):
    k1,k2=K(mp.mpf(1),mp.mpf(al),mp.mpf(1)),K(mp.mpf(1),mp.mpf(al),mp.mpf(1))
    R1,R2=mp.mpf(x1)**2,mp.mpf(x2)**2
    def f(l1):
        k1.m=k2.m=mp.mpf(1); k1.m=l1/-k1.ds(R1)[1]; k2.m=(1-l1)/-k2.ds(R2)[1]
        D=[k1.ds(R1),k2.ds(R2)]; lam=[l1,1-l1]; de=[mp.mpf(1),mp.mpf(-1)]
        a=[1/d[2] for d in D]; P=sum(a[i]*lam[i]**2 for i in (0,1)); c0=sum(a[i]*lam[i]*de[i] for i in (0,1))/P
        z=[de[i]/lam[i]-c0 for i in (0,1)]; p=[a[i]*lam[i]**2/P for i in (0,1)]; V=sum(p[i]*z[i]**2 for i in (0,1)); e=[d[1]*d[3]/d[2]**2 for d in D]
        return 3*c0+sum(p[i]*e[i]*z[i]**3 for i in (0,1))/V, p[0]
    l=mp.findroot(lambda q:f(q)[0],(mp.mpf('.5'),mp.mpf('.7')),solver='anderson'); pp=f(l)[1]; v=k1.ds(R1)[0]+k2.ds(R2)[0]
    return l,pp,c.kap([k1,k2],[l,1-l],[mp.mpf(1),mp.mpf(-1)],v)[1]
for al in (3000,3300,3500,10000):
    for x2 in (30,300,3000,30000): print(al,x2,[mp.nstr(q,6) for q in two(al,14.425,x2)])
