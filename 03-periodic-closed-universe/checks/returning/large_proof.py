"""Computer-assisted proof (ball arithmetic, Arb via python-flint) that the families P and R of returning_small.md continue to large amplitude.
Scaled unknowns x=d*X, so that d=0 (linear problem) is included.  Polynomial system, E_f=(exp(d f.X)-1)/d for six linear forms f:
 X'=V, V_i'=-d S V_i -2(E_i-E_j-E_k)-4E_{3+i}, E_f'=(f.V)(1+d E_f), S=V_1+V_2+V_3.
Duals: derivatives with respect to p1,p2 (two initial parameters) and d.  Each Taylor step: a-priori enclosure by Picard iteration, order-N remainder
in Lagrange form on that enclosure.  Krawczyk test for unknown (p1,p2,h) on a box, for all d in an interval at once (linear predictor in d)."""
import sys,time
import numpy as np
from flint import arb,ctx
ctx.prec=80
N=10
FORMS=[(2,-2,-2),(-2,2,-2),(-2,-2,2),(-2,0,0),(0,-2,0),(0,0,-2)]
Z=arb(0)
def ball(m,r): return arb(m,r)
def hull(a,b): return a.union(b)
def phi(y,k):  # k=0: sum y^n/(n+1)!  ; k=1: sum y^n (n+1)/(n+2)!   (entire; rigorous tail for |y|<=8)
    s=Z;t=arb(1)
    M=60
    for n in range(M):
        # t=y^n/n!
        s+= t/(n+1) if k==0 else t/(n+2)
        t=t*y/(n+1)
    b=abs(y).upper();q=arb(1)
    for n in range(1,M+1):q=q*b/n
    return s+arb(0,1)*(2*q.upper()*arb(3))   # tail <= sum_{n>=M}|y|^n/n! <= 2|y|^M/M!  for |y|<=M/2
# state: list of 12 comps (V0..2,E0..5 and X0..2) each a list [value,dp1,dp2,dd]
nD=3
def series(u,d,order):
    """Taylor coefficients c[k][comp][j], j=0 value, j=1..3 duals; comps: X 0-2, V 3-5, E 6-11."""
    c=[[ [u[a][j]] for j in range(nD+1)] for a in range(12)]
    one=[arb(1),Z,Z,Z];dd=[d,Z,Z,arb(1)]
    S=[[] for _ in range(4)];L=[[[] for _ in range(4)] for _ in range(6)];DE=[[[] for _ in range(4)] for _ in range(6)];DV=[[[] for _ in range(4)] for _ in range(3)]
    def conv(A,B,k,j):
        dot=arb_dot
        if j==0: return dot(A[0],B[0],k)
        return dot(A[0],B[j],k)+dot(A[j],B[0],k)
    for k in range(order):
        for j in range(4):
            S[j].append(c[3][j][k]+c[4][j][k]+c[5][j][k])
            for f in range(6):
                F=FORMS[f];L[f][j].append(sum((F[i]*c[3+i][j][k] for i in range(3) if F[i]),Z))
                DE[f][j].append(d*c[6+f][j][k]+(c[6+f][0][k] if j==3 else 0)+(1 if (k==0 and j==0) else 0))   # 1+dE
            for i in range(3):
                DV[i][j].append(d*c[3+i][j][k]+(c[3+i][0][k] if j==3 else 0))      # dV
        g=arb(1)/(k+1)
        for j in range(4):
            for i in range(3):
                a,b=(i+1)%3,(i+2)%3
                r=-conv(S,DV[i],k,j)-2*(c[6+i][j][k]-c[6+a][j][k]-c[6+b][j][k])-4*c[9+i][j][k]
                c[i][j].append(c[3+i][j][k]*g);c[3+i][j].append(r*g)
            for f in range(6): c[6+f][j].append(conv(L[f],DE[f],k,j)*g)
    return c
def arb_dot(a,b,k):
    s=Z
    for q in range(k+1): s+=a[q]*b[k-q]
    return s
def field(u,d): 
    c=series(u,d,1);return [[c[a][j][1] for j in range(4)] for a in range(12)]
def step(u,d,h):
    """h: arb >=0 (may be an interval); returns enclosure at time h, valid for all times in h"""
    H=hull(Z,h.upper() if isinstance(h,arb) else arb(h));H=hull(Z,arb(h.upper()))
    f=field(u,d);W=[[u[a][j]+H*f[a][j] for j in range(4)] for a in range(12)]
    ok=False
    for it in range(40):
        W=[[w+arb(0,1)*(arb(w.rad()).upper()*arb(.1)+arb(1e-11)+arb(.02)*H.upper()*abs(w).upper()) for w in r] for r in W]
        f=field(W,d);W2=[[u[a][j]+H*f[a][j] for j in range(4)] for a in range(12)]
        if all(W[a][j].contains(W2[a][j]) for a in range(12) for j in range(4)): ok=True;W=W2;break
        W=W2
    if not ok: raise ArithmeticError('no a-priori enclosure')
    c=series(u,d,N-1);R=series(W,d,N);out=[]
    for a in range(12):
        r=[]
        for j in range(4):
            s=R[a][j][N]
            for k in range(N-1,-1,-1): s=s*h+c[a][j][k]
            r.append(s)
        out.append(r)
    return out
def start(name,p1,p2,d,t1=0,t2=0):
    """the dual j=3 is the total derivative along (p1,p2,d)=(t1,t2,1)*delta"""
    t1=arb(t1);t2=arb(t2)
    o=arb(1);h_=o/2;w=arb(8).sqrt()
    if name=='P':  X=[[p1+h_,o,Z,t1],[p1-h_,o,Z,t1],[p2,Z,o,t2]];V=[[Z]*4 for _ in range(3)]
    if name=='R':  X=[[p1+1,o,Z,t1],[p1-h_,o,Z,t1],[p1-h_,o,Z,t1]];V=[[Z]*4,[w*p2,Z,w,w*t2],[-w*p2,Z,-w,-w*t2]]
    E=[]
    for F in FORMS:
        z=[sum((F[i]*X[i][j] for i in range(3)),Z) for j in range(4)];y=d*z[0];ex=y.exp()
        E.append([z[0]*phi(y,0),ex*z[1],ex*z[2],z[0]*z[0]*phi(y,1)+ex*z[3]])
    return X+V+E
def shoot(name,p1,p2,h,d,nst,t1=0,t2=0,box=None):
    """returns G (3), DG/D(p1,p2,h), DG/D(delta).  box=(c1,c2,dc,eta1,eta2,delta): centre and ranges; then the values are intersected
    after every step with the mean value form  centre trajectory + duals*ranges."""
    u=start(name,p1,p2,d,t1,t2);hm=arb(h.lower());dt=hm/nst
    if box: c=start(name,box[0],box[1],box[2],t1,t2);rg=(None,)+box[3:]
    def tight(u,c):
        for a in range(12):
            m=c[a][0]+sum((u[a][j]*rg[j] for j in (1,2,3)),Z);u[a][0]=u[a][0].intersection(m)
    if box: tight(u,c)
    for _ in range(nst-1):
        u=step(u,d,dt)
        if box: c=step(c,box[2],dt);tight(u,c)
    u=step(u,d,h-dt*(nst-1))
    f=field(u,d)
    if name=='P': comb=[(1,0,-1,1),(1,3,1,4),(1,5,0,5)]  # x1-x2, v1+v2, v3
    if name=='R': comb=[(1,0,-1,1),(1,5,0,5),(1,3,1,4)]
    g=lambda q,j,T:T[q[1]][j]*q[0]+T[q[3]][j]*q[2]
    return [g(q,0,u) for q in comb],[[g(q,1,u),g(q,2,u),g(q,0,f)] for q in comb],[g(q,3,u) for q in comb]
def cons(name,p1,p2,d):
    """C(0)=phi'^2 as an enclosure"""
    u=start(name,p1,p2,d);x=[u[i][0]*d for i in range(3)];v=[u[3+i][0]*d for i in range(3)]
    A=[(sum((F[i]*x[i] for i in range(3)),Z)).exp() for F in FORMS];R=-2*(A[0]+A[1]+A[2])+4*(A[3]+A[4]+A[5]);s=v[0]+v[1]+v[2]
    return (R+s*s-v[0]*v[0]-v[1]*v[1]-v[2]*v[2])/2-2
fl=lambda a:float(a.mid())
def newton(name,z,d,nst,it=6):
    for _ in range(it):
        G,J,Gd=shoot(name,arb(z[0]),arb(z[1]),arb(z[2]),arb(d),nst);Jm=np.array([[fl(e) for e in r] for r in J]);dz=np.linalg.solve(Jm,[fl(e) for e in G]);z=z-dz
        if np.abs(dz).max()<1e-13:break
    G,J,Gd=shoot(name,arb(z[0]),arb(z[1]),arb(z[2]),arb(d),nst);Jm=np.array([[fl(e) for e in r] for r in J])
    return z,Jm,-np.linalg.solve(Jm,[fl(e) for e in Gd]),G
def prove(name,z,dl,dr,nst):
    """Krawczyk for all d in [dl,dr]; returns (radius of uniqueness box, enclosure radius, zm, zp)"""
    dm=(dl+dr)/2;w=(dr-dl)/2;z,Jm,zp,G0=newton(name,z,dm,nst);Am=np.linalg.inv(Jm);dI=arb(dm,w*1.0000001)
    for rad in (None,):
        r=np.array([1e-9]*3)+4*w*w+ .5*w*0
        for trial in range(7):
            eta=[arb(0,float(q)) for q in r];zb=[arb(z[i])+arb(zp[i])*arb(0,w*1.0000001)+eta[i] for i in range(3)]
            dl_=arb(0,w*1.0000001);G,J,Gd=shoot(name,*zb,dI,nst,zp[0],zp[1],(arb(z[0]),arb(z[1]),arb(dm),eta[0],eta[1],dl_))
            Hd=[J[i][2]*arb(zp[2])+Gd[i] for i in range(3)]
            H0=[G0[i]+Hd[i]*arb(0,w*1.0000001) for i in range(3)]
            K=[];M=[]
            for i in range(3):
                s=-sum((arb(Am[i][k])*H0[k] for k in range(3)),Z)
                for q in range(3): s+=((1 if i==q else 0)-sum((arb(Am[i][k])*J[k][q] for k in range(3)),Z))*eta[q]
                K.append(s)
            kr=np.array([float(abs(e).upper()) for e in K])
            if (kr<r).all(): return r,kr,z,zp,cons(name,zb[0],zb[1],dI)
            r=np.maximum(r,1.5*kr)
            if r.max()>.5: return None
    return None
