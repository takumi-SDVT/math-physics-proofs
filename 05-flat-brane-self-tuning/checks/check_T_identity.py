# Theorem T1: identity (T*) for the gradient of F at data that are not solutions (mu=0), by finite differences. N = 2 scalars, flat field space.
# An edge is given by the data at its start (phi, p, u, log a) and its length; all of these, and mu, are varied independently.
# Exact solutions: for given phi and a at the vertices, lengths and mu, solve on every edge for p, u at the start and the
# constant in V_e so that the edge ends at the right phi, a with E = 0; then choose t_v and U with the right value and gradient.
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root
rng=np.random.default_rng(3); k=.7; N=2
class Fn:                                   # smooth function: constant + linear + quadratic + sine
    def __init__(s,amp=.3): s.c=0.; s.g=amp*rng.normal(size=N); h=amp*rng.normal(size=(N,N)); s.h=(h+h.T)/2; s.w=rng.normal(size=N); s.b=amp*rng.normal(); s.x0=np.zeros(N)
    def v(s,x): x=x-s.x0; return s.c+s.g@x+.5*x@s.h@x+s.b*np.sin(s.w@x)
    def d(s,x): x=x-s.x0; return s.g+s.h@x+s.b*np.cos(s.w@x)*s.w
    def fix(s,x0,val,grad): s.x0=x0; s.c=val; s.g=grad-s.b*s.w; return s    # value and gradient at x0
def edge(V,X,mu):                           # X=(phi,p,u,log a,l) at the start; returns the end data, E, J, A
    f=lambda y,z:np.r_[z[2:4],4*k*z[4]*z[2:4]+V.d(z[:2]),2*z[2:4]@z[2:4]+mu/k*np.exp(-2*z[5]),-k*z[4],np.exp(4*z[5]),np.exp(2*z[5])]
    z=solve_ivp(f,(0,X[6]),np.r_[X[:6],0,0],method='DOP853',rtol=1e-12,atol=1e-13).y[:,-1]
    E=.5*X[2:4]@X[2:4]-V.v(X[:2])-k*X[4]**2+mu/k*np.exp(-2*X[5]); return z,E
def run(name,edges,nv):                     # edges: list of (start vertex, end vertex); vertex 0 carries c; edge 0 starts there
    mu=.05*rng.choice([-1,1]); ph=[.3*rng.normal(size=N) for _ in range(nv)]; la=[0.]+[.1*rng.normal() for _ in range(nv-1)]
    Vs,Xs=[],[]
    for (v,w) in edges:
        V=Fn(); l=rng.uniform(.5,.8)
        def eq(z):
            V.c=z[3]; X=np.r_[ph[v],z[:3],la[v],l]; e,E=edge(V,X,mu); return np.r_[e[:2]-ph[w],e[5]-la[w],E]
        s=root(eq,np.zeros(4),tol=1e-13); assert abs(s.fun).max()<1e-10; V.c=s.x[3]; Vs.append(V); Xs.append(np.r_[ph[v],s.x[:3],la[v],l])
    def corners(x,mu):                      # for every vertex the list of (phi, p outward, u outward, log a); E, J, A
        c=[[] for _ in range(nv)]; Es,Js,A=[],[],0
        for i,(v,w) in enumerate(edges):
            X=x[7*i:7*i+7]; z,E=edge(Vs[i],X,mu); c[v].append((X[:2],X[2:4],X[4],X[5])); c[w].append((z[:2],-z[2:4],-z[4],z[5])); Es.append(E); Js.append(z[6]); A+=z[7]
        return c,np.array(Es),np.array(Js),A
    x0=np.concatenate(Xs); c,_,_,_=corners(x0,mu); cs=.4
    t=[Fn().fix(ph[v],sum(q[2] for q in c[v])/2,sum(q[1] for q in c[v])) for v in range(nv)]; fw=rng.normal(size=N); f=lambda x:1.2+.4*np.sin(fw@x)
    dfc=.4*np.cos(fw@ph[0])*fw              # U(phi,c)=t_0(phi)+(c-cs) f(phi)
    def FF(y):                              # y: all data except log a of edge 0 at vertex 0 (=0), then mu
        x=np.insert(y[:-1],5,0.); c,E,J,A=corners(x,y[-1]); R=2*(J@E); p0=c[0][0][0]
        for v in range(nv):
            ref=c[v][0][0]; a4=np.exp(4*c[v][0][3])
            if v: R+=a4*(sum(q[2] for q in c[v])-2*t[v].v(ref))
            R-=2*a4*sum(q[1]@(q[0]-ref) for q in c[v])
        C=cs+(sum(q[2] for q in c[0])/2-t[0].v(p0))/f(p0); return np.array([C+R/(2*f(p0)),A])
    # (T*): at data that are NOT a solution: g dF = -(F-C)dg + 2 sum a_v^4 X_v.dphi_v + sum (a_v^4-a_c^4)th_c + sum W_v d(a_v^4) - 2 sum D_c.d(a_v^4 p_c) + 2 sum E dJ
    def Q(y):                               # all quantities at mu=0, as one vector
        x=np.insert(y,5,0.); c,E,J,A=corners(x,0.); p0=c[0][0][0]
        C=cs+(sum(q[2] for q in c[0])/2-t[0].v(p0))/f(p0); g=2*f(p0); G=C; out=[]
        for v in range(nv):
            ref=c[v][0][0]; a4=np.exp(4*c[v][0][3]); P=sum(q[1] for q in c[v])
            W=sum(q[2] for q in c[v])-2*t[v].v(ref) if v else 0.
            X=P-t[v].d(ref)-(0 if v else (C-cs)*.4*np.cos(fw@p0)*fw)
            G+=(a4*W-2*a4*sum(q[1]@(q[0]-ref) for q in c[v]))/g; out.append((ref,a4,W,X,[(q[0],q[1],q[2],np.exp(4*q[3])) for q in c[v]]))
        return G+2*(J@E)/g,C,g,E,J,out
    eps=.1; y=np.delete(x0,5); y=y+eps*rng.normal(size=len(y)); q0=Q(y); F0,C0,g0,E0,J0,o0=q0; h=2e-4; err=0; mx=0
    viol=max([abs(E0).max()]+[max(abs(o[2]),abs(o[3]).max(),max(abs(z[0]-o[0]).max() for z in o[4]),max(abs(z[3]-o[1]) for z in o[4])) for o in o0])
    for i in range(len(y)):
        e=np.zeros(len(y)); e[i]=h; P,M=Q(y+e),Q(y-e); d=lambda a,b:(a-b)/(2*h)
        r=-(F0-C0)*d(P[2],M[2])+2*E0@d(P[4],M[4])
        for v in range(nv):
            ref,a4,W,X,cs_=o0[v]; p,m=P[5][v],M[5][v]
            r+=2*a4*X@d(p[0],m[0])+W*d(p[1],m[1])
            for z,zp,zm in zip(cs_,p[4],m[4]):
                th=d(zp[2],zm[2])-2*z[1]@d(zp[0],zm[0]); r+=(a4-z[3])*th-2*(z[0]-ref)@d(p[1]*zp[1],m[1]*zm[1])
        err=max(err,abs(g0*d(P[0],M[0])-r)); mx=max(mx,abs(r))
    print(f"{name:34s} violation={viol:.2f} max|g dF|={mx:.3f} max|g dF-rhs|={err:.1e}")
for _ in range(2):
    run("circle, one brane",[(0,0)],1)
    run("circle, three branes",[(0,1),(1,2),(2,0)],3)
    run("interval, two ends",[(0,1)],2)
    run("three edges between two branes",[(0,1),(1,0),(0,1)],2)
    run("star with three ends",[(0,1),(0,2),(0,3)],4)
    run("circle with a tail",[(0,1),(1,0),(1,2)],3)
