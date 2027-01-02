# Theorem Q: gradient of F at exact solutions on finite graphs, by finite differences. N = 2 scalars, flat field space.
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
    y0=np.r_[np.delete(x0,5),mu]; h=2e-4; D=[]
    for i in range(len(y0)):
        e=np.zeros(len(y0)); e[i]=1; d=lambda h:(FF(y0+h*e)-FF(y0-h*e))/(2*h); D.append((4*d(h)-d(2*h))/3)
    D=np.array(D); A=FF(y0)[1]; dm=np.zeros(len(y0)); dm[-1]=1; rhs=(A*dm-mu*D[:,1])/(2*k*f(ph[0]))
    print(f"{name:34s} mu={mu:+.2f} F-c={FF(y0)[0]-cs:+.0e} max|dF|={abs(D[:,0]).max():.3f} max|dF-rhs|={abs(D[:,0]-rhs).max():.1e}")
for _ in range(2):
    run("circle, one brane",[(0,0)],1)
    run("circle, three branes",[(0,1),(1,2),(2,0)],3)
    run("interval, two ends",[(0,1)],2)
    run("three edges between two branes",[(0,1),(1,0),(0,1)],2)
    run("star with three ends",[(0,1),(0,2),(0,3)],4)
    run("circle with a tail",[(0,1),(1,0),(1,2)],3)
