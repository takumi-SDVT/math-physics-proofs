"""Continuation in amplitude and an independent test: all components of G_ab + Lambda g_ab - kappa T_ab from the 4-metric itself
(sympy curvature of the general metric), evaluated on the computed solution at random points."""
import numpy as np, sympy as sp, sys, json, time
from periodic_scalar import solve,embed,setup
t,x,th,ph=sp.symbols('t x theta phi',real=True)
n,a,r=[sp.Function(f)(t,x) for f in 'nar']
g=sp.diag(-sp.exp(2*n),sp.exp(2*a),r**2,r**2*sp.sin(th)**2);X=(t,x,th,ph);gi=g.inv()
Gam=[[[sp.simplify(sum(gi[i,l]*(sp.diff(g[l,j],X[k])+sp.diff(g[l,k],X[j])-sp.diff(g[j,k],X[l])) for l in range(4))/2) for k in range(4)] for j in range(4)] for i in range(4)]
Ric=lambda j,k:sum(sp.diff(Gam[i][j][k],X[i])-sp.diff(Gam[i][j][i],X[k])+sum(Gam[i][i][l]*Gam[l][j][k]-Gam[i][k][l]*Gam[l][j][i] for l in range(4)) for i in range(4))
# R_ab = Lambda g_ab + kappa d_a phi d_b phi, phi=t, kappa phi_t^2=2 (units of periodic_scalar.py)
eqs=[sp.simplify(Ric(0,0)-2*g[0,0]-2),sp.simplify(Ric(1,1)-2*g[1,1]),sp.simplify(Ric(2,2)-2*g[2,2]),sp.simplify(Ric(0,1))]
subs={};syms=[]
for f,nm in ((n,'n'),(a,'a'),(r,'r')):
    for i,j in ((0,2),(1,1),(2,0),(0,1),(1,0),(0,0)):
        s=sp.Symbol(f'{nm}{i}{j}');syms.append(s)
        e=f
        if i:e=sp.Derivative(e,(t,i)) if not j else sp.Derivative(f,t,x)
        elif j:e=sp.Derivative(f,(x,j))
        subs[e]=s
def rep(e):
    e=e.doit()
    for k in sorted(subs,key=lambda k:-sum(c for _,c in getattr(k,'variable_count',()))): e=e.subs(k,subs[k])
    return e
eqs=[rep(e) for e in eqs]; F=sp.lambdify(syms,eqs,'numpy')
def check(u,J,K,m=400,seed=0):
    R=np.random.default_rng(seed);T=R.uniform(0,np.pi*2,m);Z=R.uniform(.05,np.pi-.05,m);N=(J+1)*(K+1);ca=u[:N].reshape(J+1,K+1);cb=u[N:2*N].reshape(J+1,K+1);w,q=u[2*N],u[2*N+1];j=np.arange(J+1);k=np.arange(K+1)
    def D(c,p,s):
        A=[np.cos(np.outer(T,j)),-np.sin(np.outer(T,j))*j,-np.cos(np.outer(T,j))*j*j][p]*w**p;B=[np.cos(2*np.outer(Z,k)),-2*k*np.sin(2*np.outer(Z,k)),-4*k*k*np.cos(2*np.outer(Z,k))][s];return ((A@c)*B).sum(1)
    v=[]
    o=((0,2),(1,1),(2,0),(0,1),(1,0),(0,0))
    for c in (ca+2*cb,ca): v+= [D(c,i,s)-(np.log(q) if c is not ca and (i,s)==(0,0) else 0) for i,s in o]
    s,c=np.sin(Z),np.cos(Z);b={k:D(cb,*k) for k in o};E=np.exp(b[0,0])
    v+=[E*(-s+2*c*b[0,1]+s*(b[0,2]+b[0,1]**2)),E*((c+s*b[0,1])*b[1,0]+s*b[1,1]),s*E*(b[2,0]+b[1,0]**2),E*(c+s*b[0,1]),s*E*b[1,0],s*E]
    r=F(*v);A2=np.exp(2*v[11]);N2=np.exp(2*v[5]);return [float(np.abs(r[0]/N2).max()),float(np.abs(r[1]/A2).max()),float(np.abs(r[2]/s**2).max()),float(np.abs(r[3]).max()),float(N2.min()**.5),float(N2.max()**.5)]
if __name__=="__main__":
    J,K=int(sys.argv[1]),int(sys.argv[2]);N=(J+1)*(K+1);u=np.zeros(2*N+2);u[-2]=2;u[-1]=1;k=K+1
    A=np.zeros((J+1,K+1));B=A.copy();A[1,:2]=[-1,6];B[1,:2]=[3,2];V=np.r_[A.ravel(),B.ravel(),0,0];prev=None;t0=time.time();sol={}
    for eps in [float(e) for e in sys.argv[3].split(',')]:
        z=u+V*eps if prev is None else prev[1]+(prev[1]-(u if prev[2] is None else prev[2][1]))*((eps-prev[0])/(prev[0]-(0 if prev[2] is None else prev[2][0])))
        y,f,it,sv=solve(eps,J,K,z);prev=(eps,y,prev[:2]+(None,) if prev else None);c=check(y,J,K);ca=y[:N].reshape(J+1,K+1)
        print('J,K=%d,%d eps=%.4f w=%.12f q=%.12f colloc=%.1e it=%d Einstein tt,xx,thth,tx: %s N range %.3f..%.3f  tail %.1e %.1e  (%.0fs)'%(J,K,eps,y[-2],y[-1],f,it,' '.join('%.1e'%v for v in c[:4]),c[4],c[5],np.abs(ca[-1]).max(),np.abs(ca[:,-1]).max(),time.time()-t0),flush=True);sol[eps]=y.tolist()
    json.dump(dict(J=J,K=K,sol=sol),open(f'periodic_scalar_J{J}K{K}.json','w'))
