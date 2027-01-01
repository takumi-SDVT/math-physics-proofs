# Theorem H, one scalar: V = -1 - 0.3 cos(phi). All regular de Sitter solutions are found by integrating outwards from the horizon
# (parameter phi_T); every zero of phi' is a possible brane position and gives (c, h). Then the length of {c : h <= h0} is measured.
import numpy as np, sys
from scipy.integrate import solve_ivp
def V(f): return -1-.3*np.cos(f)
def dV(f): return .3*np.sin(f)
def branches(k,phiT,Lmax):
    t0=1e-3; H=lambda f,q,L:np.sqrt(k*(q*q/2-V(f))+np.exp(-2*L))
    def rhs(t,z): f,q,L=z; h=H(f,q,L); return [q,-4*h*q+dV(f),h]
    e0=lambda t,z:z[1]
    e1=lambda t,z:z[2]-Lmax; e1.terminal=True
    z0=[phiT+dV(phiT)*t0**2/10,dV(phiT)*t0/5,np.log(t0)+(-k*V(phiT))*t0**2/6]
    s=solve_ivp(rhs,(t0,1e4),z0,method='DOP853',rtol=1e-12,atol=1e-14,events=(e0,e1))
    z=s.y_events[0]
    # largest |P|=|q|/u, |g|=|V'|/u^2 with u=H/k, over the part with a>=sqrt(h)... reported for the whole run beyond a=1
    m=s.y[2]>0; u=H(*s.y[:,m])/k
    return [(H(*w)/k,np.exp(-w[2])) for w in z],np.max(np.abs(s.y[1,m])/u),np.max(np.abs(dV(s.y[0,m]))/u**2)
def union(iv):
    iv=sorted(iv); tot=0; a,b=iv[0]
    for x,y in iv[1:]:
        if x>b: tot+=b-a; a,b=x,y
        else: b=max(b,y)
    return tot+b-a
for k in (0.02,0.2):
    grid=np.unique(np.concatenate([np.geomspace(1e-9,.05,140),np.linspace(.05,np.pi-1e-3,260),np.pi-np.geomspace(1e-9,1e-3,40)]))
    data=[branches(k,p,np.log(3e4)) for p in grid]
    print('k=%g  max|P|=%.3f max|g|=%.3f  branches up to %d'%(k,max(d[1] for d in data),max(d[2] for d in data),max(len(d[0]) for d in data)))
    cmin=np.sqrt(.7/k); cmax=np.sqrt(1.3/k)
    for h0 in (1e-1,3e-2,1e-2,3e-3,1e-3,3e-4):
        iv=[(cs,np.sqrt(cs**2+h0**2/k**2)) for cs in (cmin,cmax)]          # constant solutions at the two critical points
        for A,B in zip(data[:-1],data[1:]):
            for (c1,h1),(c2,h2) in zip(A[0],B[0]):
                if min(h1,h2)>h0: continue
                if h1>h2: c1,h1,c2,h2=c2,h2,c1,h1
                if h2>h0: c2=c1+(c2-c1)*(h0**2-h1**2)/(h2**2-h1**2)
                iv.append((min(c1,c2),max(c1,c2)))
        T=union(iv); print('  h0=%.0e  length=%.4e  length/h0^2=%.3f  (constant solutions alone %.3f)'%(h0,T,T/h0**2,sum(np.sqrt(c**2+h0**2/k**2)-c for c in (cmin,cmax))/h0**2))
