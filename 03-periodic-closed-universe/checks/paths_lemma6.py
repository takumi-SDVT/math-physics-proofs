# Lemma 6 (4th version): do the paths stay where F~ is defined?
import numpy as np
rng=np.random.default_rng(1);T=np.pi
def viol(y,up): return np.max(np.abs(y)-up)
# ---- L>0 : B = {|x-xP|<rho, y<Lam(x)+(rho-|x-xP|)/400}, initial part of slope -1/200, translate of gamma_P
bad=0;badold=0;maxout=0;n=0
for _ in range(6000):
    L=10**rng.uniform(-3,.7);a=10**rng.uniform(-6,np.log10(1/900));mn=min(1,L)
    Lam=lambda x:L+a*mn*np.abs(np.sin(2*np.pi*x/T))
    xP=rng.uniform(0,T/2);rho=10**rng.uniform(-6,-2)*mn;r0=mn
    x=xP+rho*rng.uniform(-1,1);top=lambda s:np.where(abs(s-xP)<rho,Lam(s)+np.maximum(rho-abs(s-xP),0)/400,Lam(s))
    y=top(x)-(rho/400)*rng.uniform(0,1.5)*rng.integers(0,2)
    s=np.concatenate([x+np.linspace(0,4*rho,400),x+np.linspace(4*rho,r0,400)])
    g=y-(s-x)/200
    if np.any(g>top(s)+1e-15*1): bad+=1
    out=s[g>Lam(s)];maxout=max(maxout,(out.max()-x)/rho if len(out) else 0)
    # third version: disc of radius rho
    r=rho*np.sqrt(rng.uniform());t=rng.uniform(0,2*np.pi);u=xP+1j*Lam(xP)+r*np.exp(1j*t)
    if u.imag>Lam(u.real):
        n+=1;ss=u.real+np.linspace(0,400*rho,4000);gg=u.imag-(ss-u.real)/100
        o=(gg>Lam(ss))&(abs(ss+1j*gg-xP-1j*Lam(xP))>rho)
        badold+=o.any()
print('L>0: violations new',bad,' max length outside S_L / rho %.3f'%maxout,' for comparison, with a disc in place of B: fraction of paths that leave the disc',badold/n)
# ---- L=0
bad=0;mx=0;badv=0;badlev=0;mxl=-9e9
psi=lambda t:np.where(t<1,(1-np.minimum(t,1))**3,0)
for _ in range(6000):
    eps=10**rng.uniform(-3.5,-2);rho=eps**2*10**rng.uniform(-6,-4);uR=T/2/np.pi*(np.pi+eps**2);uL=-T/2/np.pi*eps**2
    top=lambda x:np.minimum(rho*(1+.5*np.sin(2*np.pi*x/T)),(uR-x)/1600)
    x=rng.uniform(uL,uR) if rng.integers(2) else uR-10**rng.uniform(-3,3.3)*rho
    x=max(x,uL);sg=top(x)*(1 if rng.integers(2) else rng.uniform(1e-3,1))
    t=np.linspace(0,1,2001);s=x+400*sg*t;d=(sg*psi(t)-top(s))/rho
    ok=s<=uR; bad+=np.any(d>1e-12)or not ok.all()
    # image: h(x)=x+2 pi eps cos theta, height sg*h'
    th=2*np.pi*x/T;vx=x+2*np.pi*eps*np.cos(th);vs=sg*(1-4*np.pi**2*eps/T*np.sin(th))
    sv=vx-400*vs*t;badv+=np.any(vs*psi(t)>top(sv)*(1+1e-12)) or sv.min()<uL
    lev=lambda X,S:S/(1+.5*np.sin(2*np.pi*X/T));mxl=max(mxl,(lev(vx,vs)/lev(x,sg)-1)/eps)
print('L=0: violations start',bad,'end',badv,' max (level ratio-1)/eps %.3f'%mxl, ' slope bound',3/400)
