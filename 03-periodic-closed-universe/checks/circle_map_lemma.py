"""Numerical test of Lemma D (L2 version): smallest singular value of a -> (a-h'^p a(h))' - 2k a - c1 (a-h'^p a(h)) on the circle of length pi,
h=u+2 pi eps cos 2u, trigonometric polynomials |n|<=K, collocation with 4 times oversampling.  Lemma D predicts >= c eps^{1/2}."""
import numpy as np
def smin(eps,p,k,c1,K):
    n=np.arange(-K,K+1);M=8*K;u=np.pi*np.arange(M)/M;E=np.exp(2j*np.outer(u,n));mu=2.*n
    h=u+2*np.pi*eps*np.cos(2*u);hp=1-4*np.pi*eps*np.sin(2*u);hpp=-8*np.pi*eps*np.cos(2*u);Eh=np.exp(2j*np.outer(h,n))
    L=E-(hp**p)[:,None]*Eh;dL=E*(1j*mu)-(p*hp**(p-1)*hpp)[:,None]*Eh-(hp**(p+1))[:,None]*Eh*(1j*mu)
    return np.linalg.svd((dL-2*k*E-c1*L)/np.sqrt(M),compute_uv=False)[-1]
k0=-5*np.pi/4
for p,k,c in((2,k0,-k0),(2,k0,0),(2,k0,3.),(3,2*k0,-2*k0),(2,-k0,1.)):
    print('p',p,'k %.2f c1 %.2f'%(k,c),['eps %.4f: K=%d %.3f K=%d %.3f'%(e,K,smin(e,p,k,c,K),2*K,smin(e,p,k,c,2*K)) for e,K in((.02,40),(.01,60),(.005,90),(.0025,120))],flush=True)
