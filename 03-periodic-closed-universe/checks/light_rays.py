"""Radial light rays in the numerical periodic solutions.  dx/dt = N/A = R^2/(q sin^2 x) = e^{2b}/q, b(t,x) has period pi in x and
2pi/w in t.  So 'position after one period' is a map of the circle x mod pi.  Fixed points = rays that see the same phase again and
again; slope at a fixed point away from 1 = hyperbolic.
Usage: first run periodic_scalar_check.py, which writes the .json files, then: python3 light_rays.py FILE.json ..."""
import json,sys,numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
for name in sys.argv[1:]:
    D=json.load(open(name));J,K=D['J'],D['K'];n=(J+1)*(K+1);j=np.arange(J+1);k=np.arange(K+1)
    for e,u in sorted(D['sol'].items(),key=lambda z:float(z[0])):
        u=np.array(u);cb=u[n:2*n].reshape(J+1,K+1);w,q=u[2*n:];e=float(e)
        def P(x):   # returns x(T)-x-pi and dx(T)/dx
            x=np.atleast_1d(x);m=len(x)
            def f(t,y):
                X=y[:m];Ct=np.cos(j*w*t);b=Ct@cb@np.cos(2*np.outer(k,X));bx=Ct@cb@(-2*k[:,None]*np.sin(2*np.outer(k,X)))
                v=np.exp(2*b)/q;return np.r_[v,2*bx*v*1]
            s=solve_ivp(f,(0,2*np.pi/w),np.r_[x,np.zeros(m)],method='DOP853',rtol=1e-12,atol=1e-13).y[:,-1]
            return s[:m]-x-np.pi,np.exp(s[m:])
        X=np.linspace(0,np.pi,41);d=P(X)[0];r=[brentq(lambda z:P(z)[0][0],X[i],X[i+1],xtol=1e-13) for i in range(40) if d[i]*d[i+1]<0]
        print('J,K=%d,%d eps=%.4f shift between %.6f and %.6f; fixed points'%(J,K,e,d.min(),d.max()),[(round(z,5),round(float(P(z)[1][0]),6)) for z in r],' (log slope)/eps:',[round(float(np.log(P(z)[1][0]))/e,3) for z in r])
