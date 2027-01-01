# test of (2.2),(2.3): after eliminating all other unknowns, the columns for T and F_2 must be  a+f b  and (T0/33)(-a+f b), a,b fixed vectors
import sys;sys.path.insert(0,'../returning_even_n')
import numpy as np, numeric_even_N as Z
from multiprocessing import Pool
W0=11;T0=2*np.pi/W0**.5;a0=np.pi*W0**.5;r=(.675*(64/63)**2)**-.5;NF=5;NU=5;nw=16
def one(arg):
    eps,sg=arg;y=np.zeros(3+NF+NU);F2=sg*r*eps;y[4]=F2;y[0]=T0*(1+F2/33);y[1]=a0*(1-F2/33);y[2]=np.pi/2
    def jac(y):
        J=np.zeros((3*nw+1,len(y)))
        for i in range(len(y)):
            e=np.zeros(len(y));e[i]=1e-5;J[:,i]=(Z.resid(y+e,eps,NF,NU,nw)-Z.resid(y-e,eps,NF,NU,nw))/2e-5
        return J
    for _ in range(2):
        J=jac(y);y=y+np.linalg.lstsq(J,-Z.resid(y,eps,NF,NU,nw),rcond=None)[0]
    J=jac(y);o=[i for i in range(len(y)) if i not in(0,4)]
    X=J[:,[0,4]];return eps,sg,(X-J[:,o]@np.linalg.lstsq(J[:,o],X,rcond=None)[0])/eps
if __name__=='__main__':
    E=(.0004,.0008)
    with Pool(4) as P: R={(e,s):x for e,s,x in P.map(one,[(e,s) for e in E for s in(1,-1)])}
    R[0,1],R[0,-1]=(2*R[E[0],s]-R[E[1],s] for s in(1,-1))      # linear extrapolation to eps=0
    for e in(*E,0):     # E_1=eps^2 a(t-(T0/33)x), E_2=eps^2 b(tx-(T0/33)f^2): columns a+x b and (T0/33)(-a+x b) at x=f=+-r, t=(T0/33)f
        p,m=R[e,1],R[e,-1];a=(p[:,0]+m[:,0])/2;b=(p[:,0]-m[:,0])/(2*r)
        q=[np.linalg.norm(R[e,s][:,1]*33/T0-(-a+s*r*b))/np.linalg.norm(R[e,s][:,1]*33/T0) for s in(1,-1)]
        print('eps',e,'|a|,|b|',np.linalg.norm(a),np.linalg.norm(b),'cos of angle(a,b) %.1e'%(a@b/np.linalg.norm(a)/np.linalg.norm(b)),'relative error of the second column, s=+,-:',q)
