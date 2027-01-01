# Proposition S (Theorem M), numerical test. N = 3, x and z in R^2, k = 1/4, V = B(x) + e^x Q(z),
# Q = (cosh z1 - 1) + 1.5(cosh z2 - 1) + 0.3(cosh(z1+z2) - 1), B' = -0.2 e^{-x}. (E0 need not be 0.)
# Tail solutions through (x,z,u)(0) are computed as boundary value problems on [0,Y] with q(Y) = 0, z(Y) = 0.
# Test: du - 2p.dphi = -2J dE0 along the graph, J = int_0^Y exp(-4k int u). Central differences in the four directions x, z1, z2, u.
import numpy as np
from scipy.integrate import solve_bvp
k=.25
def Q(a,b): return (np.cosh(a)-1)+1.5*(np.cosh(b)-1)+.3*(np.cosh(a+b)-1)
def dQ(a,b): return np.sinh(a)+.3*np.sinh(a+b), 1.5*np.sinh(b)+.3*np.sinh(a+b)
B=lambda x:.2*np.exp(-x); dB=lambda x:-.2*np.exp(-x)
def rhs(y,s):
    x,a,b,u,q,A,C,I,J=s; E=np.exp(x); g=dQ(a,b); c=4*k*u
    return np.array([q,A,C,2*(q*q+A*A+C*C),c*q+dB(x)+E*Q(a,b),c*A+E*g[0],c*C+E*g[1],u,np.exp(-4*k*I)])
def graph(t,Y,guess=None):
    def bc(s0,s1): return np.array([s0[0]-t[0],s0[1]-t[1],s0[2]-t[2],s0[3]-t[3],s0[7],s0[8],s1[4],s1[1],s1[2]])
    if guess is None:
        y=np.linspace(0,Y,600); r=np.exp(-4*y); g=np.zeros((9,600)); g[0]=t[0]; g[1]=t[1]*r; g[2]=t[2]*r; g[3]=t[3]; g[5]=-4*g[1]; g[6]=-4*g[2]; g[7]=t[3]*y; g[8]=1-np.exp(-y)
    else: y,g=guess
    s=solve_bvp(rhs,bc,y,g,tol=1e-10,max_nodes=200000); assert s.status==0,s.message
    return s
def E0(t,p): return .5*p@p-(B(t[0])+np.exp(t[0])*Q(t[1],t[2]))-k*t[3]**2
t=np.array([1.5,.08,-.05,1.0])
for Y in (6.,10.,14.):
    s=graph(t,Y); p=s.y[4:7,0]; J=s.y[8,-1]; G=(s.x,s.y); err=[];vals=[]
    for i in range(4):
        h=1e-4; e=np.zeros(4); e[i]=h
        pp,pm=(graph(t+d*e,Y,G).y[4:7,0] for d in (1,-1))
        dE=(E0(t+e,pp)-E0(t-e,pm))/(2*h); d=np.eye(4)[i]; th=d[3]-2*p@d[:3]
        err.append(abs(th+2*J*dE)); vals.append(th)
    print(f"Y={Y:4.0f} (q,pi)(0)={p}  J={J:.6f}  |theta|={np.abs(vals).round(4)}  |theta+2J dE0|={np.array(err)}")
