"""Vacuum end of the families P and R (Theorem R4).  (a) Krawczyk boxes for all d in an interval [a,b] that contains the numerical vacuum value
(no condition on C); (b) C=phi'^2 at the end points: C(a)>0>C(b).  By continuity of the family C=0 at some d in between: R_ab=2g_ab.
(c) not of constant curvature: 4-dimensional sectional curvature of the plane (1,2) at tau=0, K = (Gauss) K3_12 + v1 v2, compared with 2/3."""
import sys
from large_proof import *
w8=8**.5
def run(name,a,b,m,nst):
    z=np.array([0,0,np.pi/2/w8]) if name=='P' else np.array([0,3**.5/2,np.pi/3/w8]);zp=np.zeros(3);d=0.
    while True:
        z,J,zp,G=newton(name,z,d,nst)
        if d>=a:break
        e=min(d+.04,a);z=z+zp*(e-d);d=e
    g=[a+(b-a)*k/m for k in range(m+1)];g[-1]=b;first=last=None;prev=None;bad=0;kk=[]
    for k in range(m):
        o=prove(name,z+zp*(g[k+1]-g[k])/2,g[k],g[k+1],nst);assert o,('no proof at',g[k])
        r,kr,zm,zp,C=o;w=(arb(g[k+1])-arb(g[k]))/2
        if prev:
            for i in range(3): bad+=not (arb(zm[i])-arb(zp[i])*w+arb(0,r[i]*.999999)).contains(prev[i])
        if first is None: first=[arb(zm[i])-arb(zp[i])*w+arb(0,r[i]*.999999) for i in range(3)]
        last=[arb(zm[i])+arb(zp[i])*w+arb(0,r[i]*.999999) for i in range(3)]
        prev=[arb(zm[i])+arb(zp[i])*w+arb(0,kr[i]*1.000001) for i in range(3)]
        D=arb((g[k]+g[k+1])/2)+arb(0,(g[k+1]-g[k])/2*1.0000001);u=start(name,arb(zm[0])+arb(zp[0])*arb(0,(g[k+1]-g[k])/2*1.0000001)+arb(0,kr[0]),arb(zm[1])+arb(zp[1])*arb(0,(g[k+1]-g[k])/2*1.0000001)+arb(0,kr[1]),D)
        e=[(2*u[i][0]*D).exp() for i in range(3)];v=[u[3+i][0]*D for i in range(3)];P=e[0]*e[1]*e[2]
        # sectional curvature of the left invariant metric (1/4)sum e_i s_i^2: K12=((e1-e2)^2-3e3^2+2e3(e1+e2))/P
        K=((e[0]-e[1])**2-3*e[2]**2+2*e[2]*(e[0]+e[1]))/P+v[0]*v[1];kk.append(K);z=zm+zp*(g[k+1]-g[k])/2
    ends=[]
    for d in (a,b):
        t=1e-7;zz=newton(name,z,d,nst)[0];o=prove(name,zz,d-t,d+t,nst);ends.append(o[4])
        U=first if d==a else last   # the same branch: the zero at d lies in the uniqueness box used above
        bad+=sum(not U[i].contains(arb(o[2][i])+arb(0,o[1][i]*1.000001)) for i in range(3))
    print(name,'[%g,%g]'%(a,b),m,'intervals proved; gluing failures',bad,'; C(a) =',ends[0].str(5),' C(b) =',ends[1].str(5),'; 4d curvature K12 in',min(float(q.lower()) for q in kk),max(float(q.upper()) for q in kk),'(constant curvature would be 2/3)')
if __name__=='__main__':run(sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]))
