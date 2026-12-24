"""Search for time-periodic spherically symmetric closed universes: Lambda + massless scalar (stiff fluid), S^3 slices.
Comoving gauge phi = t:  ds^2=-N^2dt^2+A^2dx^2+R^2 dOmega^2, scalar equation => N = A R^2/(q sin^2 x)  (x labels charge).
Units: Lambda=2, background A=1,R=sin x,N=1,q=1, kappa*rho=1/N^2.
 M = R(1+R_t^2/N^2-R_x^2/A^2-Lambda R^2/3)
 E1: R_tx = R_t N_x/N + R_x A_t/A     (momentum constraint)
 E2: M_x = R^2 R_x/N^2                (Hamiltonian constraint)
 E3: (R_t/N)_t/N = R_x N_x/(A^2 N) - M/(2R^2) - R/(2N^2) + Lambda R/3   (evolution)
Unknowns: A=exp(a), R=sin x exp(b); a,b = sum c_jk cos(j w t) cos(2k x); plus w and q. phi itself is NOT periodic; metric is."""
import numpy as np, sys
def setup(J,K):
    nt,nx=2*J+3,2*K+5
    th=(np.arange(nt)+.37)*np.pi/nt; x=(np.arange(nx)+.5)*(np.pi/2)/nx
    j=np.arange(J+1);k=np.arange(K+1)
    T=[np.cos(np.outer(th,j)),-np.sin(np.outer(th,j))*j,-np.cos(np.outer(th,j))*j*j]
    X=[np.cos(2*np.outer(x,k)),-2*k*np.sin(2*np.outer(x,k)),-4*k*k*np.cos(2*np.outer(x,k))]
    return th,x,T,X
def res(u,J,K,S,eps):
    th,x,T,X=S;n=(J+1)*(K+1);ca=u[:n].reshape(J+1,K+1);cb=u[n:2*n].reshape(J+1,K+1);w,q=u[2*n],u[2*n+1]
    D=lambda c,p,r:w**p*(T[p]@c@X[r].T)
    a,at,ax,atx=D(ca,0,0),D(ca,1,0),D(ca,0,1),D(ca,1,1)
    b,bt,bx,btx,btt,bxx=D(cb,0,0),D(cb,1,0),D(cb,0,1),D(cb,1,1),D(cb,2,0),D(cb,0,2)
    s,c=np.sin(x),np.cos(x);E=np.exp
    # n=log N = a+2b-log q
    Ni2=E(-2*(a+2*b))*q*q; nt_,nx_=at+2*bt,ax+2*bx
    r=s*E(b);rx=E(b)*(c+s*bx);rt=r*bt;rtx=E(b)*(c+s*bx)*bt+r*btx;rtt=r*(btt+bt*bt);rxx=E(b)*(-s+2*c*bx+s*(bxx+bx*bx))
    Ai2=E(-2*a)
    E1=(rtx-rt*nx_-rx*at)
    m=1+rt**2*Ni2-rx**2*Ai2-2*r*r/3
    mx=2*rt*rtx*Ni2-2*rt**2*Ni2*nx_-2*rx*rxx*Ai2+2*rx**2*Ai2*ax-4*r*rx/3
    mt=2*rt*rtt*Ni2-2*rt**2*Ni2*nt_-2*rx*rtx*Ai2+2*rx**2*Ai2*at-4*r*rt/3
    E2=(rx*m+r*mx-r*r*rx*Ni2)/s; E3=(rtt-rt*nt_)*Ni2-rx*nx_*Ai2+m/(2*r)+r*Ni2/2-2*r/3
    # amplitude: projection of b on cos(wt)*sin3x/sinx=(1+2cos2x); regularity a=b at pole
    reg=(T[0]@(ca-cb)).sum(1)
    return np.concatenate([E1.ravel(),E2.ravel(),E3.ravel(),reg,[u[n+(K+1)+1]-2*eps]])
def jac(u,*z):
    h=1e-30;M=[]
    for i in range(len(u)):
        v=u.astype(complex);v[i]+=1j*h;M.append(res(v,*z).imag/h)
    return np.array(M).T
def solve(eps,J,K,u):
    S=setup(J,K)
    for it in range(12):
        F=res(u,J,K,S,eps);G=jac(u,J,K,S,eps);d=np.linalg.lstsq(G,-F,rcond=1e-11)[0];u=u+d
        if np.abs(d).max()<1e-13:break
    F=res(u,J,K,S,eps);return u,np.abs(F).max(),it,np.linalg.svd(G,compute_uv=False)
def embed(u,J,K,J2,K2):
    n=(J+1)*(K+1);v=[]
    for p in (0,n):
        c=np.zeros((J2+1,K2+1));c[:J+1,:K+1]=u[p:p+n].reshape(J+1,K+1);v.append(c.ravel())
    return np.concatenate(v+[u[2*n:]])
if __name__=="__main__":
    J,K=3,4;S=setup(J,K);n=(J+1)*(K+1)
    for w in (1.9,2.0,2.1,np.sqrt(20.)):
        u=np.zeros(2*n+2);u[-2]=w;u[-1]=1;G=jac(u,J,K,S,0.)[:-1,:-2];sv=np.linalg.svd(G,compute_uv=False);print('linear problem w=%.4f smallest singular values'%w,sv[-3:])
    u=np.zeros(2*n+2);u[-2]=2;u[-1]=1;V=np.linalg.svd(jac(u,J,K,S,0.)[:-1,:-2])[2][-1];V=V/V[n+K+2]*2
    print('mode a:',np.round(V[:n].reshape(J+1,K+1)[1],6),' b:',np.round(V[n:].reshape(J+1,K+1)[1],6))
    v=None
    for eps in (.001,.005,.01,.02,.03,.04,.05):
        out=[]
        for J2,K2 in ((3,4),(5,7),(8,11)):
            z=embed(np.r_[V*eps,2.,1.],J,K,J2,K2) if v is None else embed(v,8,11,J2,K2) if False else embed(np.r_[V*eps,2.,1.],J,K,J2,K2)
            uu,f,it,sv=solve(eps,J2,K2,z);out.append((uu[-2],uu[-1],f,it))
        print('eps',eps,' '.join('w=%.10f q=%.10f res=%.1e it=%d |'%o for o in out),'(w-2)/eps^2=%.5f (q-1)/eps^2=%.5f'%((out[-1][0]-2)/eps**2,(out[-1][1]-1)/eps**2),flush=True)
