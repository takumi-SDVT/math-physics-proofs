# Picard solution of the null integral system with centre data p'(s)=1+F(s); test of the linear formula for X_u,X_v
import numpy as np
def solve(F,P,L,N,u0=0.,it=60):
    h=L/N;s=u0+h*np.arange(N+1);U,V=np.meshgrid(s,s,indexing='ij');mask=np.triu(np.ones((N+1,N+1)))>0
    p=P(s);dp=1+F(s);d=V-U
    def Iv(g): # int_u^v g(u,v')dv'
        g=np.where(mask,g,0);c=np.zeros_like(g);c[:,1:]=np.cumsum((g[:,1:]+g[:,:-1])*h/2,axis=1)
        return np.where(mask,c-np.diag(c)[:,None],0)
    def Iu(g): # int_u^v g(u',v)du'
        g=np.where(mask,g,0);c=np.zeros_like(g);c[1:,:]=np.cumsum((g[1:,:]+g[:-1,:])*h/2,axis=0)
        return np.where(mask,np.diag(c)[None,:]-c,0)
    dd=np.where(d==0,1,d);dg=np.eye(N+1)>0
    r=np.sin(d/2);w=0*d;H=0*d+.25;f=(U+V)/2;f=np.where(mask,f,0)
    for k in range(it):
        ruv=-r*(H-np.exp(w)/2);ru=-.5+Iv(ruv);rv=.5-Iu(ruv);r=Iv(rv);rr=np.where(dg|~mask,1,r)
        pint=np.concatenate([[0],np.cumsum((p[1:]+p[:-1])*h/2)])
        pi=pint[None,:]-pint[:,None]-p[:,None]*d
        tri=Iv(Iu(ruv*f))-p[:,None]*Iv(Iu(ruv))
        fh=np.where(mask&~dg,(.5*pi-tri)/rr,0);f=np.where(mask,fh+p[:,None],0)
        fu=np.where(dg,.5*dp[:,None],(-ru*fh+Iv(ruv*(f-p[:,None])))/rr)
        fv=np.where(dg,.5*dp[:,None],(-rv*(f-p[None,:])-Iu(ruv*(f-p[None,:])))/rr)
        wuv=2*H-2*fu*fv;wu=Iv(wuv);wv=-Iu(wuv);w=Iv(wv)
        gg=.5*rv-ru*np.exp(-w)*fv**2;M=Iv(r**2*gg)-h*h/6*r*rv*gg;Hn=np.where(dg,1/6+dp[:,None]**2/12,np.exp(w)*M/rr**3)
        # near-centre rows of H are inaccurate by O(h^2/d^2): smooth by linear interpolation in d^2 over first 4 diagonals
        e=np.abs(Hn-H)[mask].max();H=np.where(mask,Hn,.25)
    return s,h,dict(r=r,ru=ru,rv=rv,w=w,wu=wu,wv=wv,f=f,fu=fu,fv=fv,H=H,err=e)
def X(s,h,q,i,j):
    fuu=(q['fu'][i+1,j]-q['fu'][i-1,j])/(2*h);fvv=(q['fv'][i,j+1]-q['fv'][i,j-1])/(2*h)
    return fuu/q['fu'][i,j]-q['wu'][i,j],fvv/q['fv'][i,j]-q['wv'][i,j]
if __name__=='__main__':
    dl=1e-3
    for mu in (2.,3.3,0.7):
        nu=np.sqrt(mu*mu+5);Fh=nu*(nu*nu-4)
        for xx in (np.pi/2,1.0):
            res=[]
            for N in (200,400):
                i=N//10;L=(2*xx)/(0.7);j=i+int(round(.7*N))
                out=[]
                for sg in (1,-1):
                    F=lambda s:sg*dl*np.cos(mu*s);P=lambda s:s+sg*dl*np.sin(mu*s)/mu
                    s,h,q=solve(F,P,L,N);out.append(X(s,h,q,i,j))
                res.append((np.array(out[0])-np.array(out[1]))/(2*dl))
            t=(s[i]+s[j])/2;x=(s[j]-s[i])/2
            S,C=np.sin(x),np.cos(x);co=C/S
            psi=np.sin(nu*x)/S;px=(nu*np.cos(nu*x)-co*np.sin(nu*x))/S
            b=psi+co*px;bx=co*(-3*co*px-(nu**2-1)*psi);a=(2-nu**2)*psi-2*co*px
            pxx=-2*co*px-(nu**2-1)*psi;ax=(2-nu**2)*px+2/S**2*px-2*co*pxx
            Xu=np.real(np.exp(1j*mu*t)*(ax+2*bx-1j*mu*(a+b)))/Fh;Xv=np.real(np.exp(1j*mu*t)*(-ax-2*bx-1j*mu*(a+b)))/Fh
            print('mu',mu,'x %.3f'%x,'num',res[0],res[1],'Rich',(4*res[1]-res[0])/3,'formula',Xu,Xv,'picard err',q['err'])
