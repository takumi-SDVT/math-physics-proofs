# Numerical test (Section 9 of returning_spherical_even_N.md): solves E=A_1=A_2=j=0 by Newton (fields by Taylor series in x, Fourier in t),
# then checks Lemma 1 and compares alpha(eps), omega^2(eps) with the exact S_N, W_2.
import numpy as np, sys
from numpy.fft import fft,ifft
n=36
kk=np.fft.fftfreq(n,1/n); filt=(abs(kk)<=10)
def dt(f,lam): return np.real(ifft(1j*kk/lam*filt*fft(f)))   # theta=t/lam ; f periodic
def mul(a,b,m): return sum(a[i]*b[m-i] for i in range(m+1))
SL=[1.0]
def series(r0,r1,ph0,ph1,w0,w1,lam,order,centre):
    # phi = t + p~ : store phi without t;  phi_t = 1 + dt
    r=[r0,r1];ph=[ph0,ph1];w=[w0,w1]
    z=np.zeros(n); one=np.ones(n)
    def coefs(M):
        rt=[dt(a,lam) for a in r]; pt=[dt(a,lam) for a in ph]; pt[0]=pt[0]+SL[0]
        rx=[(i+1)*r[i+1] for i in range(len(r)-1)]; px=[(i+1)*ph[i+1] for i in range(len(ph)-1)]
        return rt,pt,rx,px
    if centre:
        # r=x+..., even/odd; fill order by order
        r=[z,one];ph=[ph0,z];w=[z,z]
        for m in range(2,order+1):
            while len(r)<m+2: r.append(z.copy())
            while len(ph)<m+2: ph.append(z.copy())
            while len(w)<m+2: w.append(z.copy())
            ew=[np.exp(w[0])]
            for i in range(1,m+1): ew.append(sum(j*w[j]*ew[i-j] for j in range(1,i+1))/i)
            rt,pt,rx,px=coefs(m)
            rtt=[dt(a,lam) for a in rt]; wtt=[dt(dt(a,lam),lam) for a in w]; ptt=[dt(a,lam) for a in pt]
            rxx=[(i+2)*(i+1)*r[i+2] if i+2<len(r) else z for i in range(m+1)]
            wxx=[(i+2)*(i+1)*w[i+2] if i+2<len(w) else z for i in range(m+1)]
            pxx=[(i+2)*(i+1)*ph[i+2] if i+2<len(ph) else z for i in range(m+1)]
            rx=rx+[z]*3; px=px+[z]*3
            r2=[mul(r,r,i) for i in range(m+1)]
            Hr2=[.25*(mul(rt,rt,i)-mul(rx,rx,i)+ew[i]) for i in range(m+1)]
            uv=[.25*(mul(pt,pt,i)-mul(px,px,i)) for i in range(m+1)]
            R1=mul(r,rtt,m)+4*(Hr2[m]-.5*mul(r2,ew,m))-mul(r,rxx,m)
            R2=mul(r2,wtt,m)-8*Hr2[m]+8*mul(r2,uv,m)-mul(r2,wxx,m)
            a11=m*(m+1)+2*(m+1);a12=-1;a21=-4*(m+1);a22=m*(m-1)+2
            D=a11*a22-a12*a21
            r[m+1]=r[m+1]+(R1*a22-a12*R2)/D; w[m]=w[m]+(a11*R2-a21*R1)/D
            # phi_m: r phi_xx = r phi_tt +2(r_t phi_t - r_x phi_x) at x^{m-1}
            rx=[(i+1)*r[i+1] for i in range(len(r)-1)]+[z]*3
            R3=mul(r,ptt,m-1)+2*(mul(rt,pt,m-1)-mul(rx,px,m-1))-mul(r,pxx,m-1)
            ph[m]=ph[m]+R3/(m*(m-1)+2*m)
        return r[:order+1],ph[:order+1],w[:order+1]
    for m in range(0,order-1):
        rt=[dt(a,lam) for a in r]; pt=[dt(a,lam) for a in ph]; pt[0]=pt[0]+SL[0]
        rx=[(i+1)*r[i+1] for i in range(m+1)]; px=[(i+1)*ph[i+1] for i in range(m+1)]
        ew=[np.exp(w[0])]
        for i in range(1,m+1): ew.append(sum(j*w[j]*ew[i-j] for j in range(1,i+1))/i)
        q=[1/r[0]]
        for i in range(1,m+1): q.append(-sum(r[j]*q[i-j] for j in range(1,i+1))/r[0])
        q2=[mul(q,q,i) for i in range(m+1)]
        Hr2=[.25*(mul(rt,rt,i)-mul(rx,rx,i)+ew[i]) for i in range(m+1)]
        uv=.25*(mul(pt,pt,m)-mul(px,px,m))
        A=[.5*(mul(rt,pt,i)-mul(rx,px,i)) for i in range(m+1)]
        c=(m+2)*(m+1)
        r.append((dt(rt[m],lam)+4*mul(Hr2,q,m)-2*mul(r,ew,m))/c)
        ph.append((dt(pt[m],lam)+4*mul(A,q,m))/c)
        w.append((dt(dt(w[m],lam),lam)-8*mul(Hr2,q2,m)+8*uv)/c)
    return r,ph,w
def ev(s,h): return sum(a*h**i for i,a in enumerate(s)), sum(i*a*h**(i-1) for i,a in enumerate(s) if i)

def solve(F,lam,xs,order=26,x0=.1,nst=16):
    """Taylor series of r,phi~,w around x=xs; phi=SL*t+phi~"""
    F0=F.mean(); SL[0]=1+F0
    c=fft(F-F0); k=np.where(kk==0,1,kk); osc=np.real(ifft(filt*(kk!=0)*c*lam/(1j*k)))
    z=np.zeros(n)
    s=series(None,None,osc,None,None,None,lam,order,True)
    x=0.;hs=[x0]+[(xs-x0)/nst]*nst
    for h in hs:
        v=[ev(a,h) for a in s]; x+=h
        s=series(v[0][0],v[0][1],v[1][0],v[1][1],v[2][0],v[2][1],lam,order,False)
    return s
def interp(f,th):
    c=fft(f)/n; return np.real(np.exp(1j*np.outer(th,kk))@(c*filt))
def state_eval(T,Fth,Uodd,al,nw,shift=None,F2=None):
    """values at N(w_i), w_i=2pi i/nw ; Uodd function"""
    lam=T/2/np.pi; w=2*np.pi*np.arange(nw)/nw
    xs=lam*al/2; r,ph,vp=solve(Fth,lam,xs)
    u=w+Uodd(w); v=w+al+Uodd(w+al)
    if shift is not None: u=u+shift[0]; v=v+shift[1]
    th=(u+v)/2; h=lam*(v-u)/2-xs; t=lam*th
    M=18
    def val(s,dtn,dxn):
        out=0
        for i in range(dxn,M):
            a=s[i]
            for _ in range(dtn): a=dt(a,lam)
            f=1
            for j in range(dxn): f*=(i-j)
            out=out+f*interp(a,th)*h**(i-dxn)
        return out
    D={}
    for nm,s in(('r',r),('p',ph),('w',vp)):
        f=val(s,0,0);ft=val(s,1,0);fx=val(s,0,1);ftt=val(s,2,0);fxx=val(s,0,2);ftx=val(s,1,1)
        if nm=='p': f=f+SL[0]*t; ft=ft+SL[0]
        D[nm]=f;D[nm+'u']=(ft-fx)/2;D[nm+'v']=(ft+fx)/2
        D[nm+'uu']=(ftt-2*ftx+fxx)/4;D[nm+'vv']=(ftt+2*ftx+fxx)/4
    D['lu']=D['ru']/D['pu'];D['lv']=D['rv']/D['pv'];D['chi']=D['pu']*D['pv']*np.exp(-D['w'])
    D['Xu']=D['puu']/D['pu']-D['wu'];D['Xv']=D['pvv']/D['pv']-D['wv']
    D['P']=SL[0]*T
    # c: integral of r^2(phi_v dv-phi_u du)= r^2(phi_x dt+phi_t dx)?: along t=const from centre
    return D,lam
def ccalc(T,Fth,Uodd,al,nw,shift=None):
    # c at (t,x): c_x = r^2 phi_t, c_t = r^2 phi_x (phi_v dv-phi_u du = phi_x dt+phi_t dx), c(centre)=0
    lam=T/2/np.pi; w=2*np.pi*np.arange(nw)/nw
    u=w+Uodd(w); v=w+al+Uodd(w+al)
    if shift is not None: u=u+shift[0]; v=v+shift[1]
    th=(u+v)/2; X=lam*(v-u)/2
    # radial quadrature at fixed t on series steps
    F0=Fth.mean(); SL[0]=1+F0
    c=fft(Fth-F0); k=np.where(kk==0,1,kk); osc=np.real(ifft(filt*(kk!=0)*c*lam/(1j*k)))
    s=series(None,None,osc,None,None,None,lam,26,True)
    xs=lam*al/2; x0=.1; nst=16; hs=[x0]+[(xs-x0)/nst]*nst
    acc=np.zeros(nw)
    def integ(s,h):
        pt=[dt(a,lam) for a in s[1]]; pt[0]=pt[0]+SL[0]
        o=len(s[0]); g=[mul(mul2,pt,m) if 0 else None for m in range(0)]
        r2=[mul(s[0],s[0],i) for i in range(o)]; g=[mul(r2,pt,i) for i in range(o)]
        return sum(interp(a,th)*h**(i+1)/(i+1) for i,a in enumerate(g))
    for h in hs:
        acc=acc+integ(s,h); vv=[ev(a,h) for a in s]
        s=series(vv[0][0],vv[0][1],vv[1][0],vv[1][1],vv[2][0],vv[2][1],lam,26,False)
    return acc+integ([a[:16] for a in s],X-xs)
def unpack(y,eps,NF,NU):
    T,al,kap=y[:3]; F=np.zeros(NF+1); F[1]=eps; F[0]=y[3]; F[2:]=y[4:4+NF-1]; Uc=y[3+NF:3+NF+NU]
    th=2*np.pi*np.arange(n)/n
    Fth=sum(F[k]*np.cos(k*th) for k in range(NF+1))
    return T,al,kap,Fth,(lambda w:sum(Uc[k]*np.sin((k+1)*w) for k in range(NU)))
def resid(y,eps,NF,NU,nw,full=False):
    T,al,kap,Fth,Uo=unpack(y,eps,NF,NU)
    D,lam=state_eval(T,Fth,Uo,al,nw); c=ccalc(T,Fth,Uo,al,nw)
    st=lambda a:np.roll(a,-nw//2)
    ps=D['p'].copy(); ps=np.concatenate([D['p'][nw//2:],D['p'][:nw//2]+D['P']])
    E=-2*D['r']*D['Xu']/D['pu']+2*st(D['r'])*st(D['Xv'])/st(D['pv'])
    A1=ps-D['p']-D['P']/2; A2=c+st(c)-kap; j=(D['lu']-D['lv']).mean()
    if full: return D,c,E,A1,A2,j
    return np.concatenate([E,A1,A2,[j]])
if __name__=="__main__":
    N=int(sys.argv[1]); W0=N*N-5; T0=2*np.pi/np.sqrt(W0); a0=np.pi*np.sqrt(W0)
    W2={6:-0.456904,8:-0.138369,10:-0.0223763}[N]; SN={6:0.00408290,8:1.22708e-4,10:6.21605e-6}[N]
    ell=-2**(N-1)*(N-2); pN1=N*(4-N*N)/3
    NF=5;NU=5;nw=32
    for eps in [float(a) for a in sys.argv[2:]]:
        y=np.zeros(3+NF+NU); y[0]=T0;y[1]=a0;y[2]=np.pi/2
        for it in range(8):
            R=resid(y,eps,NF,NU,nw); J=np.zeros((len(R),len(y)))
            for i in range(len(y)):
                e=np.zeros(len(y)); e[i]=1e-5; J[:,i]=(resid(y+e,eps,NF,NU,nw)-resid(y-e,eps,NF,NU,nw))/2e-5
            dy=np.linalg.lstsq(J,-R,rcond=None)[0]; y=y+dy
            if abs(dy).max()<1e-11: break
        D,c,E,A1,A2,j=resid(y,eps,NF,NU,nw,True); st=lambda a:np.roll(a,-nw//2)
        print("N",N,"eps",eps,"iter",it,"max residual",max(abs(E).max(),abs(A1).max(),abs(A2).max(),abs(j)))
        print("  Lemma 1: r*-r %.1e  lv*-lu %.1e  chi*-chi %.1e ; sizes of r-mean %.1e, lu+lv %.1e"%(abs(st(D['r'])-D['r']).max(),abs(st(D['lv'])-D['lu']).max(),abs(st(D['chi'])-D['chi']).max(),np.ptp(D['r']),abs(D['lu']+D['lv']).max()))
        b2=(eps*ell/(3*pN1))**2; om2=(2*np.pi/D['P'])**2
        print("  (alpha/alpha0-1)/beta^2 = %.6g  exact S_N %.6g ;  (omega^2-W0)/beta^2 = %.6g  exact W_2 %.6g"%((y[1]/a0-1)/b2,SN,(om2-W0)/b2,W2),flush=True)
        print("  J at the points (not 0):",abs(D['ru']*D['pv']-D['rv']*D['pu']).max(), " U:",y[3+NF:3+NF+3])
