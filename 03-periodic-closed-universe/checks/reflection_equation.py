# functional equation E[F]=F(u)+Y^u+f'^2(F(v)+Y^v)=-2 r fu (X_u-f' X_v) at the locus J=0, for F from the formal series in t-gauge
import numpy as np,sys
from null_solver import solve
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq
ORD=int(sys.argv[1])
b1=lambda t:5*np.cos(2*t)
# b_2(C,y=1), b_3(C,y=1) are the exact coefficients given by formal_series.py
co={1:[0,5.],2:[-22/3,0,-49.],3:[0,-29.175,0,914.5],'w2':-79.64,'q2':-10.}
def run(eps,N=420):
    w=2+(co['w2']*eps**2 if ORD>=3 else 0);q=1+(co['q2']*eps**2 if ORD>=2 else 0)
    b=lambda t:sum(eps**n*np.polyval(co[n][::-1],np.cos(w*t)) for n in range(1,ORD+1))
    tt=np.linspace(-1,6,20001);Nn=np.exp(3*b(tt))/q;S=np.concatenate([[0],np.cumsum((Nn[1:]+Nn[:-1])/2)])*(tt[1]-tt[0]);S-=np.interp(0,tt,S)
    P=CubicSpline(S,tt);F=lambda s:P(s,1)-1
    out=[]
    for u0 in (0.1,0.9):
        s,h,Q=solve(F,P,3.5,N,u0-0.05,it=40)
        i=int(round(.05/h));J=Q['ru'][i]*Q['fv'][i]-Q['rv'][i]*Q['fu'][i]
        js=np.arange(i+int(2.9/h),N-1);J=J[js];k=np.where(J[:-1]*J[1:]<=0)[0][0]
        th=J[k]/(J[k]-J[k+1]);j=js[k]
        val=lambda A,jj:A[jj]*(1-th)+A[jj+1]*th
        fu=val(Q['fu'][i],j);fv=val(Q['fv'][i],j);r=val(Q['r'][i],j);fp=fu/fv
        fuu=(Q['fu'][i+1]-Q['fu'][i-1])/(2*h);fvv=np.gradient(Q['fv'][i],h)
        Xu=val(fuu,j)/fu-val(Q['wu'][i],j);Xv=val(fvv,j)/fv-val(Q['wv'][i],j)
        out.append((-2*r*fu*(Xu-fp*Xv), s[j]+th*h-s[i]-np.pi, s[i]))
    return out
for eps in (1e-9,.004,.002):
    for n_,(E,j,u) in enumerate(run(eps)):
        if eps<1e-6: base=globals().setdefault('base',[]);base.append((E,j));print('baseline',E,j);continue
        E-=base[n_][0];j-=base[n_][1]; print('ord',ORD,'eps',eps,'u %.3f'%u,'E/eps^2=%.3f'%(E/eps**2),'E/eps=%.4f'%(E/eps),' (f-u-pi)/eps=%.4f'%(j/eps),'-2pi cos2u=%.4f'%(-2*np.pi*np.cos(2*u)))
