# jets as free symbols: verify C_u=0, (r C')_v=0, (M-Mh)_v, M_v formula, identity (5)
from sympy import *
r,ru,rv,rvv,ruu,w,wu,wv,fu,fv,f,c,M,fuu,Cc,Cp=symbols('r ru rv rvv ruu w wu wv fu fv f c M fuu Cc Cp')
E=exp(w);H=E*M/r**3
ruv=-r*(H-E/2);wuv=2*H-2*fu*fv;fuv=-(ru*fv+rv*fu)/r
Mv=r**2*(rv/2-ru*exp(-w)*fv**2)
# d/dv of H with M_v
Hv=wv*H+E*Mv/r**3-3*H*rv/r
rvvu=-rv*(H-E/2)-r*(Hv-wv*E/2)
Cu=rvvu-wuv*rv-wv*ruv+ru*fv**2+2*r*fv*fuv
print('C_u =',simplify(expand(Cu)))
rvv_=wv*rv-r*fv**2+Cc
Mh=exp(-w)*r*(ru*rv+E/4)
Mhv=diff(Mh,w)*wv+diff(Mh,r)*rv+diff(Mh,ru)*ruv+diff(Mh,rv)*rvv_
print('(M-Mh)_v check',simplify(expand(Mv-Mhv-(rv/r)*(M-Mh)+r*ru*exp(-w)*Cc)))
# now H algebraic, u-constraint
Ha=(ru*rv+E/4)/r**2;ruva=-r*(Ha-E/2)
ruu_=wu*ru-r*fu**2+Cp
Hu=diff(Ha,w)*wu+diff(Ha,r)*ru+diff(Ha,ru)*ruu_+diff(Ha,rv)*ruva
ruuv=-ru*(Ha-E/2)-r*(Hu-wu*E/2)
wuva=2*Ha-2*fu*fv
Cpv=ruuv-wuva*ru-wu*ruva+rv*fu**2+2*r*fu*fuv
print("C'_v+(rv/r)C' =",simplify(expand(Cpv+rv/r*Cp)))
Mha=exp(-w)*r**3*Ha
Mu=diff(Mha,w)*wu+diff(Mha,r)*ru+diff(Mha,ru)*ruu_.subs(Cp,0)+diff(Mha,rv)*ruva
print('M_u',simplify(expand(Mu-(r**2*ru/2-r**2*rv*exp(-w)*fu**2))))
# (5): v-derivative of  r fuu +2 ru fu + ruu (f-c) - Z , Z_v = ruuv (f-c)+ruv fu
ruvg,ruuvg=symbols('ruvg ruuvg')
# (r fuv)_u = r_u fuv + r fuuv = -(ruu fv + ru fuv + ruvg fu + rv fuu)
rfuuv=-(ruu*fv+ru*fuv+ruvg*fu+rv*fuu)-ru*fuv
print('(5)',simplify(rv*fuu+rfuuv+2*(ruvg*fu+ru*fuv)+ruuvg*(f-c)+ruu*fv-(ruuvg*(f-c)+ruvg*fu)))
