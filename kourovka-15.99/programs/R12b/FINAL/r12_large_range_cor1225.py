"""Outward Decimal arithmetic for uniform corrected major/minor large-sieve range.
Analytic derivation and proof of monotonicity are in companion R12-review.
Uses corrected calr3 2301f04 PointwiseBound and LSQuot6, Platt finite checks.
"""
from r12_interval_arithmetic import I,mx,mn,D
from decimal import getcontext
from math import prod
getcontext().prec=40
K=I('213.221');r0=D(300000);N0=I(12*(2*10**35-9410)+1499);L0=N0.log();R0=L0.pow(I('3.5'));X0=I('.12')*N0/969;X4=I('.25')*N0/136
Q0=205*R0;Q=(X4/60).sqrt();assert (Q/Q0).l>D(20000);assert (I('.6')*(2*Q).log()-(2*Q0).log()).l>0
print('sieve condition at N0',Q/Q0,'rho',(2*Q0).log()/(2*Q).log())
Z=lambda t:I('1.782')*(t/2).log().log()+I('2.507')/(t/2).log().log()
Ru=lambda t:I('.27125')*(1+(4*t).log()/(2*(I(27)/I('2.004')).log())).log()+I('.41415')
A=lambda t,R:(R*t.log()+I('.8764'))*Z(t).sqrt()+I('2.526')
B=lambda t:2*(Z(t)*(I('3.25')*t.log()+I('7.82'))+I('13.66')*t.log()+I('37.55'))
h=lambda x:I('.276')*x.pow(-I(1)/6)*x.log().pow(I('1.5'))+1234*x.pow(-I(1)/3)*x.log()
V=I('.01');L1=I('1.253314');tr=4*I(2).log()*I('1.03883');Xfloor=I('2.16e20')
H0=(I('3.8')*(V*X0).pow(-I(1)/6)+h(V*X0))*R0
Mhalf=I('1.054');Mone=I('1.134') # analytic: 1+(1/(3-p)-1/3)/L1 upper
mhalf=V.pow(I('2.5'))/(I('2.5')*L1);mone=V*V/(2*L1)
small_h=R0*((I('.276')*X0.log().pow(I('1.5'))+I('3.8'))*X0.pow(-I(1)/6)*V.pow(3-I(1)/6)/((3-I(1)/6)*L1)+1234*X0.log()*X0.pow(-I(1)/3)*V.pow(3-I(1)/3)/((3-I(1)/3)*L1))
small_cub=tr*(I(300).pow(3)+(Xfloor*R0/X0).pow(3))/(3*L1)
# bound R_{x,t} when v>=.01, t<=10r and r<=R1(N); monotonic in N along t<=10R1(N).
def cap(r):
 t=10*mn(r,R0);return I('.27125')*(1+(4*t).log()/(2*(9*(V*X0).pow(I(1)/3)/(I('2.004')*t)).log())).log()+I('.41415')+I('.001')
assert (9*(V*X0).pow(I(1)/3)/(I('2.004')*10*R0)).log().l>D(6)
# All coefficients monotone; eps nonincreasing for r>=r0 and decays >= r^-0.2 for r>=R0 (see review).
def eps(r):
 r=I(r);a=mx(A(r,cap(r)),A(10*r,Ru(10*r))/I(10).sqrt());b=mx(B(r),B(10*r)/10)
 return Mhalf*a/r.sqrt()+Mone*b/r+H0/mx(r,R0)+mhalf*A(r,Ru(r))/r.sqrt()+mone*B(r)/r+small_h/r+small_cub/r.pow(3)+I('1e-12')/r
kap=(X4.log()+I('.4'))/(X4.log()/2-I(15).log()/2+I('1.33258'))*I('1.00001')
def Lc(r):return ((410*I(r)).log()+2)*kap
E=lambda r:eps(r).pow(3)
rr=r0;inter=E(rr)*Lc(rr)
print('r0 epsilon',eps(rr),'L(r0)',Lc(rr),'base',K*inter)
# Increasing rational/decimal endpoints: exact enough for proof, use actual stored next endpoint.
for ix in range(1000):
 new=(rr*D('1.02'));assert new>rr
 inter=inter+E(rr)*(Lc(new)-Lc(rr));rr=new
# from derivative bound, E(r) <= E(rr)*(r/rr)^(-.6) for r>=rr>R0; L' = kap/r.
assert rr>R0.h
inter=inter+E(rr)*kap/I('.6')
far=E(R0.l)*(L0+I('.4'))
print('inter upper', (K*inter).h,'far upper',(K*far).h,'last radius',rr)
answer=K*(inter+far);print('RANGE k>=2e35 ratio upper',answer.h)
assert answer.h<D('.975020');print('PASS (other errors <=0.012 uniform)')

