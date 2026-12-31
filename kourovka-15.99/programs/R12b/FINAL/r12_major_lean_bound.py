"""Outward bounds from comparator-checked Prop932 at 2301f04178cba29cd64c60633b0798bb71319612.
Use err932N via E0b/E1b/E2b,Vb (or zeta counterpart), with strict upper padding.
"""
from r12_interval_arithmetic import I,D
from math import gcd,lcm
PI=I('3.141592653589793238462643383279502884197','3.141592653589793238462643383279502884198')
L1=I('1.253314')
RB=(-I('.1398')*I('4.4')).exp()
def logB(q,t):
 q,t=I(q),I(t)
 return I(1400).log()+9*q.log()+(q+1).log()+(t+22).log()+10*(I('1.25')*(t+11)).log()
def coefficients(logline,logtail,logzero,Tlo,Thi,d):
 # q=1 uses BPz2<=BP(1,.) and kappa=10<=11.
 Tlo,Thi,d=I(Tlo),I(Thi),I(d)
 ZL=(logline-I('.355').log())/(I(10)/I('2.3')).log()
 Z3=(logtail-I('.355').log())/(I(10)/3).log()
 c3=11*I('4.4')/Tlo/(I(10)/3).log()
 E1=ZL*((2*PI*I('.6647')*2*(Thi+I('3.48'))).sqrt()/I('3.48')+(2*PI*I('.1707')*2*(Thi+I('3.48'))).sqrt())
 E0=112*(logzero-I('.355').log())/(I(10)/3).log()
 # monotone T exp(-.1598 T), T/(pi*d)>=Tlo/(pi*d), and u² exp(-.1065u²) decrease for u>=sqrt(1/.1065).
 EB=I('.892')*Tlo*(-I('.1598')*Tlo).exp()
 u=Tlo/(PI*d);assert u.l>D(4)
 EA=I('.588')*u*u*(-I('.1065')*u*u).exp()
 ra=(-I('1.93')*I('4.4')/(PI*(d+1))).exp()
 E2=EB*(2*Z3/(1-RB)+2*c3/(1-RB).pow(2))+EA*(2*Z3/(1-ra)+2*c3/(1-ra).pow(2))
 theta=I('.28')/(1+d)
 V=112*(2/I(2).log()+I('4.8'))*(237*(2/theta)+I('2.6')*2/(theta*theta))
 return E0,E1,E2,V
N=I(12*(2*10**24-9410)+1499)
C=[969,152,38,136,204]; M=[4,6,12,12,4]; Dn=[3876,456,816]
DD=[q for q in range(1,348841) if min(q//gcd(q,d) for d in Dn)<=90]
ds=[max(lcm(m,q//gcd(q,c)) for q in DD) for c,m in zip(C,M)]
assert ds==[1440,9180,36720,20292,6764]
target=['.0000060','.0000088','.00000250','.00000340','.0000086']
for j,(q,w,c) in enumerate(zip(ds,['.12','.07','.25','.25','.07'],C)):
 T=I(500);d=I(w)*30;X=N*I(w)/c
 # s Mellin over u in [1/4,1], x>=X/4, delta<=d; positive probability eta2(u) du.
 if j in [0,1,4]:X=X/4
 E0,E1,E2,V=coefficients(logB(q,T+I('3.48')),logB(q,T),logB(q,0),T,T,d)
 e=I(q).sqrt()*(E2+E1/X.sqrt()+E0/X+V/(2*PI*X*X.sqrt()))/L1+I('1e-12')
 print('major',j+1,'maxmod',q,'bound',e,'target',target[j])
 assert e.h<D(target[j])
# Global Tool1: choose T=1e8/q, |delta|<=1.2e6/q, q<=300000. Bound q^(1/2) E1 directly, not product of separate maxima.
qmax=I(300000);Tlo=I(10**8)/qmax;dmax=I(1200000)
A=I(10**8)+I('25.48')*qmax; B=I(10**8)+I('14.48')*qmax
# B_q(T+3.48)<=2800 q^10*(T+25.48)*(1.25(T+14.48))^10
# <= 2800*A*(1.25 B)^10 / q, then drop 1/q. Upper bound tail with same constant.
LB=I(2800).log()+A.log()+10*(I('1.25')*B).log()
ZL=(LB-I('.355').log())/(I(10)/I('2.3')).log()
Z3=(LB-I('.355').log())/(I(10)/3).log()
Jprod=I(10**8)+I('3.48')*qmax
E1q=ZL*((2*PI*I('.6647')*2*Jprod).sqrt()/I('3.48')+(2*PI*I('.1707')*2*Jprod).sqrt())
E0=112*(logB(qmax,0)-I('.355').log())/(I(10)/3).log()
c3=11*I('4.4')/Tlo/(I(10)/3).log()
EB=I('.892')*Tlo*(-I('.1598')*Tlo).exp()
u=I(10**8)/(PI*dmax)
EA=I('.588')*u*u*(-I('.1065')*u*u).exp()
RA=(-I('1.93')*I('4.4')/(PI*(dmax+1))).exp()
E2=EB*(2*Z3/(1-RB)+2*c3/(1-RB).pow(2))+EA*(2*Z3/(1-RA)+2*c3/(1-RA).pow(2))
theta=I('.28')/(1+dmax)
V=112*(2/I(2).log()+I('4.8'))*(237*(2/theta)+I('2.6')*2/(theta*theta))
X=N*I('.12')/969/4
e=(qmax.sqrt()*(E2+E0/X+V/(2*PI*X*X.sqrt()))+E1q/X.sqrt())/L1+I('1e-12')
print('tool1 error',e,'cap',I(1)/32+e);assert (I(1)/32+e).h<D('.032')
print('PASS, no signed-zero correction to published paper needed')
