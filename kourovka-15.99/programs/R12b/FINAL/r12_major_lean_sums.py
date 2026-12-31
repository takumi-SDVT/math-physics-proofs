from fractions import Fraction as F
from math import gcd,prod,lcm
C=[969,152,38,136,204];M=[4,6,12,12,4];D=[C[i]*s for i,s in [(0,4),(1,3),(4,4)]]
def factor(n):
 d=2; res={}
 while d*d<=n:
  while n%d==0:n//=d;res[d]=res.get(d,0)+1
  d+=1
 if n>1:res[n]=1
 return res
def phi(n):
 for p in factor(n):n=n//p*(p-1)
 return n
def cj(Q,c,m):
 q=Q//gcd(Q,c);f=factor(q);fm=factor(m)
 if any(a>fm.get(p,1) for p,a in f.items()):return F(0)
 return F(1,phi(m)*prod(p-1 for p in f if p not in fm))
Q=[q for q in range(1,90*max(D)+1) if min(q//gcd(q,d) for d in D)<=90]
arc=sum(phi(q) for q in Q);print('Q set size maxQ arcs',len(Q),max(Q),arc)
assert max(lcm(m,q//gcd(q,c)) for q in Q for c,m in zip(C,M))==36720
assert min(phi(q) for q in range(91,2049))==32
primes=[n for n in range(5,1001) if factor(n)=={n:1} and n not in [17,19]]
lo=F(3,32)*F(255,256)*F(323,324)*prod(F(1)-F(1,(p-1)**4) for p in primes);tail=F(1,3*999**3)
Smin=F('0.09264');Jmin=F('1.54'); assert lo*(1-tail)>Smin
absup=F(3,32)*F(17,16)*F(19,18)*prod(F(1)+F(1,(p-1)**4) for p in primes)/(1-tail)
ms=[(q,phi(q),[cj(q,c,m) for c,m in zip(C,M)]) for q in Q]
absM=sum(ph*prod(a) for _,ph,a in ms);assert (absup-absM)*4/(Smin*Jmin)<F('0.0000006')
# Lean Prop932 upper bounds including AP/imprimitive padding; see r12_major_lean_bound.py. Uniform at k>=2e24.
e=list(map(F,['0.0000060','0.0000088','0.00000250','0.00000340','0.0000086']))
err=sum(ph*(prod(x+y for x,y in zip(a,e))-prod(a)) for _,ph,a in ms)*60/(Smin*Jmin)
print('major bound',float(err),'SS-tail bound',float((absup-absM)*4/(Smin*Jmin)))
assert err<F('0.006072')
for j,lo in [(2,F('6.6916')),(3,F('6.3155'))]:
 d=F(4,C[j])*sum(ph*a[j]**2 for _,ph,a in ms);assert d>lo
 print('Delta main',j+1,float(d))
# by tail Fourier integral and L2 Minkowski, use e constants above and X_j/N=w_j/c_j.
# normalized error^2 = e_j^2 L1^2 * (240*0.25/c_j)*A/||eta_bullet||_2²; use L1²<1.571, norm²>0.6646.
for j,mainlow,target in [(2,F('6.6916'),F('6.6')),(3,F('6.3155'),F('6.2'))]:
 err2=e[j]**2*F('1.571')*F(60,C[j])*arc/F('0.6646'); mm=mainlow*(1-F('0.00000003'))
 # sqrt(mm)-sqrt(err2)>sqrt(target) iff mm>target+err2 and (mm-target-err2)^2>4 target err2
 assert mm>target+err2 and (mm-target-err2)**2>4*target*err2
 print('L2 lower certified',j+1,str(target),'relative squared error',float(err2))
print('PASS major & L2, with rational summation')
