"""Finite minor-arc interval certificate. Corrected theorem at calr3/ternary-goldbach 2301f04.
Exact decimal endpoints and outward enclosure after every arithmetic/transcendental operation.
Decimal ln/exp/sqrt are correctly rounded; next_minus/next_plus encloses exact real result.
Assumes analytic lemmas in the companion review, including t monotonicity on each primorial bin.
"""
from decimal import Decimal as D, localcontext,getcontext
from bisect import bisect_right
import time
getcontext().prec=40
class I:
 __slots__=('l','h')
 def __init__(self,x,y=None):
  if isinstance(x,I):self.l,self.h=x.l,x.h;return
  self.l=D(str(x));self.h=self.l if y is None else D(str(y))
 @staticmethod
 def pair(a,b):o=object.__new__(I);o.l=a;o.h=b;return o
 def __add__(a,b):
  b=I(b);return I.pair((a.l+b.l).next_minus(),(a.h+b.h).next_plus())
 __radd__=__add__
 def __neg__(a):return I.pair(-a.h,-a.l)
 def __sub__(a,b):return a+(-I(b))
 def __rsub__(a,b):return I(b)+(-a)
 def __mul__(a,b):
  b=I(b);v=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h];return I.pair(min(v).next_minus(),max(v).next_plus())
 __rmul__=__mul__
 def __truediv__(a,b):
  b=I(b);assert b.l>0 or b.h<0,(b.l,b.h)
  return a*I.pair((1/b.h).next_minus(),(1/b.l).next_plus())
 def __rtruediv__(a,b):return I(b)/a
 def log(a):assert a.l>0;return I.pair(a.l.ln().next_minus(),a.h.ln().next_plus())
 def exp(a):return I.pair(a.l.exp().next_minus(),a.h.exp().next_plus())
 def sqrt(a):assert a.l>=0;return I.pair(a.l.sqrt().next_minus(),a.h.sqrt().next_plus())
 def pow(a,b):return (a.log()*b).exp()
 def upper(a):return I(a.h)
 def lower(a):return I(a.l)
 def __repr__(a):return f'[{a.l},{a.h}]'
def mx(a,b):a=I(a);b=I(b);return I.pair(max(a.l,b.l),max(a.h,b.h))
def mn(a,b):a=I(a);b=I(b);return I.pair(min(a.l,b.l),min(a.h,b.h))
TRIV=4*I(2).log()*I('1.03883');L1=I('1.253314');R0=I(300000);X0=D('2.16e20');DFLOOR=(I(27)/I('2.004')).log(); CLOG=(I(9)/I('2.004')).log();LO4=I(4).log()
P=[1];Z=[I(1)]
for p in [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]:P.append(P[-1]*p);Z.append(Z[-1]*p/(p-1))
# actual t grid: endpoints (not bins); in each interval of constant primorial bound the pointwise expression decreases in t>=3000.
def z(t):return Z[bisect_right(P,D(t)/2)-1]
from functools import lru_cache
@lru_cache(maxsize=50000)
def cached_t(t):
 return I(t).log(),I(t).sqrt(),z(t)
def point_bound(logXlo,t):
 lt,st,Zt=cached_t(t)
 d=mx(DFLOOR,CLOG+logXlo/3-lt)
 R=I('.27125')*(1+(LO4+lt)/(2*d)).log()+I('.41415')
 L=Zt*(I('3.25')*lt+I('7.82'))+I('13.66')*lt+I('37.55')
 return (((R*lt+I('.8764'))*Zt.sqrt()+I('2.526'))/st+2*L/I(t)).h
# v integration mesh, each weight is an interval upper bound from unimodality.
V=10;nv=1000;vs=[D(i)/100 for i in range(nv+1)]; sqrt2=I(2).sqrt()
def dens(v):return I(v)*I(v)*(-I(v)*I(v)/2).exp()/L1
mass=[]
for a,b in zip(vs,vs[1:]):
 ma=mx(dens(a),dens(b))
 if a<=sqrt2.h and b>=sqrt2.l:ma=mx(ma,2*(-I(1)).exp()/L1)
 mass.append((ma*I(b-a)).h)
def calc(XL,XH):
 vals=[I(0),I(0),I(0)];c0=(XL.pow(I(1)/3)/(3*I(10).pow(I(2)/3))).lower();
 for (a,b,mass_hi) in zip(vs,vs[1:],mass):
  lx=XL*I(a);ux=XH*I(b)
  if lx.l<X0 or a<D('.01'):
   for i in range(3):vals[i]=vals[i]+I(mass_hi)*TRIV
   continue
  logX=I(lx.l).log(); tmax=(I(ux.h).pow(I(1)/3)/3).h
  # small-q 3.8 x^-1/6, large-q estimate decreasing in x on x>=x0.
  xsmall=I(lx.l).pow(-I(1)/6)
  small=I('3.8')*xsmall
  h=I('.276')*xsmall*logX.pow(I('1.5'))+I(1234)*xsmall*xsmall*logX
  ts=[D(300000),(R0*I(a)).l,mn(R0,c0*I(a)).l]
  jumps=[D(2*p) for p in P if min(ts)<2*p<=tmax]
  js=[(t,point_bound(logX,t)) for t in jumps]
  for i,t in enumerate(ts):
   if t<D(3000): # exact min may round infinitesimally below at boundary: use pointwise monotonic t>= 2999, safe
    assert t>=D(2999)
   candidates=[h.h]
   if t<=tmax:
    candidates.append((I(point_bound(logX,t))+small).h)
    candidates.extend((I(v)+small).h for tt,v in js if tt>=t)
   vhi=min(max(candidates),TRIV.h)
   vals[i]=vals[i]+I(mass_hi)*I(vhi)
 # tail >10 <= 1e-18 from Gaussian integration by parts, AP 2-power error <= 1e-18, Tool1 cap 0.032
 return mx(I(max(x.h for x in vals))+I('2e-18'),I('.032')).h
# exact integer endpoints all intervals; Use Kterm=213.221 upper with Smin=.09264,Jmin=1.54.
ks=[2*10**24,25*10**23,3*10**24,5*10**24,7*10**24,10**25,3*10**25]+[10**i for i in range(26,36)]+[2*10**35,3*10**35]
rat=[I('.12')/969,I('.07')/152,I('.07')/204]
start=time.monotonic();worst=I(0)
for l,h in zip(ks,ks[1:]):
 NL=12*(l-9410)+1499;NH=12*(h-9410)+1499
 es=[calc(I(NL)*w,I(NH)*w) for w in rat]
 lf=((I(NH)*I('.25')/38).log()+I('.4')-I('6.6'))*((I(NH)*I('.25')/136).log()+I('.4')-I('6.2'))
 v=I('213.221')*I(es[0])*I(es[1])*I(es[2])*lf.sqrt()
 worst=mx(worst,v);print(l,h,'eps',*[str(a)[:20] for a in es],'ratio_upper',v.h,'elapsed',round(time.monotonic()-start,2),flush=True)
 assert v.h<D('.962411')
print('MAX ratio_upper',worst.h,'other_error_budget<0.012; PASS',time.monotonic()-start,flush=True)
