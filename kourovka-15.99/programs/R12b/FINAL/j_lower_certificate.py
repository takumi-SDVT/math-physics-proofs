"""R12 real-space J lower certificate. Decimal 50 digits, explicit downward padding, exact integer convolution.
No use of R12's Fourier quadrature or asserted numerical J.
"""
from decimal import Decimal as D,localcontext, ROUND_FLOOR
import time
N=2000; M=300; SCALE=10**8; BITS=224
with localcontext() as ctx:
 ctx.prec=50
 # L1= sqrt(pi/2) < 1.253315 (known pi<3.141592654). All input rationals exact.
 L=D('1.253315'); PAD=D('1e-25')
 edges=[D(i)/N for i in range(N+1)]
 u=[D(1)/4+D(3)*i/(4*M) for i in range(M+1)]
 l2=D(2).ln()
 F=lambda u: 2*((4*u).ln())**2 if u<=D('.5') else 4*l2*l2-2*u.ln()**2
 Fs=list(map(F,u)); weights=[max(D(0),Fs[j+1]-Fs[j]-PAD) for j in range(M)]
 def f(t):
  s=t*t
  return max(D(0),s*(-s/2).exp()-PAD)
 def floor_pos(x):return max(0,int(((x-PAD)*SCALE).to_integral_value(rounding=ROUND_FLOOR)))
 def star(w):
  wi=1/w; denominv=[wi/x for x in u]; res=[]
  for i in range(N):
   total=D(0)
   for j in range(M):
    lo=edges[i]*denominv[j+1];hi=edges[i+1]*denominv[j]
    total+=weights[j]*min(f(lo),f(hi))
   res.append(floor_pos(total/(w*L)))
  return res
 def bullet(w):return [floor_pos(min(f(edges[i]/w),f(edges[i+1]/w))/(w*L)) for i in range(N)]
 start=time.monotonic();a=star(D('.12'));print('a',time.monotonic()-start,flush=True)
 b=star(D('.07'));print('b',time.monotonic()-start,flush=True);c=bullet(D('.25'))
 # all convolution coefficients < product of sum of inputs, < 2**BITS
 assert sum(a)*sum(b)**2*sum(c)**2 < (1<<BITS)
 pack=lambda v: int.from_bytes(b''.join(i.to_bytes(BITS//8,'little') for i in v),'little')
 co=pack(a)*pack(b)**2*pack(c)**2
 vals=[(co>>(BITS*(N-r)))&((1<<BITS)-1) for r in [1,2,3,4]]
 num=sum(x*y for x,y in zip(vals,[1,11,11,1]));den=24*N**4*SCALE**5
 print('coefficients',vals);print('numerator',num,'denominator',den);print('J_CERT_LOWER',D(num)/den);assert num*100>154*den;print('PASS J>1.54; seconds',time.monotonic()-start)
