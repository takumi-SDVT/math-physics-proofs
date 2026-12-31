"""Outward interval upper bounds for exclusions; analytic estimates in companion proof."""
from r12_interval_arithmetic import I,D
N=I(12*(2*10**24-9410)+1499)
L1=I('1.253314'); SJ=I('.09264')*I('1.54'); x=[N*I(w)/c for w,c in zip(['.12','.07','.25','.25','.07'],[969,152,38,136,204])]
U=[I('1.01')*L1*z for z in x]; sup=[I('1.42'),I('1.42'),I('.736'),I('.736'),I('1.42')]
logN=N.log()
def fix(excluded):
 return next(e for e in [2,3,0,1,4] if e not in excluded)
def normalize(v,restricted):
 e=fix(restricted); rem=[i for i in range(5) if i not in restricted and i!=e]
 value=N*v*sup[e]*logN/(SJ*L1*x[e])
 for i in restricted:value=value/(L1*x[i])
 for i in rem:value=value*I('1.01')
 return value
pp=I(0);small=I(0);equal=I(0);cross=I(0)
for i in range(5):
 pp=pp+normalize(I('1.4262')*10*x[i].sqrt(),[i])
 small=small+normalize(19*I(19).log()*16*(19/x[i]).pow(2),[i])
 for j in range(5):
  if i==j:continue
  if i<j:equal=equal+normalize(U[i]*sup[j]*logN,[i,j])
  # Sum p<=N of log(p)*eta_i(p/Xi)/p <= sup_i*1.01624*(1+ln N).
  v=logN*(L1*x[j]*sup[i]*I('1.01624')*(1+logN)+2*sup[j]*U[i])
  cross=cross+normalize(v,[i,j])
for name,value in [('prime powers',pp),('small',small),('equal',equal),('cross',cross)]:
 print(name,value)
total=pp+small+equal+cross;print('TOTAL',total);assert total.h<D('.00004')
