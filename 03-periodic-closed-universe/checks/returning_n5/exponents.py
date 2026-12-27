"""Exponent budget of the iteration (returning_spherical.md, Section 7): minima over n<=60, floors included."""
import math
m={k:(9e9,0) for k in 'abcdefgh'}
for n in range(61):
    x=1.25**n;N=math.floor(125*(n+1)**2*x);M=1+math.floor(math.log10((N+1)/19))   # N_n may be raised by one
    l=1.35+2*M+.1*x;r=l-1.25;b=14*x-l;p=13.25 if n==0 else 9*1.25**(n-1)
    v=dict(a=7*x-3-l,b=p-r-3,c=b-.25-9*x,d=2*b-17.5*x,e=b+9.4*x-17.5*x,f=b+.25+9*x-17.5*x,g=.995*.0759*N/(n+1)**2-9.4*x,h=x-l if n>=30 else 9)
    for k in v:m[k]=min(m[k],(round(v[k],3),n))
print(m);print('sum rho/Lambda',.0759*math.pi**2/6,'<1/8')
n=61;print('l_n bound <= x_n at n=61:',6+4*math.log10(n+1)+.2*n+.1*1.25**n,'<=',1.25**n)
