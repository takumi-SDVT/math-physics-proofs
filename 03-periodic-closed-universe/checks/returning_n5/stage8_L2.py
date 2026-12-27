from modes_N import *
from math import comb
N=5;B,A=mode(N);a=[O,A*C];b=[O,B*C];W=[QQ(20)];q=[QQ(1),QQ(0)];solve(2,a,b,W,q,N,None);solve(3,a,b,W,q,N,None)
def four(p):
    d={}
    for (i,j),v in p.terms():
        for r in range(i+1):
            for s in range(j+1):
                key=(i-2*r,j-2*s);d[key]=d.get(key,QQ(0))+v*QQ(comb(i,r)*comb(j,s),2**(i+j))
    return d
b1=four(b[1]);b2=four(b[2]);m=q[2]-2*b2.get((0,0),QQ(0))
for (k,n),v in b1.items(): m+=2*v*b1.get((-k,-n),QQ(0))
# cross term -4 k w u v/(k w+n), summed with n -> -n: k w/(k w+n)+k w/(k w-n)=2W0/(W0-n^2) (k=+-1)
for (k,n),v in b1.items(): m-=4*v*b1.get((-k,-n),QQ(0))*QQ(20,20-n*n)
print('L2 exact',m,m==QQ(6167,218880),float(m),'float formula',slope(N,b,q));print('S =',W[2]/40+m,float(W[2]/40+m))
print('b1',B,'q2',q[2]);print('a2',a[2]);print('b2',b[2])
