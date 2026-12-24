# Interval check of (H2),(H3) for -0.906<=alpha<=3175, 0<=u<=40 (adaptive bisection, outward rounding by mpmath.iv)
from mpmath import iv, mpf
iv.dps=25
I=iv.mpf
P=lambda u,cs: sum((I(n)/d*u**k for k,(n,d) in enumerate(cs)),I(0))
def A(u): return P(u,[(180,45),(360,45),(360,45),(240,45),(96,45),(21,45),(2,45)])
def B(u): return P(u,[(120,15),(120,15),(60,15),(20,15),(-3,15)])
def A2(u): return P(u,[(6,3),(12,3),(6,3),(1,3)])
def B2(u): return P(u,[(12,3),(12,3),(0,1),(1,3)])
lo=I(-906)/1000; hi=I(3175)
def ok(u,A,B,C):
    a,b=A(u),B(u); E=iv.exp(-u)
    # positive side: b>=0, or no real root, or vertex beyond hi and value at hi >0
    y=hi*E
    pos = b.a>=0 or (b*b-4*a*C).b<0 or ((-b-2*a*y).a>0 and (a*y*y+b*y+C).a>0)
    z=lo*E
    neg = b.b<=0 or (b*b-4*a*C).b<0 or ((b+2*a*z).a>0 and (a*z*z+b*z+C).a>0)
    return pos and neg
def run(A,B,C):
    st=[(mpf(k)/4,mpf(k+1)/4) for k in range(160)]; n=0
    while st:
        x,y=st.pop(); n+=1
        if ok(I([x,y]),A,B,C): continue
        if y-x<mpf(2)**-22: return 'FAIL',x,y
        m=(x+y)/2; st+=[(x,m),(m,y)]
    return 'PASS',n
print('H2',run(A2,B2,I(2))); print('H3',run(A,B,I(4)))
hi=I(31754)/10; print('H3 at alpha<=3175.4 (should fail):',run(A,B,I(4))[0])
