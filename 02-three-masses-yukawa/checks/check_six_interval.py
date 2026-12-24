"""Interval (Krawczyk) proof of six points of zero force for alpha=10^6, mu=1.  Potential V=-sum m(1+alpha e^{-r})/r."""
import sys,re,json
from mpmath import mp,iv,mpf
mp.dps=40;iv.dps=40
D=json.load(open('six_example.json'));AL=D['alpha'];A=[tuple(p) for p in D['positions']];M=D['masses'];Z=D['zeros']
def F(m,x,y):
    a=[m.mpf(0)]*5
    for (p,q),w in zip(A,M):
        X=m.mpf(p)-x;Y=m.mpf(q)-y;w=m.mpf(w);r2=X**2+Y**2;r=m.sqrt(r2);e=AL*m.exp(-r)
        g=(1+e*(1+r))/(r2*r);k=3*g/r2+e/(r2*r)
        a[0]+=w*g*X;a[1]+=w*g*Y;a[2]+=w*(k*X**2-g);a[3]+=w*k*X*Y;a[4]+=w*(k*Y**2-g)
    return a
ok=0;boxes=[]
for x,y in Z:
    x,y=mpf(x),mpf(y)
    for _ in range(8):
        f=F(mp,x,y);d=f[2]*f[4]-f[3]**2;x-=(f[4]*f[0]-f[3]*f[1])/d;y-=(f[2]*f[1]-f[3]*f[0])/d
    f=F(mp,x,y);d=f[2]*f[4]-f[3]**2;Y=[[f[4]/d,-f[3]/d],[-f[3]/d,f[2]/d]];r=mpf(10)**-9
    X=[iv.mpf([x-r,x+r]),iv.mpf([y-r,y+r])];J=F(iv,*X);J=[[J[2],J[3]],[J[3],J[4]]];f0=F(iv,iv.mpf(x),iv.mpf(y));good=True
    for i,c in enumerate((x,y)):
        K=iv.mpf(c)-sum(iv.mpf(Y[i][j])*f0[j] for j in range(2))+sum(((1 if i==j else 0)-sum(iv.mpf(Y[i][l])*J[l][j] for l in range(2)))*iv.mpf([-r,r]) for j in range(2))
        good&=bool(K.a>c-r and K.b<c+r)
    det=J[0][0]*J[1][1]-J[0][1]**2;kind='saddle' if det.b<0 else 'local maximum of V' if det.a>0 else '?'
    print(mp.nstr(x,12),mp.nstr(y,12),'unique zero in box:',good,kind);ok+=good and kind!='?';boxes.append((x,y))
sep=min(mp.hypot(a[0]-b[0],a[1]-b[1]) for i,a in enumerate(boxes) for b in boxes[:i]);print('verified',ok,'smallest distance',mp.nstr(sep,5))
