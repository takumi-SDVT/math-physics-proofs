"""Stage 8, N=5: X_k = p(K)/q(K), K=k^2, exactly.  (1) the formula at 320 rational points of the conic j^2-20k^2=5
(a proof, because both sides are rational functions of the slope t and the difference has numerator degree <= 232, see returning_spherical.md, 6.4);
(2) the direct computation (other program) at (k,j)=(19,85); (3) X-W2 has no zero for K>=361."""
import sys;from multiprocessing import Pool;from flint import fmpq,fmpq_poly
import stage8_symbolic as xk
q=fmpq_poly([0,1])*fmpq_poly([1,20])*fmpq_poly([-1,4])*fmpq_poly([361,-1160,400])*fmpq_poly([121,-4640,6400])
p=fmpq_poly([5083507418,-40506556863,533612622700,1649933737200,-21952220600000,31586266880000,-16858112000000,6315008000000])*fmpq(-1,5603328000000)*204800000
f=lambda P,x:P(x)
def one(a):
    t=fmpq(a,2)+40 if a%2 else fmpq(-a,2)-40
    s=(40-10*t)/(t*t-20);j=5+t*s;k=1+s
    try:return a,xk.run(j,k)*q(k*k)==p(k*k)
    except AssertionError as e:return a,str(e)
if __name__=='__main__':
    with Pool(4) as P:R=P.map(one,range(1,321),chunksize=8)
    print('points where the formula holds:',sum(r[1] is True for r in R),'of',len(R),[r for r in R if r[1] is not True][:5])
    X=p(fmpq(361))/q(fmpq(361));print('X_19 =',X);W=xk.BG[3];print('W2 =',W)
    h=p-W*q;g=h(fmpq_poly([361,1]));print('coefficients of (p-W2 q)(361+u):',[int(c.p>0)-int(c.p<0) for c in g.coeffs()],' q:',[int(c.p>0)-int(c.p<0) for c in q(fmpq_poly([361,1])).coeffs()])
    lim=p[7]/q[7];print('limit K->inf:',lim,'= -2 W0 L2, L2 =',-lim/40,' W2-limit =',W-lim)
    for K in(361,341**2,6119**2):x=p(fmpq(K))/q(fmpq(K))-lim;print(K,'K*(X-limit) =',int((x*K).p)/int((x*K).q))
    # smallest k from which it holds, integers >=2
    print('zeros among k=1..1000:',[k for k in range(1,1000) if h(fmpq(k*k))==0])
