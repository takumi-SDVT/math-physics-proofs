"""For odd N: the three finite conditions of the return theorem.  (A) alpha_2 != 0: S=W_2/(2W_0)+L_2, L_2 exact (mean over a light ray, cross term included);
(B) first resonance k_1 (exact Pell search by classes); (C) sign of R_N(K)-W_2 for all K>=k_1^2: all coefficients in u, K=k_1^2+u, of numerator and denominator."""
import sys
from math import isqrt,comb
import resonance_N as RN, stage8_N as S
from flint import fmpq,fmpq_poly
def pell(D):                      # smallest a,b: a^2-D b^2=1
    m,d,a=0,1,isqrt(D);a0=a;h0,h,k0,k=1,a,0,1
    while h*h-D*k*k!=1:
        m=d*a-m;d=(D-m*m)//d;a=(a0+m)//d;h0,h=h,a*h+h0;k0,k=k,a*k+k0
    return h,k
def resonances(N,cnt=4):
    """all k>1 with W0k^2+5 square: classes by brute force up to the bound sqrt(5(a+1)/2/W0)... (Nagell), then the unit"""
    D=N*N-5;a,b=pell(D);bound=isqrt(int(5*(a+1)//(2*D)))+2 if a<10**22 else None
    if bound is None or bound>3*10**7: return None,(a,b)
    fund=[(isqrt(D*k*k+5),k) for k in range(0,bound+1) if isqrt(D*k*k+5)**2==D*k*k+5]
    out=set()
    for n,k in fund:
        for s in(1,-1):
            x,y=s*n,k
            for _ in range(cnt): out.add(abs(y)) ;x,y=x*a+D*y*b,x*b+y*a
    return sorted(z for z in out if z>1)[:cnt],(a,b)
if __name__=='__main__':
    from sympy import QQ
    for N in map(int,sys.argv[1:]):
        _,p,q,W=RN.main(N);W0=N*N-5
        # exact L2 from the background polynomials
        M=S.M;B,A=M.mode(N);a=[M.O,A*M.C];b=[M.O,B*M.C];w=[QQ(W0)];qq=[QQ(1),QQ(0)]
        M.solve(2,a,b,w,qq,N,None)
        def four(P):
            d={}
            for (i,j),v in P.terms():
                for r in range(i+1):
                    for s in range(j+1):
                        key=(i-2*r,j-2*s);d[key]=d.get(key,QQ(0))+v*QQ(comb(i,r)*comb(j,s),2**(i+j))
            return d
        b1,b2=four(b[1]),four(b[2]);m=qq[2]-2*b2.get((0,0),QQ(0))
        for (k,n),v in b1.items(): m+=2*v*b1.get((-k,-n),QQ(0))-4*v*b1.get((-k,-n),QQ(0))*QQ(W0,W0-n*n)
        L=fmpq(int(m.numerator),int(m.denominator));d=p.degree()
        SS=W/(2*W0)+L;res,unit=resonances(N)
        print(f'  L_2={float(int(L.p)/int(L.q)):.6g}  limit R = -2W0L_2 exactly: {p[d]/q[d]==-2*W0*L}  S=alpha_2/alpha_0={SS} = {int(SS.p)/int(SS.q):.6g}')
        print('  resonances k>1:',res,' unit',unit if len(str(unit))<60 else '(large)')
        K1=(res[0] if res else 19)**2 if res else 19**2
        sh=fmpq_poly([K1,1]);num=(p-W*q)(sh).coeffs();den=q(sh).coeffs()
        sg=lambda c:{(x>0)-(x<0) for x in c}
        print(f'  K>=K1={K1}: signs of coefficients of p-W_2q: {sg(num)}, of q: {sg(den)}',flush=True)
