# Independent check of the formulas of two_scalars.md, Section 4 (our own derivation route).
# 1. Strand PDE: on a surface u=S(x,z) with du=2p.dphi and p^2/2-V=k u^2, S solves |grad S|^2/8-k S^2=V.
#    With S=W+g, W=w+l z^2: g_x=2F, F=sqrt(EW^2+Psi)-EW, P=g_z/2, N=l z+P. Derive R'=P_zz-type equation from this PDE by series jets.
import sympy as sp, random
x,z,k,g,P,R,gzzz=sp.symbols('x z k g P R g3')
w,l,q=sp.Function('w')(x),sp.Function('l')(x),sp.Function('q')(x,z)
G=sp.Function('G')(x,z)
W=w+l*z**2; ka=4*k
V=(sp.diff(W,x)**2+sp.diff(W,z)**2)/8-k*W**2+q
S=W+G
# solve the PDE for S_x>0
EW=sp.diff(W,x)/2
Sx=2*sp.sqrt(2*V+2*k*S**2-(sp.diff(S,z)/2)**2)      # E=S_x/2
Gx=Sx-sp.diff(W,x)
E=Sx/2; pz=sp.diff(S,z)/2; u=S
Pf=sp.diff(G,z)/2; Rf=sp.diff(G,z,2)/2
def along(f): # d/dy along the flow, G_x eliminated by the PDE
    a=sp.diff(f,x)
    a=a.subs({sp.Derivative(G,x,(z,2)):sp.diff(Gx,z,2),sp.Derivative(G,(z,2),x):sp.diff(Gx,z,2)})
    a=a.subs({sp.Derivative(G,x,z):sp.diff(Gx,z),sp.Derivative(G,z,x):sp.diff(Gx,z)}).subs(sp.Derivative(G,x),Gx)
    return E*a+pz*sp.diff(f,z)
F=E-EW; N=l*z+Pf; Y=ka*l*z*G+sp.diff(q,z)-l*Pf; lx=sp.diff(l,x); Z=EW*lx*z+Y
rhsP=(ka*u-l)*Pf+ka*l*z*G+sp.diff(q,z)-lx*z*F
rhsg=ka*W*G+ka*G**2/2+2*q+Pf**2+F**2
eR=(ka*l*G-lx*F+lx**2*z**2-Z**2/E**2+2*Rf*Z*N/E**2-Rf**2*N**2/E**2+4*Pf*(ka*l*z-ka*u*Z/(2*E**2))+2*ka*u*Pf*Rf*N/E**2+4*Pf**2*(ka/2-ka**2*u**2/(4*E**2)))
rhsR=(ka*u-2*l)*Rf-Rf**2+sp.diff(q,z,2)+eR
random.seed(7)
fw=2+x+sp.sin(x)/9; fl=sp.cos(x)/3+x/5; fq=sp.sin(x*z+z**2)/9+x*z/7; fG=z**2/5+z**3/3+sp.exp(x*z)/8+x**2/6
for name,f,r in (('P',Pf,rhsP),('g',G,rhsg),('R',Rf,rhsR)):
    d=along(f)-r
    d=d.subs(G,fG).subs(q,fq).subs(w,fw).subs(l,fl).doit()
    m=0
    for _ in range(6):
        pt={x:sp.Rational(random.randint(1,30),50),z:sp.Rational(random.randint(-20,20),50),k:sp.Rational(random.randint(1,9),20)}
        val=sp.N(d.subs(pt),40); m=max(m,abs(val))
    print(name,'max residual',sp.N(m,3))
# 2. exponents (units of T) for all M>=13 (M>12 is needed for the entry condition), mu=10M, A=-5M, D=-5, P*=-4.5M ; slack must be >0
M=sp.Symbol('M',positive=True); A=-5*M; D=-5; Ps=sp.Rational(-9,2)*M
c={'ENTRY |P(xi=1)|<P*':Ps-(1+A-D),'P*^2 << A':A-2*Ps,'z^2 << A':A+sp.Rational(88,10)*M,'e^{3.3T}A<<P*':Ps-(A+sp.Rational(33,10)),
 'ends leave [1,2]':(1+(A-D)+1+5*M),'B>1 at xi=2':sp.Rational(9,10)+(A-D)+sp.Rational(5,2)+1+5*M-sp.Rational(1,100),
 'P* term at xi=4 << A':A-(Ps-5*M+1),'ends leave [3,4]':Ps+5*M,'R initial << A':A-(-10*M+sp.Rational(1,10)),
 "G'":5-sp.Rational(9,2),"r'":10-sp.Rational(57,10),'plateau AD':-(sp.Rational(33,10)+D*(M-2))+D}
for n,e in c.items(): print(n,sp.simplify(e),'at M=13:',e.subs(M,13) if hasattr(e,'subs') else e)
