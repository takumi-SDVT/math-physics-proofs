"""Exponent budget for N=4 (changes of RS 7): low resonances cost eta^-1 each; minima over n<=60."""
import math
res=[1,2];a=[1,2]
# members of R_4: n^2-11k^2=5, two classes, unit (10,3): k -> 10k+3n
S=set()
for n0,k0 in((4,1),(4,-1),(7,2),(7,-2)):
    n,k=n0,k0
    for _ in range(40):
        S.add(abs(k)); n,k=10*n+33*k,10*k+3*n
R=sorted(x for x in S if x>1);print('R_4:',R[:9])
print('growth: max over N of #(R,N) - 1.55*log10(N):',max((i+1)-1.55*math.log10(x) for i,x in enumerate(R[:60])))
m={}
for n in range(61):
    x=1.25**n;N=math.floor(125*(n+1)**2*x)+1;e=sum(1 for z in R if z<=N)
    r=e+.1*x+.35;l=r+.5;b=14*x-l;p=13.5 if n==0 else 8.9*1.25**(n-1)
    v=dict(lip=7*x-2-l,tangent=p-r-2,Znext=b-.5-8.9*x,quad=2*b-17.5*x,tail=b+9.4*x-17.5*x,sZ=b+.5+8.9*x-17.5*x,width=.995*.0759*N/(n+1)**2-9.4*x,lipM=7*x+1-r-2,small=x-l if n>=30 else 9)
    for k in v:m[k]=min(m.get(k,(9e9,0)),(round(v[k],3),n))
print(m)
# weights of the formal solution: o(k) >= 0.45k ; order needed
for M in(31,32,33):print(M,'error exponent wide strip',(M+1)*(1-.25*11/5),'harmonics <=',M*11/5)
# check the weights by propagation: o(k)=min order at which harmonic k can occur
INF=99;K=90;o=[INF]*(K+1);o[1]=1;o[2]=1
def forced(k,o):  # minimal order of products of >=2 factors (signed harmonics) giving k, k itself excluded as a factor with a static partner
    return None
w=lambda k:o[k]
# closure: iterate o(k)=min over splits k=a+b or a-b, two factors (order adds); division by eps at 2(already),22,41
o=[2]+[1,1]+[INF]*(K-2)
for _ in range(60):
    for k in range(3,K+1):
        best=min([o[a]+o[abs(k-a)] for a in range(1,K+1) if abs(k-a)<=K and a!=k and abs(k-a)!=k])
        val=best-1 if k in(22,41) else best
        o[k]=min(o[k],val)
print('o(22),o(41),o(44),o(63):',o[22],o[41],o[44],o[63],' min o(k)/k:',min((o[k]/k,k) for k in range(1,K+1)))
