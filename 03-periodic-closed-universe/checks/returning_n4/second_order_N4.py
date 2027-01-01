"""N=4 (c^3 cos tau) + N=7 mode (cos 2tau) at 1:2: explicit second order, exact.
b_1=al*c^3 C+be*P7*(2C^2-1), W_1=(21/32)be, al^2=(3/40)be^2.  Two rational systems: coefficient of al*be and of be^2."""
import sys;sys.path.insert(0,'../returning_n5')
import modes_N as M
from sympy import QQ
from sympy.polys.matrices import DomainMatrix
B4,A4=M.mode(4);B7,A7=M.mode(7);C,c,O=M.C,M.c,M.O
def E2(al,be,W1,a2=O,b2=O,q2=QQ(0)):
    a1=al*A4*C+be*A7*(2*C**2-1);b1=al*B4*C+be*B7*(2*C**2-1)
    E=M.eqs([O,a1,a2],[O,b1,b2],[QQ(11),W1],[QQ(1),QQ(0),q2],2);return E
def vec(E,n=2): return {(k,m):v for k,f in enumerate(E) for m,v in (f[n] if len(f)>n else O).terms() if v}
def comb(*t):
    d={}
    for co,v in t:
        for k,x in v.items(): d[k]=d.get(k,QQ(0))+co*x
    return {k:x for k,x in d.items() if x}
o,z0=QQ(1),QQ(0)
aa=vec(E2(o,z0,z0));bb=vec(E2(z0,o,z0));ab=comb((o,vec(E2(o,o,z0))),(-o,aa),(-o,bb))
wa=comb((o,vec(E2(o,z0,o))),(-o,aa));wb=comb((o,vec(E2(z0,o,o))),(-o,bb));s=QQ(21,32)
S_ab=comb((o,ab),(s,wa));S_bb=comb((o,bb),(s,wb),(QQ(3,40),aa))
def lin(a2,b2,q2): return vec(E2(z0,z0,z0,a2,b2,q2))
def solve(S,mons,withq):
    cols=[];nm=[]
    for m in mons: cols+=[lin(m,O,z0),lin(O,m,z0)];nm+=[('a',m),('b',m)]
    if withq: cols.append(lin(O,O,o));nm.append(('q',None))
    ks=sorted(set(S).union(*cols),key=str)
    rr,piv=DomainMatrix([[x.get(k,z0) for x in cols]+[-S.get(k,z0)] for k in ks],(len(ks),len(cols)+1),QQ).rref()
    assert len(cols) not in piv,'unsolvable'
    a2=b2=O;q2=z0
    for r,p in enumerate(piv):
        v=rr[r,len(cols)].element
        if nm[p][0]=='a':a2=a2+v*nm[p][1]
        elif nm[p][0]=='b':b2=b2+v*nm[p][1]
        else:q2=v
    res=comb((o,S),(o,lin(a2,b2,q2)));print(' unknowns',len(cols),'rank',len(piv),'rows',len(ks),'all coefficients zero:',not res);return a2,b2,q2
odd=[C**i*c**j for i in(1,3) for j in range(1,12,2)]
even=[C**i*c**j for i in(0,2,4) for j in range(0,13,2)]
print('first order equations zero:',all(not e[1] for e in E2(o,o,z0)))
x=solve(S_ab,odd,False);print('al*be part: a=',x[0],'\n b=',x[1])
y=solve(S_bb,even,True);print('be^2 part: a=',y[0],'\n b=',y[1],'\n q2=',y[2])
print('b1: p7/l7 =',B7,' at c=1:',sum(v for m,v in B7.terms()),' a1:',A4,'|',A7)
# the conditions are necessary too: without W_1 or with another ratio unsolvable
for nmx,S,m,q in(('al*be with W_1=0',ab,odd,False),('be^2 with al=0',comb((o,bb),(s,wb)),even,True)):
    try: solve(S,m,q);print(nmx,'solvable')
    except AssertionError: print(nmx,'unsolvable (as expected)')
