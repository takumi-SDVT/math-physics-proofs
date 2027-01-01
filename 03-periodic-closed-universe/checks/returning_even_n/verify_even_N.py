"""Second, separate program for even N: the program that Gemini wrote for odd N (../returning_odd_n/verify_odd_N.py), unchanged except for ONE parity:
the third order (a_3,b_3) has odd powers of c for even N (there 2*idx -> 2*idx+1, count (deg3+1)//2).  Compared with table_N_output.txt.  usage: verify_even_N.py N number_of_points"""
import re,sys,os,types
from fractions import Fraction as F
H=os.path.dirname(os.path.abspath(__file__))
src=open(H+'/../returning_odd_n/verify_odd_N.py').read()
def sub(a,b,s):
    assert s.count(a)==1,a;return s.replace(a,b)
src=sub('n_even3 = deg3 // 2 + 1','n_even3 = (deg3+1)//2',src)
i=src.index('for idx in range(2 * n_even3):');j=src.index('cols_e1_3.append([])')
blk=src[i:j];assert blk.count('* (2 * idx)')==1 and blk.count('* (2 * (idx - n_even3))')==1
src=src[:i]+blk.replace('* (2 * idx)','* (2 * idx + 1)').replace('* (2 * (idx - n_even3))','* (2 * (idx - n_even3) + 1)')+src[j:]
G=types.ModuleType('G');exec(compile(src,'gemini_even','exec'),G.__dict__)
txt=open(H+'/table_N_output.txt').read()
def poly(s):
    d={}
    for t in s.replace('(','').replace(')','').split(' + '):
        m=re.fullmatch(r'(-?[\d/]*)\*?(x(?:\^(\d+))?)?',t.strip());c=F(m[1]) if m[1] not in('','-') else F(m[1]+'1')
        d[int(m[3] or 1) if m[2] else 0]=c
    return d
ev=lambda p,K:sum(c*K**i for i,c in p.items())
N,npt=int(sys.argv[1]),int(sys.argv[2])
blk=txt[txt.index(f'N={N} deg'):].split('\nN=')[0]
W2=F(re.search(r'W_2 = (\S+)',blk)[1]);S=F(re.search(r'alpha_0=(\S+)',blk)[1]);p=poly(re.search(r'  p = (.*)',blk)[1])
lead,fs=re.search(r'q \(monic\) = \((\S+), \[(.*)\]\)',blk).groups();fac=re.findall(r'\((.*?), 1\)(?:, |$)',fs)
def q(K):
    r=F(lead)
    for f in fac:r*=ev(poly(f),K)
    return r
ab=G.compute_ab(N);bg=G.build_bg_modes(ab);G._init_worker(bg);ok=0;pts=G.generate_rational_points(N,npt)
for j,k in pts:
    r=G.solve_point_worker((j,k));ok+=r[0]=='ok' and r[3]==ev(p,k*k)/q(k*k)
rs=[]
for j,k in G.find_resonances(N,3):
    r=G.solve_point_worker((F(j),F(k)));rs.append((k,r[0],r[4],r[5],r[3]==ev(p,F(k*k))/q(F(k*k)),r[3]<ab['W2']))
print(N,'W2',ab['W2']==W2,'S',ab['SN']==S,'xi=our R_N at',ok,'of',len(pts),'| resonances (k,status,ranks,(solvable,unique),equal,xi<W_2):',rs,flush=True)
