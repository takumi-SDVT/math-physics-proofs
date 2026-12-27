"""Certificate for Section 6.2 of returning_spherical.md.  At 320 rational points of the conic j^2-20k^2=5 (slopes t distinct) the FULL systems
(all rows, no selection) are solved exactly: consistent; ranks 14 of 14 (order 1, both side bands), 22 of 23 (order 2: 22 G-coefficients and X),
21 of 22 without the column X; X = R(K).  The same directly at k=19,341,6119 and, for ansatz with other pole order, at k=19."""
from collections import Counter;from multiprocessing import Pool;from flint import fmpq
import stage8_symbolic as xk
from stage8 import p,q
def one(a):
    t=fmpq(a,2)+40 if a%2 else fmpq(-a,2)-40
    s=(40-10*t)/(t*t-20);j=5+t*s;k=1+s;xk.CERT.clear();X=xk.run(j,k)
    return str(t),X*q(k*k)==p(k*k),tuple(xk.CERT)
if __name__=='__main__':
    with Pool(4) as P:R=P.map(one,range(1,321),chunksize=8)
    print('points',len(R),'distinct slopes',len({r[0] for r in R}),'X=R:',sum(r[1] for r in R))
    print('(order, rows, unknowns, rank[, rank without X]) with counts:',Counter(c for r in R for c in r[2]))
    for j,k in((85,19),(1525,341),(27365,6119)):
        xk.CERT.clear();X=xk.run(fmpq(j),fmpq(k));print('resonance k',k,X*q(fmpq(k*k))==p(fmpq(k*k)),xk.CERT)
