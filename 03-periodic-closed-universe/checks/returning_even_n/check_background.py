# (F0) for even N: every coefficient of E1,E2,E3 up to order 3 vanishes, all harmonics (not only the rows used for solving)
import sys
import os;sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','returning_n5'))
import modes_N as M
from sympy import QQ
for N in map(int,sys.argv[1:]):
    B,A=M.mode(N);a=[M.O,A*M.C];b=[M.O,B*M.C];W=[QQ(N*N-5)];q=[QQ(1),QQ(0)]
    assert M.solve(2,a,b,W,q,N,None) and M.solve(3,a,b,W,q,N,None)
    pad=lambda v:v+[QQ(0)]*(4-len(v));E=M.eqs(a,b,pad(W),pad(q),3)
    print(N,'all coefficients of E1,E2,E3, orders 0..3 zero:',all(not list(E[i][n].terms()) or E[i][n]==0 for i in range(3) for n in range(4)),flush=True)
