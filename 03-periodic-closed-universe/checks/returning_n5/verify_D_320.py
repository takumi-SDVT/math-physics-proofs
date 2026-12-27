"""The systems of Section 6.4 at 320 points, with the functions of the separate program verify_D.py (Gemini)."""
from fractions import Fraction as Fr
from multiprocessing import Pool
from collections import Counter
src=open('verify_D.py').read();exec(src[:src.index('# Choose 22 distinct')])      # the functions only, not the 24 points
def one(n):
    if n<0: j,k={-1:(85,19),-2:(1525,341),-3:(27365,6119)}[n];r=check_point(Fr(j),Fr(k));return n,(r['compat_1p'],r['rank_1p'],r['compat_1m'],r['rank_1m'],r['compat_2'],r['rank_2'],r['match'])
    t=Fr(n,2)+40 if n%2 else Fr(-n,2)-40
    s=(40-10*t)/(t*t-20);r=check_point(5+t*s,1+s);return t,(r['compat_1p'],r['rank_1p'],r['compat_1m'],r['rank_1m'],r['compat_2'],r['rank_2'],r['match'])
if __name__=='__main__':
    with Pool(4) as P:R=P.map(one,list(range(1,321))+[-1,-2,-3])
    print('points',len(R)-3,'distinct slopes',len({x[0] for x in R[:320]}));print('(solvable,rank)x3, xi=R(k^2):',Counter(x[1] for x in R[:320]));print('k=19,341,6119:',R[320:])
