# Lemma 2(iii): a variation of F supported within rho of the end u changes the far fields by O(rho^{1/2}) (numerically O(rho))
import numpy as np
from null_solver import solve
L=np.pi;N=640
def far(F,P):
    s,h,q=solve(F,P,L,N,it=25);return np.array([q[k][0,-1] for k in('r','ru','rv','w','wu','wv','fu','fv','H')])-np.array([0]*9)
A=1e-3
for rho in(.4,.2,.1,.05):
    B=lambda s:np.where(s<rho,np.cos(np.pi*s/2/rho)**2,0)
    I=lambda s:np.where(s<rho,s/2+rho/2/np.pi*np.sin(np.pi*s/rho),rho/2)
    d=(far(lambda s:A*B(s),lambda s:s+A*I(s))-far(lambda s:-A*B(s),lambda s:s-A*I(s)))/2/A
    print('rho %.2f'%rho,'max|var| %.4f'%abs(d).max(),' /rho %.3f'%(abs(d).max()/rho),' /rho^.5 %.3f'%(abs(d).max()/rho**.5))
