import numpy as np
from cusp_min_alpha import data
np.seterr(all='ignore')
# scale: multiply derivative of order k by L^k, normalise by U_ww
def C(z):
    S,T=data(z);L=np.exp(np.mean(z[:3]));w=S[3]
    e=np.array([S[0]/w,S[1]/w,S[2]*L/w/10]); q=(S[5]*w-3*S[4]**2)*L**2/w**2/100
    return e,q,T/np.abs(T).sum(),w*L
con=[dict(type='eq',fun=lambda z:C(z)[0]),dict(type='ineq',fun=lambda z:np.r_[C(z)[1],C(z)[2]-1e-5,C(z)[3]])]
