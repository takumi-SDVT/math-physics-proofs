# numerical test of (1.1),(4.1): static diagonal D_k along lam*alpha=pi, from the field equations (linearised by finite differences), against the formula
import sys;sys.path.insert(0,'../returning_even_n')
import numpy as np, numeric_even_N as Z
Z.n=72;Z.kk=np.fft.fftfreq(72,1/72);Z.filt=(abs(Z.kk)<=24)
def D(k,T,h=1e-6):
    al=np.pi*2*np.pi/T;nw=6*k if 6*k>24 else 24;nw+=nw%2;th=2*np.pi*np.arange(72)/72;w=2*np.pi*np.arange(nw)/nw
    def E(s):
        q,lam=Z.state_eval(T,s*np.cos(k*th),lambda w:0*w,al,nw);st=lambda a:np.roll(a,-nw//2)
        return (-2*q['r']*q['Xu']/q['pu']+2*st(q['r'])*st(q['Xv'])/st(q['pv']))/4
    e=(E(h)-E(-h))/2/h;c=(e*np.exp(-1j*k*w)).mean()*2
    return c                                   # multiplier: e = Re(c e^{ikw})
def F(k,T):
    mu=2*np.pi*k/T;nu=np.sqrt(mu*mu+5)
    return 2*np.exp(1j*mu*np.pi*0+1j*np.pi*(mu*1)/2)*np.cos(np.pi*nu/2) if k%2==0 else -2j*mu*np.exp(1j*mu*np.pi/2)*np.sin(np.pi*nu/2)/nu*(mu*mu+2)/(mu*mu+1)
T0=2*np.pi/np.sqrt(11)
for k in map(int,sys.argv[1:]):
    for d in(0,1e-3,-2e-3): c=D(k,T0*(1+d));f=F(k,T0*(1+d));print(k,d,'numerical',np.round(c,7),'formula',np.round(f,7),flush=True)
