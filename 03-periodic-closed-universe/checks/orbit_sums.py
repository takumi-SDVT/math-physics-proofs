# Lemma 4(ii): sum |A_n|^m * sqrt(m)*kappa for the map h=u+2 pi eps cos 2u (T=pi)
import numpy as np
eps=1e-4
for ks in (.02,.005):
  for m in (4,16,64):
    worst=0;wk=0
    for x in np.r_[1e-9,np.logspace(-4,0,7)*np.pi/2,np.pi/2-1e-3]:
      for k0 in (2*eps*1.0001,.03*ks+2*eps,ks):
        s=np.arccosh(k0/2/eps)/2;u=x/2+1j*s;A=1+0j;S=0;k=k0
        for n in range(int(12/eps/12.566/ np.sqrt(m))*2+50):
            S+=abs(A)**m;A*=1-4*np.pi*eps*np.sin(2*u);u=u+2*np.pi*eps*np.cos(2*u);kk=2*eps*np.cosh(2*u.imag);wk=max(wk,kk/k0)
            if abs(A)**m<1e-8:break
        worst=max(worst,(S-1)*np.sqrt(m)*k0)
    print('k*',ks,'m',m,'max (S-1) sqrt(m) kappa =%.3f'%worst,'max kappa_n/kappa_0=%.4f'%wk)
