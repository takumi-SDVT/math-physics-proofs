# N=4: solve E=A_1=A_2=j=0 near F=eps cos th + F2 cos 2th, F2=+-sqrt(...)eps ; compare omega^2=11-(2/3)F2, alpha
import sys;sys.path.insert(0,'../returning_even_n')
import numpy as np, numeric_even_N as Z
W0=11;T0=2*np.pi/W0**.5;a0=np.pi*W0**.5;r=(.675*(64/63)**2)**-.5
NF=7;NU=7;nw=24
def run(eps,sg):
    y=np.zeros(3+NF+NU);F2=sg*r*eps;y[4]=F2;W1=-2/3*F2;y[0]=T0*(1-W1/22);y[1]=a0*(1+W1/22);y[2]=np.pi/2
    for it in range(7):
        R=Z.resid(y,eps,NF,NU,nw);J=np.zeros((len(R),len(y)))
        for i in range(len(y)):
            e=np.zeros(len(y));e[i]=1e-5;J[:,i]=(Z.resid(y+e,eps,NF,NU,nw)-Z.resid(y-e,eps,NF,NU,nw))/2e-5
        dy=np.linalg.lstsq(J,-R,rcond=None)[0];y=y+dy
        if abs(dy).max()<1e-10:break
    D,c,E,A1,A2,j=Z.resid(y,eps,NF,NU,nw,True);st=lambda a:np.roll(a,-nw//2)
    om2=(2*np.pi/D['P'])**2
    print(f"eps {eps} sign {sg} it {it} residual {max(abs(E).max(),abs(A1).max(),abs(A2).max(),abs(j)):.1e} F2/eps {y[4]/eps:.6f} (leading {sg*r:.6f}) (om^2-11)/F2 {(om2-11)/y[4]:.5f} (leading -0.66667) (al/al0-1)/F2 {(y[1]/a0-1)/y[4]:.6f} (leading {-1/33:.6f}) T: {(y[0]/T0-1)/y[4]:.5f} sing.values {np.linalg.svd(J,compute_uv=False)[-3:]} F {y[3:3+NF]} lemma {abs(st(D['r'])-D['r']).max():.1e}",flush=True)
run(float(sys.argv[1]),int(sys.argv[2]))
