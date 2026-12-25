from sympy import *
r,ru,rv,w,wu,fu,fv=symbols('r ru rv w wu fu fv');E=exp(w)
H=(ru*rv+E/4)/r**2;Mu=r**2*(ru/2-rv*exp(-w)*fu**2)
Hu=wu*H+E*Mu/r**3-3*H*ru/r
print('r_uuv',simplify(expand(-ru*(H-E/2)-r*(Hu-wu*E/2)-(2*ru*H+rv*fu**2-r*wu*(H-E/2)))))
