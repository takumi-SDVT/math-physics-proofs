# Remark 6: light cones that turn along a circle. Ricci - 4kV and G_nn + 6kV should vanish; then k*l, the angle per edge, and both sides of the brane condition.
from sympy import *
t,x,z1,z2,y=symbols('t x z1 z2 y',real=True); k,w=symbols('k omega',positive=True); X=[t,x,z1,z2,y]
A=w/(sqrt(6)*k)*cosh(4*k*y); th=Function('th')(y); thp=2*w/A
sq=sqrt(A)
h=diag(Matrix([[-cos(th),sin(th)],[sin(th),cos(th)]])*sq,sq,sq)
K=(h.inv()*h.diff(y)/2).applyfunc(lambda e:simplify(e.subs(diff(th,y),thp)))
tr=simplify(K.trace()); u=simplify(-tr/(4*k)); s=(K+k*u*eye(4)).applyfunc(simplify)
print('u',simplify(u.rewrite(exp)+tanh(4*k*y).rewrite(exp)),'sigma*A',(s*A).applyfunc(simplify))
dK=K.diff(y).applyfunc(lambda e:e.subs(diff(th,y),thp))
Ric=(-dK-tr*K).applyfunc(simplify); V=-k
print('Ric-4kV',(Ric-4*k*V*eye(4)).applyfunc(simplify)); print('Gnn',simplify((tr**2-(K*K).trace())/2+6*k*V))
import numpy as np
from scipy.integrate import quad
tau=np.sin(np.pi/6**.5); kl=np.arctanh(tau)/2
print('kl',kl,'theta/edge',quad(lambda q:2*6**.5/np.cosh(4*q),-kl/2,kl/2)[0]/np.pi,'pi; sum u-hat/2',np.tanh(2*kl),tau)
