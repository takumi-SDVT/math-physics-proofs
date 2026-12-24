# interval check: for alpha in [-0.906, 3175] and all u>=0 (y=alpha e^-u):
#  (i) F=A y^2+B y+4>0, (ii) 5(1+y p1)(1+y p3)-3(1+y p2)^2>0 (log-convexity of -phi'), (iii) 1+y(u^2+u+1)>0 (planar Laplacian)
from mpmath import iv, mpf
iv.dps=25
AL=iv.mpf(3175); 
def A(u): return (180+u*(360+u*(360+u*(240+u*(96+u*(21+2*u))))))/45
def B(u): return (120+u*(120+u*(60+u*(20-3*u))))/15
def okpos(u):   # all y in [0, AL e^-u]
    b=B(u)
    if b.a>=0: return True
    a=A(u); y0=AL*iv.exp(-u)
    if (4-b*b/(4*a)).a>0: return True
    vert=-b/(2*a)
    return y0.b<vert.a and (a*y0*y0+b*y0+4).a>0
def okneg(u,r): # y=-r e^-u
    y=-r*iv.exp(-u); p1=u+1;p2=u*u/3+u+1;p3=u**3/15+2*u*u/5+u+1
    return (A(u)*y*y+B(u)*y+4).a>0 and (5*(1+y*p1)*(1+y*p3)-3*(1+y*p2)**2).a>0 and (1+y*(u*u+u+1)).a>0
def cover(f,boxes):
    n=0
    while boxes:
        bx=boxes.pop(); n+=1
        if n>400000: return None
        if f(*[iv.mpf(list(b)) for b in bx]): continue
        i=max(range(len(bx)),key=lambda j:bx[j][1]-bx[j][0]); lo,hi=bx[i]
        if hi-lo<1e-9: print('fail',bx); return None
        m=(lo+hi)/2; boxes+= [bx[:i]+((lo,m),)+bx[i+1:], bx[:i]+((m,hi),)+bx[i+1:]]
    return n
print('alpha>=0, u in [0,40]: boxes',cover(okpos,[((mpf(k),mpf(k+1)),) for k in range(40)]))
print('alpha in [-0.906,0], u in [0,40]: boxes',cover(okneg,[((mpf(k),mpf(k+1)),(mpf(0),mpf('0.906'))) for k in range(40)]))
# u>=40: |y|*(|B|+...) : 3175 e^-u (u^4+8(1+u+u^2+u^3)) decreasing for u>=40, value:
u=iv.mpf(40); print('tail bound for |B y| etc (<0.1 suffices):',3175*iv.exp(-u)*(u**4+8*(1+u+u*u+u**3)))
