# G2 = sl3 + V + V*, mod p
n=3; BB=[E(i,j) for i in range(3) for j in range(3) if i!=j]+[E(i,i)-E(i+1,i+1) for i in range(2)]; off=[(i,j) for i in range(3) for j in range(3) if i!=j]
eps=np.zeros((3,3,3),int)
for a_,b_,c_ in [(0,1,2),(1,2,0),(2,0,1)]: eps[a_,b_,c_]=1; eps[b_,a_,c_]=-1
d=14
def split(x): return sum(x[i]*BB[i] for i in range(8)),x[8:11],x[11:14]
def join(M,v,f): return np.concatenate([co(M),v,f])
def lb(x,y):
    A,v,f=split(x);D,w,h=split(y); I=np.eye(3,dtype=int)
    M=A@D-D@A+(3*np.outer(v,h)-(h@v)*I)-(3*np.outer(w,f)-(f@w)*I)
    return join(M, A@w-D@v+2*np.einsum('ijk,i,j->k',eps,f,h), -A.T@h+D.T@f-2*np.einsum('ijk,i,j->k',eps,v,w))
X0=np.eye(14,dtype=int); CC=np.array([[lb(X0[a],X0[b]) for b in range(14)] for a in range(14)])
J0=np.einsum('abk,kcl->abcl',CC,CC); jac=J0+J0.transpose(2,0,1,3)+J0.transpose(1,2,0,3)
print('G2 Jacobi ok:',not jac.any(),'Killing rank',np.linalg.matrix_rank(np.einsum('aij,bji->ab',CC,CC).astype(float))); C=CC%p; TOP=off.index((0,2)); n=0
