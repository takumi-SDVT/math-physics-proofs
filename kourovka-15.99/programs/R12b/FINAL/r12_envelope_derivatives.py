from r12_interval_arithmetic import I,D
L=(I(12*(2*10**35-9410)+1499)).log()
C=(9*(I('.01')*I('.12')/969).pow(I(1)/3)/I('2.004')).log()
Ctrue=C-I(10).log()
assert L.l>83 and (Ctrue+I(40).log()).h<0
Lmin=I(83); umin=I(40).log()+I('3.5')*Lmin.log()
dmin=Lmin/3-I('3.5')*Lmin.log()+Ctrue
assert dmin.l>6 and (I(1)/3-I('3.5')/83).l>0
assert (I(7)/6-umin/3).h<0
assert (L+(I('.01')*I('.12')/969).log()).l>69
t=I(300);y=(t/2).log().log();d=(I(27)/I('2.004')).log()
Zlog=1/(y*(t/2).log()); Rlog=I('.27125')/(I('.41415')*(2*d+(4*t).log()))
assert (I('1.782')-I('2.507')/y.pow(2)).l>0
dA=1/t.log()+Rlog+Zlog/2
assert dA.h<D('.3')
assert (Zlog+1/t.log()).h<D('.8') 
r=I(300000)
dAcap=1/r.log()+I('.27125')/(I('.41415')*6)+1/(2*(r/2).log().log()*(r/2).log())
assert dAcap.h<D('.3')
x=I('.25')*I(12*(2*10**35-9410)+1499)/136
rel=4000*(x.log()+1)/x.sqrt()+4*x.pow(-I('2.5'))*x.log().pow(2)
assert (1+rel.sqrt()).pow(2).h<D('1.00001')
print('L0',L,'Ctrue+log40',Ctrue+I(40).log(),'dmin',dmin,'derivative bound',I(7)/6-umin/3)
print('dlogA <=',dA,'dlogA_cap <=',dAcap,'dlogB <=',Zlog+1/t.log())
print('omitted norm enlargement <=',(1+rel.sqrt()).pow(2))
print('PASS')
