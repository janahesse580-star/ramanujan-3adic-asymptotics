"""Independent numerical sanity check from the original sum, using mpmath."""
import mpmath as m
m.mp.dps=90
s=m.sqrt(5)
def residual(t):
    q=m.exp(-t)
    a=u=m.mpf(1)
    qn=q
    for n in range(1,10000000):
        a*=qn/(1-qn)**2
        u+=a
        if qn<m.mpf('0.25') and a<u*m.mpf('1e-78'):break
        qn*=q
    else: raise ArithmeticError("truncation failed")
    L=m.log(u)-m.log(t/(2*m.pi*s))/2-m.pi**2/(5*t)-t/(8*s)
    return n,L
c=[m.mpf(1)/50,23*s/6000,m.mpf(103)/15000,4753*s/1500000,m.mpf(103231)/11250000,39900571*s/6300000000,m.mpf(400290703)/15750000000]
print('t  last-index  estimates c2 .. c8 from successive residuals')
for x in ['0.01','0.005','0.001','0.0005','0.0001']:
    t=m.mpf(x)
    n,L=residual(t)
    est=[]
    for j,a in enumerate(c,2):
        est.append(L/t**j)
        L-=a*t**j
    print(x,n,*[m.nstr(i,13) for i in est])
print('expected',*[m.nstr(i,13) for i in c])
assert max(abs(v-a) for v,a in zip(est,c))<m.mpf('0.00005')
