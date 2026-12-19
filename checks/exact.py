"""Exact derivative checks using pairs in Q[phi], phi=(1+sqrt(5))/2, phi^2=1+phi. No external packages."""
from math import comb, factorial
from fractions import Fraction as F
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 64
assert 4<=N<=180
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def scale(x,k):return (x[0]*k,x[1]*k)
def mul(x,y):
    a,b=x;c,d=y
    return (a*c+b*d,a*d+b*c+b*d)
def sm(seq):
    a=b=0
    for x,y in seq:a+=x;b+=y
    return a,b
def mod(x,p):
    def red(v):
        v=F(v)
        return v.numerator*pow(v.denominator,-1,p)%p
    return tuple(map(red,x))
def denominator_ok(v):
    den = F(v).denominator
    for p in (2, 5):
        while den % p == 0:
            den //= p
    return den == 1
def diffs(v):
    out=[]
    while v:
        out.append(v[0]);v=[sub(y,x) for x,y in zip(v,v[1:])]
    return out
def evaluate(f,x):
    x=F(x)
    a=F(1);out=(0,0)
    for j,value in enumerate(f):
        out=add(out,scale(value,a))
        a=a*(x-j)/(j+1)
    return out
def logjets(v):
    u=[(0,0)]
    for n in range(1,len(v)):
        u.append(sub(v[n],sm(scale(mul(v[n-i],u[i]),comb(n-1,i-1)) for i in range(1,n))))
    return u
Z=(0,0);I=(1,0)
T=[[I]+[Z]*N, [((-1)**k,0) for k in range(N+1)]]
for m in range(2*N+2):
    # H_{m+2}(exp(5w)) = exp(-5(m+1)w) * (phi^2 H_m - phi H_{m+1}).
    J=[sub(mul((1,1),x),mul((0,1),y)) for x,y in zip(T[m],T[m+1])]
    U=[(-5*(m+1))**i for i in range(N+1)]
    T.append([sm(scale(J[k],comb(n,k)*U[n-k]) for k in range(n+1)) for n in range(N+1)])
L=[logjets(h) for h in T]
c={};half=[];loghalf=[]
S=(-1,2) # sqrt 5
for n in range(N+1):
    d=diffs([v[n] for v in T]);ell=diffs([v[n] for v in L])
    assert not any(any(x) for x in d[2*n+1:])
    assert not any(any(x) for x in ell[n+2:])
    half.append(evaluate(d[:2*n+1],F(1,2)))
    val=evaluate(ell[:n+2],F(1,2));loghalf.append(val)
    if n<2: continue
    c[n]=scale(val,F((-2)**n,5**n*factorial(n)))
    assert mod(scale(c[n],factorial(n)),3)==((1,0) if n%2==0 else (1,1))
    assert all(denominator_ok(v) for v in scale(c[n],factorial(n)))
    if n<=8:print('c_'+str(n)+' =', c[n][0]+c[n][1]/2,'+',c[n][1]/2,'* sqrt(5)')
assert logjets(half)==loghalf
# Change w to -2t/5, and include the eta and G_0 correction of -3t/40.
assert sub(scale(loghalf[1],F(-2,5)),(F(3,40),0)) == scale(S,F(1,40))
assert c[2]==(F(1,50),0) and c[3]==scale(S,F(23,6000)) and c[4]==(F(103,15000),0)
print('Integer grid 0..%d; orders 2..%d; all assertions passed.'%(len(T)-1,N))
