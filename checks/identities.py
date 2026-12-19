"""Independent numerical diagnostics, not an interval proof. mpmath 1.3.0."""
import mpmath as mp

mp.mp.dps = 110
pi, exp, sqrt, cos = mp.pi, mp.exp, mp.sqrt, mp.cos
d = sqrt(5)
a = (d - 1) / 2

def series(q, m=None):
    # m=None denotes the original F. Other values give B_m.
    total = term = mp.mpf(1)
    for n in range(10**6):
        if m is None:
            term *= q**(n+1) / (1-q**(n+1))**2
        else:
            term *= q**(4*n+m+2) / (1-q**(2*(n+1)))
        total += term
        if term < total * mp.mpf('1e-103'):
            return total
    raise ArithmeticError("large series")

def transformed(r,t):
    tail = mp.mpf(0)
    for m in range(1,100000):
        weight = exp(-pi**2*m*(m+1)/(5*t))
        tail += cos((2*m+1)*r*pi/10) / cos(r*pi/10) * weight
        if weight < mp.mpf('1e-103'):
            return 1 + tail
    raise ArithmeticError("large theta series")

def relative(x,y):
    return abs(x-y)/abs(x)

print("t        Watson         eta             shift 0         shift 1")
for s in ["0.025","0.1","0.4","0.75","1","2","4","9"]:
    t = mp.mpf(s)
    q = exp(-t)
    p = mp.qp(q, maxterms=100000)
    common = exp(pi**2/(30*t)-t/30)/sqrt(a*d)/mp.qp(exp(-2*pi**2/t))
    ratios = [
        relative(series(q), series(q,1)/p),
        relative(p,sqrt(2*pi/t)*exp(t/24-pi**2/(6*t))*mp.qp(exp(-4*pi**2/t))),
        relative(series(q,0),common*transformed(1,t)),
        relative(series(q,2),common*transformed(3,t)*a*exp(2*t/5))]
    print(s.ljust(8),*(mp.nstr(z,6).ljust(15) for z in ratios))
    assert max(ratios) < mp.mpf('1e-89')
