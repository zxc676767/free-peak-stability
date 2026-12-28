"""Check a rational enclosure for the planar scalar maximum at s=0.

Run with Python 3.10+. No external packages or floating point are used.
The reduction of the geometric modulus to this scalar problem is in
FreeGeometry.tex and is not an assumption checked by this script.
"""
from fractions import Fraction as Q
from functools import lru_cache

def verify(value, reason):
    if not value:
        raise ValueError(reason)

@lru_cache(None)
def expminus(t):
    # Series for exp(t). The first omitted term is bounded by the last
    # included term times 4/61; all subsequent ratios are at most 4/61.
    verify(0 <= t <= 4, "exponential argument")
    term = total = Q(1)
    for i in range(1, 61):
        term *= t / i
        total += term
    return 1 / (total + term * Q(4, 57)), 1 / total

def quantile(c, n):
    # 1 - 2 exp(-q) sum_{j=0}^n q^j/j! = c.
    # The expression is strictly increasing for positive q.
    def side(x):
        poly = 1 + x + (x*x/2 if n == 2 else 0)
        u, v = expminus(x)
        if 1 - 2*poly*u < c:
            return -1
        if 1 - 2*poly*v > c:
            return 1
        raise ValueError("increase series length")
    l, r = Q(0), Q(4)
    verify(side(l) == -1 and side(r) == 1, "initial quantile bounds")
    for _ in range(64):
        m = (l+r)/2
        if side(m) < 0:
            l = m
        else:
            r = m
    return l, r

def score(c, n):
    l, r = quantile(c, n)
    k = 1 if n == 2 else 2
    return k*l**n*expminus(r)[0], k*r**n*expminus(l)[1]

def direction(c):
    f = score(c, 2)
    a, b = score(-c, 2), score(-c, 1)
    if f[0]**2 > a[1]*b[1]:
        return 1
    if f[1]**2 < a[0]*b[0]:
        return -1
    raise ValueError("unresolved crossing")

cl, cr = Q("-0.109803770739"), Q("-0.109803770737")
verify(cl < cr < 0, "negative search interval")
verify(quantile(cl,2)[0] > 2 and quantile(-cr,1)[0] > 1,
       "strictly decreasing F and increasing G across bracket")
verify(direction(cl) == 1 and direction(cr) == -1, "crossing")
# F decreases for every c>=cl. Both reflected functions in G increase
# for every c<=cr. Hence the bracket contains the unique global optimum.
low, high = Q("0.258656004807"), Q("0.258656004809")
verify(low < score(cr,2)[0]/2 < score(cl,2)[1]/2 < high, "sharp coefficient")
bl, br = Q("0.246594146292"), Q("0.246594146293")
box = score(Q(0),2)
verify(bl < box[0]/2 < box[1]/2 < br < low, "rectangle comparison")
print("RATIONAL CHECK OK")
print("-0.109803770739 < c_opt < -0.109803770737")
print("0.258656004807 < C_planar_log < 0.258656004809")
print("0.246594146292 < C_rectangle_log < 0.246594146293")
