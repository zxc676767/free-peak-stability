"""Rational enclosures for the two binary branches of article 15 at n=3,s=0.
The inequalities below use no floating-point operations or external libraries.
"""
from fractions import Fraction as Q

def require(p):
    if not p:
        raise ValueError("joint binary enclosure")

def exp_minus(x):
    require(0 <= x <= 5)
    term = total = Q(1)
    for i in range(1, 61):
        term *= x / i
        total += term
    remainder = term * x / 61 / (1 - x / 62)
    return 1 / (total + remainder), 1 / total

def cdf(x):
    lo, hi = exp_minus(x)
    s = 1 + x + x*x/2 + x**3/6
    return 1-hi*s, 1-lo*s

def rate(x):
    lo, hi = exp_minus(x)
    return lo*x**3/6, hi*x**3/6

m, M = Q("3.67206074885089"), Q("3.67206074885090")
u, U = Q("4.43855860665654"), Q("4.43855860665655")
a, b = cdf(Q(3))
require(cdf(m)[1] < Q(1,2) < cdf(M)[0])
require(cdf(u)[1] < 1-b <= 1-a < cdf(U)[0])
# x^3 exp(-x) decreases on [3, infinity).
lo, hi = rate(Q(3))
base_lo, base_hi = rate(M)[0], rate(m)[1]
require(Q("0.209808269266") < base_lo <= base_hi < Q("0.209808269267"))
require(Q("0.224041807655") < lo <= hi < Q("0.224041807656"))
require(Q("0.014233538389") < lo-base_hi <= hi-base_lo < Q("0.014233538390"))
require(hi < 2*rate(U)[0])
require(Q(11,10)*rate(u)[1] < lo)
print("JOINT OK | n=3 s=0 | t=2 endpoint, t=11/10 interior | gap in (0.014233538389,0.014233538390)")
