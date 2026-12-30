"""Independent rational checks for the scalar estimates in Theorem 7.3.
Run with Python 3.11+. Only the standard library is needed. This checks
numbers, not the analytic reduction or the Lean proof.
"""
from fractions import Fraction as F
from math import isqrt, factorial


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def atan(x, k):
    return sum((-1)**i * x**(2*i+1) / (2*i+1) for i in range(k))


def machin(k, j):
    return 16 * atan(F(1, 5), k) - 4 * atan(F(1, 239), j)


kl, ku = F("2.506628274631"), F("2.506628274632")
check(kl**2 < 2*machin(14, 15) < 2*machin(15, 14) < ku**2, "sqrt(2 pi)")


def root(x):
    check(x >= 0, "square root domain")
    scale = 10**46
    k = isqrt((x * scale**2).__floor__())
    return F(k, scale), F(k+1, scale)


def exp_interval(x, k):
    check(abs(x) <= 1 and k > 0, "Taylor domain")
    s = sum(x**i/factorial(i) for i in range(k))
    e = abs(x)**k * (k+1) / (k*factorial(k))
    return s-e, s+e


def poly(t):
    return t - t**3/6 + t**5/40 - t**7/336


def bounds(a, k):
    pl, pu = exp_interval(-a, k)
    vl, vu = (1 - 2*a*p - p**2 for p in (pu, pl))
    sl, su = root(vl)[0], root(vu)[1]
    check(0 < vl and a-1+pl > 0, "positive variance and mean")
    zl, zu = (a-1+pl)/su, (a-1+pu)/sl
    return pl, pu, vl, vu, sl, su, zl, zu


a = F("0.032063")
p, _, _, _, _, _, z, _ = bounds(a, 9)
check(p >= F("0.96844556808648754") and z >= F("0.15590309217"), "lower probe")
check(F("0.96844556808648754") - F(1, 2) + poly(F("0.15590309217")) / ku
      > F("0.53039086412"), "lower score")

b = F("0.032062883223")
pl, pu, vl, vu, sl, su, zl, zu = bounds(b, 11)
check(F("0.968445681178662253534") <= pl <= pu <= F("0.968445681178662253536"),
      "upper probe p")
check(F("0.15590280522446") <= zl <= zu <= F("0.15590280522447"), "upper probe z")
# Use the stated rounded endpoints for the Gaussian factor.
gl = exp_interval(-F("0.15590280522447")**2/2, 7)[0]
gu = exp_interval(-F("0.15590280522446")**2/2, 7)[1]
ll = (1/pu + pl - 2 - b**2) * gl / (vu*su)
lu = (1/pl + pu - 2 - b**2) * gu / (vl*sl)
check(F("2.506628274620") <= ll <= lu <= F("2.506628274622") < kl, "L(b)")
# Positive terms at the upper endpoint and negative terms at the lower endpoint.
score_upper = pu - F(1, 2) + (zu - zl**3/6 + zu**5/40 - zl**7/336 + zu**9/3456) / kl
check(score_upper < F("0.530390864129"), "score at b")
check(ll/ku - 1 >= -F("0.000000000005"), "derivative lower bound")
check(F("0.530390864129") + b*F("0.000000000005") < F("0.53039086413"), "upper score")
print("Scalar bounds OK | 0.53039086412 < C_* < 0.53039086413")
