"""Independent exact-arithmetic tests for the median integral in article 14.
No external packages are required. The checks in this file supplement the Lean proofs.
"""
from fractions import Fraction as Q
from math import factorial, comb


def check(p, what):
    if not p:
        raise ValueError(what)


def exp_interval(x, m):
    # Positive exponential series. For k >= m+1 the ratio after k is <= x/(m+2).
    check(0 < x < m+2, "series domain")
    total = term = Q(1)
    for k in range(1, m+1):
        term = term*x/k
        total += term
    return total, total + (term*x/(m+1))/(1-x/(m+2))


def logconcave(n):
    # At s=0, the upper tail at b divided by J_n equals exp(-b) sum b^k/k!.
    def below(b):
        p = sum(b**k/factorial(k) for k in range(n+1))
        a,c = exp_interval(b, 96)
        check(c < 2*p or a > 2*p, "ambiguous bisection")
        return c < 2*p
    a,b = Q(n), Q(n+1)
    check(below(a) and not below(b), "median bracket")
    for _ in range(64):
        m = (a+b)/2
        if below(m):
            a = m
        else:
            b = m
    # The height weight decreases strictly on (n,infinity).
    lo = b**n / (n*factorial(n)*exp_interval(b,96)[1])
    hi = a**n / (n*factorial(n)*exp_interval(a,96)[0])
    check(0 < lo < hi and hi-lo < Q(1,10**18), "rate enclosure")
    return a,b,lo,hi


def frac_str(i, digits):
    m = 10**digits
    return str(i // m)+"."+str(i % m).zfill(digits)


def bounds(a,b,digits=12):
    k = 10**digits
    return "("+frac_str(int(a*k),digits)+", "+frac_str(int(b*k)+1,digits)+")"


def run():
    for n in (2,3,4,5,6,8,10):
        a,b,lo,hi = logconcave(n)
        print("n =", n, "  cut", bounds(a,b), "  rate", bounds(lo,hi))
    for n in range(2,65):
        # Beta(n+1,n+1) from polynomial integration and its factorial formula.
        beta = sum(Q((-1)**k*comb(n,k), n+k+1) for k in range(n+1))
        check(beta == Q(factorial(n)**2,factorial(2*n+1)), "beta")
        q = Q(1,2)
        lower = sum(Q((-1)**k*comb(n,k), n+k+1)*q**(n+k+1) for k in range(n+1))
        check(lower == beta/2, "symmetric cut")
        positive = q**(2*n+1)/(n*(n+1)*beta)
        check(positive == Q((2*n+1)*comb(2*n,n),n*(n+1)*2**(2*n+1)), "positive s")
        check(Q(2,n+1)<Q(2*n+1,n*(n+1)), "positive strictness")
        # For s=-1/(n+1), z=2^(1/(n+1)). The median test is z-1 < 1/n.
        check((1+Q(1,n))**(n+1)>2, "negative strictness")
    print("MEDIAN CHECKS OK")


if __name__ == "__main__":
    run()
